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
private def s2568226 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094042157) (lf 7852433491) (lf 3457359)) (node (lf 3154370575) (lf 16443154611) (lf 6241755165) (lf 3506559)) (node (lf 119307280490633) (lf 12550815898) (lf 1666395641519685682) (lf 12482723875)) (node (lf 811043) (lf 7181279307) (lf 3162391) (lf 868419))) (node (node (lf 11208351879) (lf 1360112928808026126) (lf 1540279456911474710) (lf 3244381)) (node (lf 5570256915) (lf 828762948696850582) (lf 63229100089443) (lf 10200793112)) (node (lf 50029859659795) (lf 1441222253865304112) (lf 136905641320629) (lf 16241680498)) (node (lf 1368103) (lf 13758980237) (lf 3326245) (lf 835685))) (node (node (lf 2885804043) (lf 1466419) (lf 8120901705) (lf 3391851)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 10469228572)) (node (lf 981886983818403986) (lf 1745097) (lf 136905641238713) (lf 105565330604086)) (node (lf 7046766631) (lf 663629) (lf 3309875) (lf 7046766631))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 51133398212635) (lf 3277173)) (node (lf 100615582834835) (lf 136902151184537) (lf 59930564993069) (lf 12214255646)) (node (lf 990878240020267148) (lf 5436416071) (lf 1056833) (lf 12483084346)) (node (lf 58827831877675) (lf 102158438002440724053245970) (lf 3440961) (lf 58827831877675)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 14564368595) (lf 3277139)) (node (lf 114908697059469) (lf 31339772796967) (lf 14832853149) (lf 10939924496)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 134156727894194) (lf 1335363)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 3490077) (lf 14362124374))) (node (node (lf 13356032135) (lf 35737416622121) (lf 118761685926086) (lf 3440993)) (node (lf 10403111059) (lf 35737953558581) (lf 860261) (lf 100065759117336)) (node (lf 50031738707987) (lf 12953518256) (lf 16712114357) (lf 12482723886)) (node (lf 30239724199943) (lf 14832738445) (lf 3309867) (lf 16241279077))) (node (node (lf 9597722763) (lf 63225475784723) (lf 119311441764505) (lf 3539307)) (node (lf 30238247673875) (lf 136901614297269) (lf 13282128667113555558440) (lf 102265050841116)) (node (lf 10478164998020038606868) (lf 125358554317000) (lf 136905573990584) (lf 12214640694)) (node (lf 11879653543) (lf 14027399313) (lf 3424567) (lf 11879653543))) (node (node (lf 918828892453707914) (lf 8929043885775664726162) (lf 1558295504352788506) (lf 3375481)) (node (lf 118209782161559) (lf 9150449853405299277976) (lf 15906480301) (lf 14362001438)) (node (lf 157232243359758) (lf 7047094345) (lf 3227907) (lf 12885450816)) (node (lf 58827831861259) (lf 133605361361107) (lf 3178821) (lf 58827831861259)))) (node (node (node (lf 1105927) (lf 1062946280693907596) (lf 14832836821) (lf 3490135)) (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 6241853521) (lf 105562780467216)) (node (lf 1269787) (lf 33539064438813) (lf 133605831098546) (lf 14631067738)) (node (lf 1482915) (lf 6241755211) (lf 3473695) (lf 133055269191766))) (node (node (lf 92919001391241) (lf 11215908654132547092496) (lf 1777753) (lf 3162467)) (node (lf 14161240211) (lf 66524816023607) (lf 1908965) (lf 117657945423896)) (node (lf 102814874558611) (lf 106115221553312) (lf 66528306077785) (lf 14630469678)) (node (lf 88858040197222780681601030) (lf 5436432399) (lf 3457327) (lf 868454))) (node (node (lf 10403045515) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3342701)) (node (lf 47832447000599) (lf 101717107875993) (lf 15638012073) (lf 10469810204)) (node (lf 86322065875085) (lf 6912925767) (lf 16376496348) (lf 133053121708086)) (node (lf 11879653513) (lf 63227757764691) (lf 3211577) (lf 11879653513))) (node (node (lf 2080514063) (lf 4094074931) (lf 120960977551514) (lf 3187075)) (node (lf 963870385950048390) (lf 33539064422427) (lf 1941681) (lf 835614)) (node (lf 106113677893785) (lf 13490512009) (lf 3326211) (lf 15369502784)) (node (lf 102815948431499) (lf 133605361344659) (lf 3293509) (lf 102815948431499)))) (node (node (node (lf 2617434119) (lf 25841409253391) (lf 1761367) (lf 3473755)) (node (lf 1812127763) (lf 100617327796375) (lf 193522637176920) (lf 9664544784)) (node (lf 50029859676187) (lf 1581121) (lf 66528305913909) (lf 1335398)) (node (lf 1482925) (lf 5436448781) (lf 3195173) (lf 14630568026))) (node (node (lf 900803498022609030) (lf 12953460905) (lf 5973401625) (lf 3178857)) (node (lf 46732801187861) (lf 66524816023605) (lf 57731273482279) (lf 10201382936)) (node (lf 120409073885339) (lf 811075) (lf 13872528070710125199416) (lf 868398)) (node (lf 92370185240710) (lf 183623811153934) (lf 3211569) (lf 16643981418))) (node (node (lf 13624369291) (lf 133602945179827) (lf 1117012018828214424) (lf 3424627)) (node (lf 47830836371463) (lf 136902151184565) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 720662262378037388) (lf 98531217821732469624815622) (lf 16376496348) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 50033618214931) (lf 3277117) (lf 8560118009301034123400))) (node (node (lf 3154239499) (lf 7852204085) (lf 6241869909) (lf 3383707)) (node (lf 119307280507029) (lf 1414163272302936090) (lf 129757943038128) (lf 376867)) (node (lf 105563922071696) (lf 14564270217) (lf 3514795) (lf 136352327729216)) (node (lf 1417261) (lf 1089990970819895442) (lf 3342667) (lf 1417261))))) (node (node (node (node (lf 1138823) (lf 3288702989) (lf 7852466261) (lf 3490127)) (node (lf 9597698182) (lf 16443187381) (lf 12839352759550854397980) (lf 3539327)) (node (lf 119309428007061) (lf 12550750362) (lf 1666395090623021106) (lf 12483584058)) (node (lf 1368227) (lf 7181393995) (lf 3211543) (lf 16241279043))) (node (node (lf 13355835527) (lf 1450033) (lf 1540279456911376406) (lf 3342685)) (node (lf 5570453523) (lf 101167352037526) (lf 106994141370980030466244642) (lf 10200834072)) (node (lf 32437673615371) (lf 1441222253865271344) (lf 16443662549) (lf 16643981347)) (node (lf 30239724216359) (lf 14832771277) (lf 3211559) (lf 1876070))) (node (node (lf 5033287691) (lf 32439284441139) (lf 5973286937) (lf 3441003)) (node (lf 954862087519248530) (lf 94300641436780481642561560) (lf 1908841) (lf 10469269532)) (node (lf 981886983818403978) (lf 1876169) (lf 136905641107641) (lf 12214362166)) (node (lf 3825606697) (lf 663625) (lf 3326259) (lf 3825606697))) (node (node (lf 112710479126669) (lf 133602945163411) (lf 1558296054712647754) (lf 3309941)) (node (lf 118207768879251) (lf 136901614182553) (lf 1639370194458083372) (lf 12482723870)) (node (lf 990879889489035404) (lf 5973286983) (lf 3162371) (lf 12483117114)) (node (lf 32438747488267) (lf 102158438020455122562727954) (lf 3506497) (lf 32438747488267)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 14832804051) (lf 3342675)) (node (lf 6493974569610265067656) (lf 31339772796951) (lf 14832803997) (lf 9664053264)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 134156727763122) (lf 14362001443)) (node (lf 434221) (lf 13691871370) (lf 3359007) (lf 15369683030))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 118761685926038) (lf 3490145)) (node (lf 12013723795) (lf 66524279136309) (lf 893029) (lf 102264782405656)) (node (lf 50031738707979) (lf 12953518240) (lf 16443416757) (lf 12885426222)) (node (lf 56628540203047) (lf 15906480269) (lf 3359023) (lf 16242221170))) (node (node (lf 10403029131) (lf 32439284424723) (lf 136903762043081) (lf 3178861)) (node (lf 17044108140551) (lf 106115288719529) (lf 13282196222757233557544) (lf 105563585773596)) (node (lf 10478164998020038606860) (lf 1630279) (lf 1121530463204868280) (lf 15369420854)) (node (lf 12416524455) (lf 114912656949392) (lf 3473719) (lf 12416524455))) (node (node (lf 1171471) (lf 8929061900174174208146) (lf 121510733439131) (lf 3424633)) (node (lf 118209782145171) (lf 1531963) (lf 15906480301) (lf 14630469662)) (node (lf 157232243326990) (lf 14027399367) (lf 3260675) (lf 117660629778496)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 3195205) (lf 90067113590792198824411146)))) (node (node (node (lf 1543626759) (lf 26941189349415) (lf 16443449557) (lf 3539287)) (node (lf 7674638256168252850312) (lf 1396146674501730326) (lf 8657805393) (lf 117657408552976)) (node (lf 17044376608787) (lf 35738221977629) (lf 2007157) (lf 1335397)) (node (lf 1417385) (lf 7315497035) (lf 3490079) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 5973401685) (lf 3424615)) (node (lf 14161436819) (lf 66524279136297) (lf 1941733) (lf 119856968712216)) (node (lf 120407060603027) (lf 581699) (lf 66528306077753) (lf 827438)) (node (lf 88859811084653856798556166) (lf 5436399631) (lf 3506479) (lf 16241279078))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3285391)) (node (lf 30238650327059) (lf 136901614297257) (lf 1117020815994978472) (lf 10469818396)) (node (lf 121506572230805) (lf 5839052807) (lf 1999084) (lf 136351656640566)) (node (lf 15637815465) (lf 63228026200147) (lf 3359035) (lf 15637815465))) (node (node (lf 3154255887) (lf 7852171315) (lf 990912328639266970) (lf 3219847)) (node (lf 1253401) (lf 32439015923739) (lf 1908913) (lf 868382)) (node (lf 106113677893777) (lf 14564335817) (lf 3350935) (lf 12885737536)) (node (lf 102266125508770) (lf 1089990970954121427) (lf 3342661) (lf 102266125508770)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 48934106587159) (lf 3490139)) (node (lf 3422740499) (lf 828762948696850582) (lf 193522637176912) (lf 133050571571216)) (node (lf 50029725442067) (lf 35738222010417) (lf 13724904574675183108148) (lf 868387)) (node (lf 1876141) (lf 14027432139) (lf 3227941) (lf 14630600794))) (node (node (lf 900812294115631238) (lf 11879653521) (lf 66526426882073) (lf 3211625)) (node (lf 86321931657363) (lf 35737953443865) (lf 1612345848116297798) (lf 10201415704)) (node (lf 120409073868947) (lf 827477) (lf 13872528070710125068344) (lf 16241279022)) (node (lf 1384489) (lf 183623811121166) (lf 3244337) (lf 136355683172466))) (node (node (lf 13624500363) (lf 102816485367955) (lf 1794139) (lf 3473779)) (node (lf 47832447049751) (lf 136901614280857) (lf 1630362445917274154) (lf 286750)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 3129472) (lf 119859250413626)) (node (lf 1400875) (lf 63227757748243) (lf 3350935) (lf 1400875))) (node (node (lf 25840603750407) (lf 7852236853) (lf 6241869901) (lf 3408255)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 1990771) (lf 1335342)) (node (lf 319523) (lf 8560262142083443769480) (lf 3547567) (lf 14362001475)) (node (lf 3288703019) (lf 1744981) (lf 3359055) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 5973385237) (lf 3539279)) (node (lf 1187857) (lf 16443154581) (lf 14832853205) (lf 83572547584016)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 134706483585203) (lf 12885426211)) (node (lf 1400995) (lf 7181262859) (lf 3244315) (lf 16643981379))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1540278906820018198) (lf 3318163)) (node (lf 10403094675) (lf 100617260679318) (lf 15302680738) (lf 10939990040)) (node (lf 50029859659787) (lf 106115288670369) (lf 16443662517) (lf 16644333688)) (node (lf 56628003282983) (lf 15906513101) (lf 3309863) (lf 868453))) (node (node (lf 2885902347) (lf 63225610018867) (lf 8120901657) (lf 3457387)) (node (lf 1237015) (lf 106115288719541) (lf 66527500755017) (lf 10469359644)) (node (lf 981886983751221386) (lf 1745101) (lf 136905574121688) (lf 117659958689846)) (node (lf 7046832169) (lf 663569) (lf 3359031) (lf 7046832169))) (node (node (lf 112711552966797) (lf 133603213598867) (lf 1558296054712647706) (lf 3342709)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 1941709) (lf 12885426206)) (node (lf 17044242358287) (lf 7047028807) (lf 3187075) (lf 133053390143546)) (node (lf 58827831894059) (lf 120410953392339) (lf 3522881) (lf 58827831894059)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 16443416787) (lf 3424599)) (node (lf 7674566190327676371080) (lf 31339772698647) (lf 14832738461) (lf 100065222246416)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 1099011914909499570) (lf 14362632278)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3408159) (lf 14362132566))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 118761685827734) (lf 3514795)) (node (lf 14161207443) (lf 35737953558569) (lf 958565) (lf 105563317338136)) (node (lf 85231410240267290920763402) (lf 12953452704) (lf 9150688575524852891828) (lf 548910)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 3408175) (lf 16643981413))) (node (node (lf 11476770955) (lf 63225878470707) (lf 119311441666201) (lf 3244397)) (node (lf 30238650343447) (lf 106115288719513) (lf 16712016073) (lf 117658213859356)) (node (lf 10478164998020038557708) (lf 6912811079) (lf 136904768684216) (lf 12214648886)) (node (lf 11342766217) (lf 1728595) (lf 3506487) (lf 11342766217))) (node (node (lf 1140973575) (lf 1482805) (lf 120960977617098) (lf 3449251)) (node (lf 118209782145159) (lf 33539064487979) (lf 1941737) (lf 827422)) (node (lf 1288046537603203086) (lf 14564270279) (lf 3285391) (lf 119859653066816)) (node (lf 90068884478223274941366282) (lf 120410953375891) (lf 3227973) (lf 90068884478223274941366282)))) (node (node (node (lf 2617368583) (lf 26941189349391) (lf 16443482325) (lf 3359067)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 1585337443753328720) (lf 119856431841296)) (node (lf 17044376608779) (lf 35738221912093) (lf 66528306159701) (lf 1876131)) (node (lf 1482921) (lf 6241787981) (lf 3522847) (lf 14630559834))) (node (node (lf 110512261177481) (lf 12953460909) (lf 5973401673) (lf 3457383)) (node (lf 15944596496403) (lf 66524279136281) (lf 2007269) (lf 10201374744)) (node (lf 102814874558603) (lf 614467) (lf 66528305946681) (lf 1876014)) (node (lf 88859811120682653817520134) (lf 5033746447) (lf 3522863) (lf 16643981414))) (node (node (lf 13624270987) (lf 92487031319405306755432466) (lf 1117012018962530504) (lf 3482023)) (node (lf 47830836371475) (lf 136901614297241) (lf 58830516477995) (lf 10469851164)) (node (lf 121506572230797) (lf 6912794631) (lf 1999068) (lf 105565599039546)) (node (lf 12416524425) (lf 63227623530515) (lf 3391803) (lf 12416524425))) (node (node (lf 25840603750411) (lf 4094107701) (lf 120410617757850) (lf 3416479)) (node (lf 84122774184073) (lf 1414163272303001642) (lf 15906709713) (lf 16241279006)) (node (lf 106113677861009) (lf 15638077641) (lf 3449251) (lf 12885770304)) (node (lf 94569476931722) (lf 981902380739747986) (lf 3211591) (lf 94569476931722)))) (node (node (node (lf 13355786375) (lf 1360113478899417102) (lf 48934106488855) (lf 3539291)) (node (lf 5570224147) (lf 101167352135846) (lf 193522637144144) (lf 136349106503696)) (node (lf 50031738724379) (lf 11806492703664571351088) (lf 13724918087123332661300) (lf 1335402)) (node (lf 1876149) (lf 14832738507) (lf 3260709) (lf 133055537627226))) (node (node (lf 1138699) (lf 12953460881) (lf 8120901717) (lf 3309929)) (node (lf 99516339658901) (lf 66524816023593) (lf 1612345848116297766) (lf 133051108442136)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 13872528070709319761976) (lf 16643981358)) (node (lf 3288670247) (lf 183623408467982) (lf 3162419) (lf 3288670247))) (node (node (lf 9887797121270329483274) (lf 133603213615283) (lf 51133398278219) (lf 3506547)) (node (lf 84023517438318590189256710) (lf 106115288604825) (lf 1630361895557480490) (lf 1335326)) (node (lf 990879889489084564) (lf 13423403142) (lf 1056889) (lf 12483076154)) (node (lf 32438747504683) (lf 63228026183699) (lf 3375425) (lf 32438747504683))) (node (node (lf 2080497671) (lf 12416622771) (lf 6241869853) (lf 3441023)) (node (lf 119307280507017) (lf 102816351084699) (lf 1666395641519816786) (lf 12214255651)) (node (lf 352291) (lf 1663051) (lf 3383707) (lf 14630469699)) (node (lf 4094009387) (lf 5973385299) (lf 3408207) (lf 4094009387))))) (node (node (node (node (lf 1335431) (lf 7315365933) (lf 7852499029) (lf 3162451)) (node (lf 79724190736521) (lf 1499191) (lf 14832853197) (lf 9663922192)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 134156727894226) (lf 12886237248)) (node (lf 1466531) (lf 58829979607051) (lf 3391773) (lf 119861129461846))) (node (node (lf 13355901063) (lf 26941189365777) (lf 118211661586583) (lf 3375457)) (node (lf 12013707411) (lf 1515577) (lf 827491) (lf 10200924184)) (node (lf 50031738740763) (lf 106115221553312) (lf 16712114389) (lf 12214255662)) (node (lf 56628540153895) (lf 15906611405) (lf 3162411) (lf 1876074))) (node (node (lf 5033385995) (lf 63225878454323) (lf 136903762043093) (lf 3506539)) (node (lf 17044108140563) (lf 101717107974297) (lf 66527500754985) (lf 100066027552796)) (node (lf 1286173) (lf 1876181) (lf 136905574121656) (lf 119858981978166)) (node (lf 7046897705) (lf 14027432081) (lf 3408183) (lf 7046897705))) (node (node (lf 918828891648401546) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3252619)) (node (lf 118207768879239) (lf 9150418326558640242840) (lf 1941677) (lf 548894)) (node (lf 157232243359766) (lf 5973352521) (lf 3195139) (lf 136351925076026)) (node (lf 58827026554891) (lf 133605092925651) (lf 3547567) (lf 58827026554891)))) (node (node (node (lf 89070240874630) (lf 15906250925) (lf 14295916693) (lf 3473751)) (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 995415378645057692) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 1099011914909499570) (lf 14630469667)) (node (lf 1384611) (lf 5436448843) (lf 3440927) (lf 14362165334))) (node (node (lf 92919001325703) (lf 11215841098488869093392) (lf 118211594469526) (lf 3539297)) (node (lf 12013756563) (lf 35737953558553) (lf 1876195) (lf 10201096216)) (node (lf 85232590957988797898440714) (lf 106115221553312) (lf 2039929) (lf 14362001454)) (node (lf 56628540137479) (lf 5436432455) (lf 3440943) (lf 16644874360))) (node (node (lf 13624254603) (lf 63225610002451) (lf 136903762043033) (lf 3309933)) (node (lf 47830836387863) (lf 136902151184567) (lf 16712016041) (lf 119857237147676)) (node (lf 121506840682651) (lf 56630687899719) (lf 16443613405) (lf 12214681654)) (node (lf 12416589993) (lf 50033618231379) (lf 3522871) (lf 12416589993))) (node (node (lf 25840603766799) (lf 3825639475) (lf 120960977617050) (lf 3539321)) (node (lf 819738705199775878) (lf 33539064487963) (lf 1941713) (lf 1875998)) (node (lf 88521223381137) (lf 15638012103) (lf 3293443) (lf 12885729344)) (node (lf 90068884532266470469812234) (lf 133605092909203) (lf 3260741) (lf 90068884532266470469812234)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 16443416725) (lf 3391835)) (node (lf 1204243) (lf 101717107957911) (lf 193520221225040) (lf 9664512016)) (node (lf 32437673631771) (lf 11658617006051033448476) (lf 66528306159669) (lf 835619)) (node (lf 1876137) (lf 7315529805) (lf 3178789) (lf 15369715802))) (node (node (lf 110512261243017) (lf 11879686289) (lf 8120901719) (lf 3539303)) (node (lf 46731190542357) (lf 35737953542169) (lf 57731273482311) (lf 15369175064)) (node (lf 120407060603019) (lf 680003) (lf 13872528070710125199448) (lf 835630)) (node (lf 100616656707719) (lf 183623811153990) (lf 3178801) (lf 16241279082))) (node (node (lf 11476885643) (lf 102816619602099) (lf 977398781112287384) (lf 3391859)) (node (lf 30238650327047) (lf 106115288703129) (lf 1630362445917470794) (lf 133051376877596)) (node (lf 121506840682637) (lf 56630687883271) (lf 1933532) (lf 12482797626)) (node (lf 15637881001) (lf 63228026216531) (lf 3522875) (lf 15637881001))) (node (node (lf 2080497675) (lf 3825639445) (lf 1810525) (lf 3359103)) (node (lf 101715094462613) (lf 1414163272303001626) (lf 15906513073) (lf 16643981342)) (node (lf 88521156264080) (lf 15638143177) (lf 3482023) (lf 133053792796736)) (node (lf 102266058326154) (lf 1089988771796639890) (lf 3244363) (lf 102266058326154)))) (node (node (node (lf 10134610055) (lf 1360113478899384334) (lf 1540279456911474758) (lf 3178845)) (node (lf 3422773267) (lf 101167352135830) (lf 1859683) (lf 85772107743256)) (node (lf 32437673615379) (lf 1441222253865304120) (lf 16712114419) (lf 16241279011)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3309861) (lf 136354072559706))) (node (node (lf 1812062219) (lf 864788446778294416) (lf 5973385241) (lf 3342697)) (node (lf 117108525703317) (lf 66524816023577) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 981870491076804746) (lf 1679561) (lf 136905641238745) (lf 102266795671606)) (node (lf 3825541159) (lf 1712209) (lf 3277107) (lf 3825541159))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 51133398278171) (lf 3539315)) (node (lf 84023517546404981246148614) (lf 136902151184553) (lf 1941613) (lf 376862)) (node (lf 990879889489084556) (lf 1646665) (lf 8658034753) (lf 15369453626)) (node (lf 58827026571307) (lf 102157552558725185994768402) (lf 3408193) (lf 58827026571307))) (node (node (lf 3154239495) (lf 12148170901) (lf 6241820701) (lf 3473791)) (node (lf 101715094446217) (lf 12550815914) (lf 1666395641519816754) (lf 12215148598)) (node (lf 417827) (lf 6107537483) (lf 3178765) (lf 835651)) (node (lf 7315234859) (lf 6241820755) (lf 3440975) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd223dec3eb0851 0x1bc10e47bf86e6 0x162e33c858a8f83 0x1ae23e1c1670bba) (w 0x19e42ee47c5888a 0x1f2609381668f8f 0x1f2e3cf86f70ece 0x17923e6c0a90601)) (q (w 0x1f3e19185e58af6 0x178a3e2c7c50f69 0x1f462c983230af2 0x11623e9c66d0cd5) (w 0x11341a447d586e6 0x16ae33c85aa8faf 0x1f66335866d0c51 0x156a3edc58b0c4d))) (q (q (w 0x14ea2bec57d0cee 0x19da335c5750cd6 0x156c31387dd8cf2 0x174a3f0c49d0fbf) (w 0x18942cf45d38cf2 0xcf43f1c18d0be2 0x18d62bb86348fcb 0x1f7433447e78982)) (q (w 0xa7a3f4c55b0fbb 0xfac23647eb854e 0xe6e1cd87be8fdb 0x16523f7c6270939) (w 0x49c0b487f18af6 0x86a3f9c55b0d06 0x98417f47f58356 0x1fe6340855a8fef)))) (q (q (q (w 0x1fee2ad857b0d05 0x19542c845958b2a 0x68415247fd8b62 0x39c21647ff8982) (w 0x200e09381689003 0x3a402c1e50439 0x16f2403c18704ca 0x94c2cb85bd8ce2)) (q (w 0xac41474253831a 0xdac1b9842c9013 0x20363fe81689017 0x154a407c27d04cd) (w 0x113c2a648118416 0x205616b819e9027 0x3a40bc4cd0a89 0xb4408248198e1a))) (q (q (w 0x18ae316862a9037 0x19fc300c6550c01 0x207e11c832e903b 0x1ab2410c5610dc9) (w 0x18b430148238ac2 0x1722412c5b30c07 0x1f6c24d45758aea 0x185633c86148b93)) (q (w 0x19d42ea48278c4e 0x20a62b087548bab 0x3a415c5610ed9 0x1c1c00747118e22) (w 0x1c0e381800e8e0f 0x173a33ec67d0ab5 0x83c19647fb8ff6 0xb7440a482d8aae))))) (q (q (q (q (w 0x1f5e22487d6902b 0x154a2bbc5770b61 0x20c6259882f896a 0x5060a180090281) (w 0x50e1a48715001d 0x17742e2c6790b89 0x17362bc85cc8e2b 0x1542419c5930526)) (q (w 0x183241ac4b3096a 0x20de2c7860d8cda 0x15d42c748398846 0x164c2e682949077) (w 0x1bfe37f800e8b9b 0x156c2d886550cfd 0x16d241ec21f0b63 0x18342ff45b58af6))) (q (q (w 0x1d141588792907f 0x121c1a448418ed6 0x1d1421b87529087 0x15e62bc8592908b) (w 0x1662423c44f0a91 0x17460c685d10ce6 0x16fa424c2d5053d 0x15b62ce82550ada)) (q (w 0x1c363c5870d033d 0xbfa425c5e90679 0x2052426c185030e 0x168240ac84d1062) (w 0x1f8a2b9c18d0ae6 0x152213bc33d04ee 0x15c17f45a18a3e 0xfb421547e38602)))) (q (q (q (w 0x60c0c382a4909b 0x214628f8508909f 0x189c2fdc6790bf5 0x214e33a86168cf3) (w 0x164242ac51f0a89 0x21661dd88578c02 0x1de242dc55d0ded 0x1d4a42ec5610aba)) (q (w 0x8d4196485f8aba 0x218e41c816a90c3 0x1e622ffc66d0bfd 0x19da432c7b307ae) (w 0x19de2ad83210f8e 0xb023e3c7d102d5 0x3a160c7ad0ba2 0x213c00746fb8df6))) (q (q (w 0x213e25086f28fa3 0x9fc06148678dea 0x21ae2ae87b490d3 0x21b625784b50a0d) (w 0x21be10f87fd02d5 0x1b4a0dcc1830371 0x21c63b086f1022e 0x164c340c62d0d01)) (q (w 0x21ce2ca816a8b27 0x151a43ac25705fd 0x1cf243bc4b1096a 0xb9a43cc72f086e) (w 0xc8a43dc1930332 0x19b432c487d8456 0x11d41ce838a90ff 0x73c11f488188de)))))) (q (q (q (q (q (w 0x1d1c0d58798847f 0x195c33a85c69107 0x221e13e8300910b 0x165c444c6710ac5) (w 0x79c445c18d0002 0x111429d488d83be 0x224633a8656911f 0x2449c1e50441)) (q (w 0x16b22b1c5650ac6 0xac435f45658cea 0x79439e4895855e 0xac439548978ece) (w 0x15ec2eb48998e4e 0x175e15a888e8af7 0xc8a447c1ab0981 0x144c2a8489b8562))) (q (q (w 0x227e2898554913b 0x210a450c2b10dc9 0x228e2368843890a 0x155238ac7150521) (w 0x159432b48a58502 0x13f426f889c8caf 0x229e23b889e913b 0x1912454c13b08dd)) (q (w 0x93417b48ab8caa 0x22be0f284da915b 0x171c458c6750c81 0x22d616583289167) (w 0x190a45bc4df0aad 0x13f426b86590cda 0x22e62bd82f48cb3 0xa3a2b2c5650c81)))) (q (q (q (w 0x10542ab46418356 0x17a433886069177 0x22f629385548c0f 0x11d245fc2b50ef1) (w 0x19b431948c187d6 0x94014842e8cdb 0x231620883489187 0xd22463c0a90855)) (q (w 0xa92464c41306f2 0x64c17448cb8482 0x1dcc2508774919b 0x227644e84d6919f) (w 0x234626185130a89 0x136a469c4c30a99 0x15dc10e48d59156 0xa7c0e581b891af))) (q (q (w 0x2bc46dc2a511b3 0x1a96352800e91bb 0xcf400088890bd1 0x90c125888a8bd3) (w 0x63e0c7800e9113 0xcb419581cf05cd 0x238624f850891bf 0x1542471c2610549)) (q (w 0x12bc25248e58826 0x65c01a8348894b 0x239e1308300806b 0x141a400c7d71001) (w 0x23a61f4846f082a 0x23ae2a281d70a91 0x23b6217836d0855 0x11ba2b6c56d0319))))) (q (q (q (q (w 0x59a1cec475073a 0x98428848ef819e 0x23ce33a858c91e3 0x1f762ad87dd0a75) (w 0x19ea47ac7df0931 0x156c23188f790a6 0x11b402c838a91f3 0x20ec0b548fb88de)) (q (w 0x141429648fd8522 0xbcc28148ff8502 0x5c4195490189ba 0x185e47986169207) (w 0x23ce09384670f92 0xf3e1ec83cf0bd1 0x24161c1811908cd 0x191632286550c31))) (q (q (w 0x127232ac28105fd 0x45c0b347db8fb6 0x11944138498920f 0x156c2c98168904f) (w 0x1972484c0810b27 0x197630d84fd0c5a 0xa42485c2610a11 0x19e41db490d8ff6)) (q (w 0x59a488c49d121f 0x20ec14849138b2a 0x108441b816a922b 0xc1e1838728922f) (w 0x59a394c7db02cd 0xf0c24e47db9072 0x24660e481b89073 0x1a062ad86810c21)))) (q (q (q (w 0x24761a8891b8846 0x156a48fc5950f91 0x10442aa467b8cf6 0x6dc16882a29243) (w 0x249623b85549247 0x1a9a2f9c5f30679 0x18b4308492781d2 0x24a606d891a8c23)) (q (w 0xbec495c57b0d05 0x179c2e7492d8ab6 0x10a4013842a8b9f 0x24be11c83288bcf) (w 0x24c62f3835d0851 0x940dc49338862 0x24b249ac29d053e 0xb543534937824e))) (q (q (w 0x24ee06d81669273 0xcf249cc9390e4d 0x147c28345ed8bda 0x24fe28f8550927b) (w 0x23d24a0c12705f5 0x251623b89438862 0x154a4a3c12708cd 0x17c419e49498a3e)) (q (w 0x13040e084ca8be3 0x38c353494b8976 0x253621884450856 0x1c41dc86790935) (w 0x181e303833c8cf3 0x11d230dc62d0c35 0x24ac2ad494f827a 0x254606d82909257))))))) (q (q (q (q (q (q (w 0x249a495c92b05ed 0x22663958899057e 0x23d22ffc5ff0c65 0x1f7c24d463388ee) (w 0x11924a9c477124f 0xca247bc55b11ee 0x20742ad495583ae 0x255e0388168903b)) (q (w 0x21a24acc2cf0a91 0x6242524869814e 0x9ae0c3826a894b 0x9a2296c4b50a59) (w 0x6140f94269830e 0x7d60c281f483e7 0x7da133c18704cd 0x12c426941f7830a))) (q (q (w 0x203e0c3880e89a7 0x23fa464c4b51191 0x5f40f648ff896a 0x132625484c883db) (w 0x127228dc4ad0a35 0xccc1ac495b8ac2 0xe2619a838886b3 0x132a0f7c17d03dd)) (q (w 0x12b428e44cb8952 0x9560bf82548a3b 0x6c2128c17f04a1 0x12ac27141b182f6) (w 0xf8e19b83e289c7 0xf821efc33707bd 0x5f40f543e1866e 0x6d60bd81b483d7)))) (q (q (q (w 0x128a0d9c17b0365 0x15742eb44a38302 0x248e07289228baf 0xb02129c17f04a5) (w 0x5f444642c18e46 0xf3e19b83ce911b 0x22b7c56f0001 0x159c00045718ae2)) (q (w 0x15a62b480008acf 0x632000c56b0001 0x16640c6456b8b2e 0x16662cd818c8b2f) (w 0x6322cdc59d0319 0x17ac19e418d8b3e 0xcf62f7833c8b3b 0x156a2cfc6830ab5))) (q (q (w 0x19d42c3455b8cfe 0x162631685888b0f 0x16022f5c6710c61 0x19c42d345818ce2) (w 0x159e33985668b4f 0x16722cbc6730b2d 0x199c2b4459d8ce6 0x166633385988ad3)) (q (w 0x22f6c6670bd9 0x194c2cd40018ca6 0xcf6329833c8b37 0x17c22b7c6250add) (w 0x176c2e145ef8c4a 0x15c62ed85708b87 0x3a0c1c183001d 0x62400741918322))))) (q (q (q (q (w 0x6160c2800e8313 0x3a0c3c187001d 0x1c4c00745db8e12 0x189636e800e8be3) (w 0x3a316c719001d 0x1c9400746318e42 0x199e38e800e8ca7 0x67a007c689001d)) (q (w 0x2c0cf4007800e 0x36006819e8017 0x67e25383390945 0x203a251c40d11fd) (w 0x1c0c34671852e 0xc3418f46738016 0x131426387e48ceb 0x1a0e2a083288cff))) (q (q (w 0x236a344c05703e9 0x4fa36ec005015a 0x2c4180470980ae 0x1c662be85dc8e27) (w 0x14422e0c56f0b81 0x5a238ec509081a 0x1b7a390c3bd10ae 0x185c234472582d2)) (q (w 0x36406a857091ff 0x2cc1fa495d82d6 0x258638c832292bf 0x1bea305c5710c15) (w 0x258e005800d000e 0xca2470c24111c1 0x72414e4965854e 0x4441e6846e92cf)))) (q (q (q (w 0xd541dd49698842 0xb7c4b1406d80da 0xc7a4b5c73505b2 0x18041de496d8e32) (w 0x1036206855492df 0x10b24b8c1670dbd 0x17bc31e4973818a 0x25d62b8863e8c7b)) (q (w 0x13224bbc89109f9 0x183a4bcc5970c76 0x128420f84d71156 0x183e1eb838306a2) (w 0x10ac2f380a90df5 0x25f648986de92f7 0x11bc05480590df5 0x25fe21585e708da))) (q (q (w 0x154249cc93b1271 0xdf423649818a4e 0xf342154983879a 0x1b7605986dc930b) (w 0x261e08882410601 0x240a32ec65d08c5 0x8c2174989859a 0x263623b85569317)) (q (w 0x138a4c7c4a50a0d 0x13744c8c4d703fe 0x265627285569327 0x15524b1c73512c5) (w 0x13942a949978a46 0x181e30383e09333 0x23e24cdc38308c5 0x5c1ac48f98706)))))) (q (q (q (q (q (w 0x267603e85e886b3 0x137c26b84a10e6d 0x22c44c687390706 0x12341a4499f8cf6) (w 0x15cc32849a18916 0x239620888e49347 0xee41db85f506b1 0xd6622084910b3a)) (q (w 0x17d61a583cd0851 0x10b421480ad07f1 0x1cdc2508992934b 0x15c24c9c67b1162) (w 0xe0c4c949a780fa 0x249c1e085ed0c9a 0x1ccc220843d0e72 0x264e47a873d0e5a))) (q (q (w 0x264a4d4c23d0659 0x18241f04993933e 0x119c19e86df0242 0x19ec49388530782) (w 0x1cb4399838311f2 0x110421b843d0e72 0x1caa1f0c73d1326 0x267e111823d0646)) (q (w 0xef21f0c3e111e9 0xd4e1a984230026 0x25f622f809d12f9 0x25f423481210dbd) (w 0xee41aa80410ae2 0x180c26d8359076e 0x19ec3fc88531162 0x1be426f87390706)))) (q (q (q (w 0x11042f98491086e 0x11e423d872d0e66 0xf8439e84770aae 0x14f413c851a86b3) (w 0x148c1f3850692fb 0x25f64be85369357 0x4324d6c89f0fb9 0x1a9c226816f0066)) (q (w 0xa9c3958899057e 0xcc611e83309133 0xa9c44c89af82e6 0xedc1e2868b135a) (w 0xcf4330897d096e 0x135c4d5834906be 0x139439c84a50706 0x1cb4399873509be))) (q (q (w 0x11e423d84770e76 0x19f43e9847d0d8a 0x1fe4301867b1162 0x11dc39e85570e6e) (w 0x12de1ac899307c2 0x155c26f84db0e71 0xef41e183cf0082 0x107c22e8353076e)) (q (w 0x1fe430688b10c06 0x1cdc1a8867d0cf6 0x1be439984b70e5e 0xd641f0847b08ee) (w 0x964292850886b3 0xe1403b83bc87c3 0xf0c1e085f30ae2 0x1ce436f80d9093a))))) (q (q (q (q (w 0x180c37c872d0e66 0x2741ff87f90c56 0x19f4306841f0846 0xe441db44b786a2) (w 0x12dc3974899872a 0xaf40c644b790f2 0xc84191826d062a 0x8f411d872b12c6)) (q (w 0xc5637c87330446 0xe2a25bc4b70e6d 0xf0c2f74993873e 0xc5611b83149363) (w 0x188424149b38d16 0xf3428346218bda 0x13f405183de936b 0xec439249b789fe))) (q (q (w 0xdf42388111093a 0x1ce439b84a109ae 0x1fc423b855709be 0x18ac33d88b10b3e) (w 0x1c961ac87310ff2 0x23ec272831509f1 0x17bc331897d0986 0x11dc39687330c42)) (q (w 0x5bc04643158e62 0xe842178459003a 0x23ec03580c5067e 0x1bec36f816902ce) (w 0xfec23f86c50266 0xf041e2868b062a 0x44439e83bf0786 0x11bc236805912f6)))) (q (q (q (w 0x1cc439d83eb08ee 0x1f4c3158725093a 0x19f43fc85e50fe2 0x4ce1ac84b70b3e) (w 0x10b218ac0c512e1 0x14c418a84bb0696 0xf3423884fd0222 0x139426b88fb06fa)) (q (w 0x10c439e855709be 0x1fc439887390942 0x19f443f866d0b3e 0x11dc39b867b1162) (w 0xc560998359096e 0x1cea392c3eb12fd 0x4cc2188725062a 0xd643988477096e))) (q (q (w 0x15cc31f413391ea 0x26dc051860a862b 0x14c40d784fd09fe 0x1c9c25d84c1007a) (w 0x179c074834b0df6 0x1cb44a6842b0852 0x10f421b84310df2 0x135a25bc4450d4e)) (q (w 0x17cc2b5838109c2 0x69c01e85710ac6 0x39c39386fb049e 0xd2c1aa842d01d2) (w 0x14c428b84bb097a 0xf341f684fd0a06 0x1be43968733096e 0x1cc421e84410862)))))))) (q (q (q (q (q (q (q (w 0x1cdc25084450d4e 0x19ec336887f1162 0x21e439d87390cfa 0x12de1ac873d0266) (w 0x179427c856f1365 0x153c089807100fa 0x141c48988730b3e 0x1b7c362803d094a)) (q (w 0x3141b5836f0df6 0x10a42f388430912 0xfac392894d0856 0x1be43968735096e) (w 0xd6439888790862 0x240a099c73d0266 0x21a40854359902a 0x138609c8300896f))) (q (q (w 0x59a298c0770bd1 0x90414846c58b92 0x149412e85088df7 0x1c9e1a8841e8e4b) (w 0xfdc43cc0b30e25 0xd041b589a4929b 0x25ee1be847092e3 0x24058838b08e1)) (q (w 0xa724bfc8fb07ee 0xd6c21649b384c2 0xf341be889c936f 0x9aa44ec46f08e2) (w 0x26e615282a304fa 0x153c153899f09f1 0xc8a4cfc5450a9a 0x13344cf49bb854e)))) (q (q (q (w 0xefc1e284310d16 0x4cc23b849b11ea 0x167c2f287f90c56 0xf6c06a84248d17) (w 0xf0c1e08530933f 0x107c1db83bd07a2 0x14c61a88353133e 0x26f622584470691)) (q (w 0xd224ddc5e51375 0x2672228c45308a2 0x14c41de843300ee 0xf041e18351133e) (w 0x10441d187be8a63 0x26fe170854c933b 0xeda345c68b1085 0xd4430886030a62))) (q (q (w 0x44447789388a63 0xf34298837d08e6 0x15342a2851309fa 0x1ccc1a884bb0986) (w 0x11ce2bc86f90e5a 0xd2c27e88d10975 0x314215842d079a 0x1cbc44e81111226)) (q (w 0x19b43fc813308e6 0x19ec458867d10fe 0x1b7c39c87370942 0x151a239c73b0e62) (w 0x1692468c5290592 0x70400c81b10ade 0x267c4948423070a 0xd4429884bb0982))))) (q (q (q (q (w 0x128437c872d0e66 0xffc2f941b18c22 0x1dc27e83c30ae2 0x127447a80cb018e) (w 0x154448981690a26 0x189c37c872d0e66 0x21fc3fc85790afa 0x1a9c08884e50cfa)) (q (w 0x26f4227889d071a 0x21fc45881b10e5e 0x1fe433e867b0cda 0x11cc21887370942) (w 0x1cc439d81330e6a 0x1cd434587390dbe 0x14a42aa41b18e62 0xc0c05782688383))) (q (q (w 0x21fc27e447385fe 0xb4c2a645318cfa 0x135c26f898c8d17 0x1b7c09381ea8d4f) (w 0xf74022856f0b52 0x7fc35388f908ce 0x12ec26e84d706aa 0x19b445887370942)) (q (w 0x1fe433e867b0c36 0xe0c39d86f90e5a 0x1be626181b10e72 0x22c439b84a10d4d) (w 0x1ce41c1873b0cf6 0xbcc18347338362 0x151428984ff0482 0x119c26e811103b6)))) (q (q (q (w 0x19ec30d887f1162 0x1cdc25087f90cfa 0x1cec09986f90e66 0xbce0d887390706) (w 0xbca183c3d70e4d 0xe0c25086a71286 0x1cdc33d88b10e72 0xc1a0d8c73b0362)) (q (w 0x21fc33e42f38d02 0x1a9e1f885108d03 0xd2237cc23709f1 0x24944a147338746) (w 0x23be09981b10a3e 0x154a494c0610115 0x26d447c493989ce 0x147c39c89b5894a))) (q (q (w 0x24fa4e0c1330362 0x210c4e1c34909ca 0x270439843e987d2 0x1334252850707d2) (w 0x23bc28f85450e6a 0x147c49281330362 0x1422099c1330362 0x3ba0d8c50712be)) (q (w 0x139422848ef8006 0x1f960de87e492bf 0x8be11785970b71 0x13f428182730a39) (w 0x270629383488b73 0x15124e2c8bd0691 0x26041a449c78a9e 0x2ac18049819086)))))) (q (q (q (q (q (w 0xcbc0e8803a9393 0x1566251855883a3 0x123a3ecc7d90931 0x69c25e49cb8682) (w 0x4440b449cd898e 0x274606d816a939f 0x158a4e9c26f04a5 0x11524eac56b013e)) (q (w 0x185c0b649d786ee 0x1fa63f4853c93b3 0x13724edc5ef0cc5 0x10241fc41e983d2) (w 0xe7e1cf855693bb 0xd224efc8b709ad 0x227c27e49e1874a 0x147c2aa49e3879a))) (q (q (w 0x279e1eb842093cb 0xc024f4c3d7083d 0xf5c48b49eb900e 0x3441494917819e) (w 0x9442e185f293db 0x14a42a445c384e6 0x27c629f855493df 0x14fc1a483a70aa5)) (q (w 0x27ce208873506ee 0x155c2aa84e51381 0xca24e0c735099a 0x10541a449f592d6) (w 0x13d44e083a30aa6 0x154a27ac73506ea 0x139c4fa49f78a52 0x13cc341855293eb)))) (q (q (q (w 0x14a42a3468389da 0x8d411c896b12c6 0x15124fac9f513f3 0x155a2a8c551133a) (w 0x1cba4fdc735133a 0x19741a483d712e2 0x27ec2ab84770746 0x147c293873b0942)) (q (w 0x27d427c85510a26 0x1ce41c1868313f2 0x1574395873d0e6e 0x154639887350ac2) (w 0x155239bc0cd11f9 0x14942a947398a4a 0x191e301864693f7 0x4ca4fec57b05f1))) (q (q (w 0x27d427c45518aa2 0x27064e089f593f2 0x1cac4e089f313e9 0x27062ae873d0ac2) (w 0xd244f9c40911f5 0xdcc4ce855709ca 0x154409987351382 0x27fe2ae873c9383)) (q (w 0x1cac39e868313e9 0x1a0e09985610aba 0x155c273896b0a99 0x5dc196496b89ea) (w 0x13d44df89f913eb 0x25ac42183c90912 0x1cd44e085610e56 0x27fc09986830aa2))))) (q (q (q (q (w 0x47423241338266 0xe64202827689eb 0x52c0a481c30406 0x9de15f87528407) (w 0x94a202c0570309 0x48c2b84253813e 0x8a42b54551823e 0x4942b74683844a)) (q (w 0xe5c271472b8242 0xc2415b831e8e6b 0x894114818c92d7 0x3400586fe93ff) (w 0xf143464a018e96 0x281609c83029407 0x141a500c0071401 0x218a503c4130812))) (q (q (w 0x276c4be4863819e 0x28063a58a0093b7 0xcb2504c2d70655 0x9941804a0b8466) (w 0x283e2b087f8941b 0x1a9e37f88070d4d 0x148612e85210a11 0x284618180af05fd)) (q (w 0x11ba509c11902d1 0x68410f4a159086 0x286626f84d8942f 0x285a2a5c5130a95) (w 0xa041344a178b6a 0x13f444282929437 0x15142a68513054e 0x28761d28556910b)))) (q (q (q (w 0x285250fc5b50439 0x2886217842b06da 0x1444283828104cd 0x10ac1b6835c9447) (w 0x289e1f68a25885e 0x1442514c3eb0a21 0x28ae1f585070502 0x1442516c1fd1115)) (q (w 0x28be1f58a2b04ce 0x6540e5826b053d 0x222a518c9b90372 0x123a519c1ad034a) (w 0x28d62aa8553074e 0x1eba51bc4a109f9 0x22442804a3990ee 0x86a51dc5c7049a))) (q (q (w 0x9341474a3d8b6a 0x29061408552947f 0x222e19c84a71115 0x10b2521c2350651) (w 0x26e2522c37706de 0x11c2523ca310042 0xfde4a783f70816 0x232a4a7c8b709b5)) (q (w 0x12843cd48cb8342 0x46c05a81489493 0x46e25084fe816b 0x1a1a525c51f1215) (w 0xeea526c0730102 0x2044394a4f86a2 0x190632089c094a3 0x167a4e0c0db11f9))))))) (q (q (q (q (q (q (w 0x20437248b99172 0x2c003863094a7 0x1c3814a558f56 0x2a52bc75f0016) (w 0x1bbc0034a598dde 0x296c52c862494b7 0x295e0068a5694b3 0x296e235840b07f1)) (q (w 0x2966377800d14b1 0x155c2a984150a59 0x2c006870694bb 0x14ea52fc771000e) (w 0x2c428547d98fb2 0x298e20583f494c3 0x7d245dc8bb0a59 0x82c0fa48119022))) (q (q (w 0x299640884150aae 0x1a7a533c27d05fd 0x1aca534c6d9088a 0x134a535c79f088a) (w 0x17ec1dc4a6d948a 0x29c61c183b694df 0x1862539c3830771 0x1866231834b12de)) (q (w 0x25be16c82df000d 0x154a53ac1f10605 0x14c1814a7789e2 0x29ee250874c94f3) (w 0x283253ec2090605 0x11ac5314a6194c2 0x10ac2f380ee94ff 0x2a0e421848e9503)))) (q (q (q (w 0x2582399c4150e65 0x8ec52c4a858ac2 0xcc0834a87846e 0x154c39985569513) (w 0x1bd41eb86e88e67 0x216c1e689490852 0x1804429855b08c6 0x29341c183b90bfa)) (q (w 0xdcc1df86df0de6 0x155c23b83c906d6 0x26fc4fa446389ce 0x249c2b0885b0dca) (w 0x1b942b089268bfb 0x1bac24485fd046a 0x139c2ab847708c6 0xf241ba8373077e))) (q (q (w 0x1fe430183b888c7 0x118c39945fd8706 0x13e2231c4e70dde 0xe3c3f244d389a6) (w 0x126c25e84d70402 0x18d44558323063e 0x156c22185e50c4e 0x158447a859f0afa)) (q (w 0xb6416d86e50d42 0x14842a48867054e 0x9b437686e70db6 0x12942a284c30de6) (w 0x123c1fd84110de2 0x221a1fdc47708b6 0x14862a38a670d12 0x210c4d083fb0dd5))))) (q (q (q (q (w 0x14a43778521099a 0x27dc26f81c1074e 0x14862b088f487f7 0x13e42b083bf124d) (w 0x153c16f81cf0dca 0x11dc26788eb0a9a 0x6ac2e789ec8fcb 0x1b7c378862f0dd2)) (q (w 0x15842728499137a 0x1b9435086e109f2 0xb7c17182d3039e 0x10c423b84cf054e) (w 0x1f824f6c6ef133a 0x1a1c37283c50ac2 0x153c27c8a870472 0x10c44ce89ed0a8e))) (q (q (w 0x1f9626786ef0fca 0x1bc44bf860f0dd5 0x1ba437986f50862 0x27d634084fe93db) (w 0x137c27289bd13d9 0x155c3f286ef13db 0x1f942aa851f0a4e 0xf3421486e89517)) (q (w 0x130427e834b06a2 0x18d444888670356 0x156c33d86df0de2 0x1b9437085610dea) (w 0x144c28f82df05a6 0x2a2c36fc8eb0a9a 0xfee1fd8a59099e 0x151236fc4cf0dbd)))) (q (q (q (w 0x10e43034a8b8a52 0x9341cc80b706ce 0x52c0a4849b0932 0x18ac17b84f5016a) (w 0x178c2e986150b0e 0x47418f85dd0bbe 0x268437586c1061a 0x15842aa84771086)) (q (w 0xb2437286a10dc2 0x1bbc15382d905b6 0x133429486ed0dce 0x29642948a8b0a92) (w 0x2d61fd86e30dbe 0x27c420889990691 0x2d437784cd0a7e 0x11dc2188520816f))) (q (q (w 0x14a42a382d90dca 0x5243f28a588293 0x13e20a4c0b7016a 0x155a0a5c6ef13da) (w 0x147c293814b09e2 0x13bc399414b8aaa 0x2d4377814b06e6 0x1baa05ac149016e)) (q (w 0x219c37840b78706 0x52e1c184668293 0x1f3a1ccc3c90691 0x17fc25d43fb8446) (w 0x2694002835c8ba7 0x79426c45df87f2 0x1b7e412821e8bff 0x1f962b082af12c1)))))) (q (q (q (q (q (w 0x1f9e25087e70ab5 0x209621b84390d7d 0x1a824ccc4450d61 0x26643c949ed888a) (w 0xa0414e4825904a 0x10a41b789309333 0x2a2e21c86bc93e3 0xa8c14e80ab04d5)) (q (w 0x2a3e07486e8951b 0x155c02583ab00cd 0x2962033c15d02c6 0x199a548c239046a) (w 0x1e9c4b7800b001a 0xc024b7c2df05b2 0x104c2aa4a9384b6 0x2a5e05e810e952b))) (q (q (w 0x2a662f980750ae1 0x2a6e22882db152d 0x282252dc0b114b5 0x343394a9d82e2) (w 0x25c61b989708ce7 0xc7a445c1811115 0xcdc3034a9f8ac2 0x2a6e0ce8a9a8c0f)) (q (w 0x19fa519c17b1465 0x994530467f8952 0x2a86186867694c3 0xd441e280730775) (w 0x295e3af8a569547 0x11ba4c5c01f1315 0x128425e4aa588ee 0x2aa61a884be954f)))) (q (q (q (w 0x2aae16582c512c5 0x2ab613580050371 0x151a1aec35d0859 0xd3c1e74aaf8a3e) (w 0x2c00686529563 0x11a2559c7af000e 0xe0c26e4ab58706 0x1a263448300956f)) (q (w 0x22d243ac19910ea 0x3a414f48b58472 0x2a3e54786a09573 0x24e2322c64509b9) (w 0x139c2ab4abb8a26 0x2afe1eb84fc957b 0x22ee27388bb1271 0x1c005800d0311))) (q (q (w 0x95c3394189895e 0x17662cd85d8895f 0x179a560c3eb0a0d 0x44c2b84ac387d6) (w 0x32c2b84ac5822a 0x2b2609c8470958f 0x532565c6110849 0x9414f405d80ba)) (q (w 0x23120a6c2611366 0x2316215842f06da 0x13fa4d9c46b07e9 0xdcc2a641498292) (w 0x224427f437586ea 0x2a961e68aa4959b 0xef2567c24d0521 0x2302568c7f90c06))))) (q (q (q (q (w 0x1a92569c05700b6 0x1c35b800b001a 0x1a0428046b78d6e 0x2c00386668d03) (w 0x61256ac7a7001a 0x1b3a56bc00d000e 0x5a44018ad9822e 0x13fc32b821a95b7)) (q (w 0x18bc2da88048caf 0xf1417f84970e06 0x2b540c2800f00e6 0x19cc006800b000e) (w 0x153423b85290862 0x155c51c854713f2 0x8f411a84f309e2 0x14bc49783290446))) (q (q (w 0x13fc43f858e801f 0x13ce0938ad8892f 0x6ac2ff88b3051d 0x23ce1c188f29167) (w 0xb7c16c84e712c5 0x128445949f9801e 0xbfc52b48b3849a 0x6144fc862d1166)) (q (w 0x1c56a88510c62 0x6240058673001a 0x12cc26f84e71402 0xb7c16782d9054e) (w 0x100431e44b3801e 0xd940e284cb0726 0x130426e850309fe 0x794459821b097a)))) (q (q (q (w 0x22ac31a85770942 0xa3c2e388910b96 0x25bc31ec1ab049a 0x214452a82ff14ae) (w 0x6142f885db0c5a 0x2804153852f030e 0xb6416f8189059e 0x20bc0034189801e)) (q (w 0x3c16f82d90312 0x20bc00541898966 0xb6416f84b30312 0x20bc0064189801e) (w 0xb7c16c84b30312 0xb7c16c8963001e 0x150449c4189801e 0x1ac439b874485bf))) (q (q (w 0x1aa421c8916905f 0x245e4e087471167 0x20bc48b89c10ea1 0x293423189710482) (w 0x5cc0a783cb0602 0xb8416782a7091e 0x218429381331292 0x154c2a084f90746)) (q (w 0x12cc0c48235001e 0x5dc1e48842905f 0x13e4430819b05c2 0x12cc00785530a82) (w 0x20bc2448189046a 0x12841268762905f 0x882442c8850a02 0x1d9434d81e500e6))))))))) (q (q (q (q (q (q (q (q (w 0x15dc44888850f6e 0x6ac14985cb0b8e 0x1ecc51d8ace8b8f 0x1d122e3c5c70ec2) (w 0x22163a887471166 0x1d743b08a330525 0x93c12283370aea 0x23f42e3858f049a)) (q (w 0x33435845c782d6 0x23cc3ce46b181b6 0x1ac42e387b70eca 0x8440fb803d110a) (w 0xdac2448157134a 0x7e41e58177149a 0x55e1d184771292 0x55c0b983c91505))) (q (q (w 0x13e41d1832d08c6 0x144c2a085430a4e 0xb8416782a70aa6 0x62411a819b001e) (w 0x155c41781330966 0x157449341578966 0x157422288f48313 0x1af2259c6ab03ef)) (q (w 0x15743f0454183ee 0x47409386c08b8f 0x1b8c0678758905f 0x33c3a248858d56) (w 0x1ae2358c6b10d52 0x2412459c1ab019a 0x1ff440148f390a6 0x1c3164917843a)))) (q (q (q (w 0x258e3d1800b001a 0x21ba4b7c00d14a9 0xdf426d486f8356 0x28f42cf49f989be) (w 0x1d4c0d587b49403 0x28861f58a209473 0xdbe1b783770f79 0x28ee1b583730f79)) (q (w 0xd4451ec0810779 0x2a0e06d829294ab 0x202425e851311c1 0x1f4c2ba866d0a72) (w 0x38c073818491c3 0x2b66294885c959f 0x5a256ec08102d5 0x12242aa4adf8102))) (q (q (w 0x1512570c7870d9a 0x2582258c4b50962 0x7c43fb4ae38562 0x2b9e130850a95cb) (w 0x2332574c0ab0855 0x1bc0b448cd8332 0x1ba2576c12715d7 0xafc54f4aef80de)) (q (w 0x20e6220883895e3 0x181a579c1311031 0x21041914af58142 0x2be645584d895ef) (w 0x167a57dc1230ac5 0x18438649fd93fa 0x24ac145891295fb 0x144438e83f495ff))))) (q (q (q (q (w 0x2c0e06b85629603 0x1f72550c5611541 0xbbc4864b05904a 0x2c262b08676960f) (w 0x1daa585c4010a39 0x9344954b0d8ac2 0x2c4623e8926961f 0x1ec589c0d702d5)) (q (w 0x15e408f81230ac6 0x19dc5078aff0d06 0xaa44b64aff92da 0x7940cf4aff95fe) (w 0x4c00d82210982 0x1a0c2f5858101ba 0xa4c51f82430496 0x132a06ec1ab051e))) (q (q (w 0x67e25e84c106ca 0xace15981a3051d 0x17ae11081650529 0x15ac57dc11f15f5) (w 0x2c0e0698b02962b 0x22e224ac4410929 0x158457f48b983ca 0x2bc406e831c95ff)) (q (w 0x17942da85cf0cda 0x2bfc2b0859f0cfa 0x1e243bd87931082 0xc763a2876b0e16) (w 0x21443c782411171 0x151c26184bd093e 0x19f433681ab0a3e 0x22e43c74aff8e8a)))) (q (q (q (w 0xa9c57f8791049a 0x15842cf85e5153e 0x1cbc3ac831d0e8a 0x15844b6431d8ed6) (w 0x13fc585850295ff 0xc7618e878c9617 0x175c29084070a35 0x1d433280dd088a)) (q (w 0x4c11488890ae6 0x28fc17682210436 0x1f4c33688090526 0x167c33e85b50b9e) (w 0xc2418585610356 0x13641c984e281bb 0x3743c645d789ba 0x1dac18e87931082))) (q (q (w 0x1c2c3ac87450e5e 0x6c206ec77b0f12 0x27942458489094a 0x101c4134b178a3e) (w 0x144c28e8ae10806 0x4c2b7809d0a02 0x87c33281e305e2 0xc6c0c685730436)) (q (w 0x93451f8295055a 0x16d42e78b170f22 0x6ac33d859f1122 0x158438587890ef6) (w 0xc3436683090616 0xc7406e878d0a5e 0x1cbc3a287590ed6 0xc760b286e881bb)))))) (q (q (q (q (q (w 0x88c18e89650525 0x79417c821b0442 0x17542da85cf0f1e 0x1e340d5867b0b3e) (w 0x1cbc3a287590aba 0x1ba228ec79301ba 0x4c444482780ea 0x1e243bd8293104e)) (q (w 0x55c28e48898e16 0x1d42b7451d81ba 0x77410d4ae180f6 0x10f428d41dd8402) (w 0x15bc29c853d0cc6 0x4c4448827038a 0x86c11189650526 0x90c12582ed0442))) (q (q (w 0x157427d870b0ef6 0x6ac0ee87d30f26 0x24b418e82208487 0xa543c781e5063b) (w 0x19f42da85cf0486 0x6ac3c9855d0b3e 0x209e05982668487 0x3743ac81570485)) (q (w 0x90e39787450a3a 0xc762cf85b50639 0xc740f18b030dd1 0xa5415982ab0ad6) (w 0x16d42e781dd147e 0x1dec3c9855d0b3e 0x55c126870b0f12 0x1d640d582430f22)))) (q (q (q (w 0x147406e872f0e8a 0x194427140dd8f1a 0x78e35886e883bb 0xe62121c7fd0439) (w 0x79417a42ab878e 0x8ec11b870c863b 0xbd404f89d28733 0xf0c1db451d85f2)) (q (w 0x17e42f98389069a 0x17e628e831e876f 0x14e429e84030a35 0x146e57786928807) (w 0x572444c9a309c5 0xe4c0ee49a3817a 0x17fc26e857303bb 0x19ec45884dc93a7))) (q (q (w 0x17fa58bc4a115df 0x128458b857303ba 0x175445885f9048e 0x19ec11482250bba) (w 0x1e3445c86770afa 0x374143870b0f12 0x1cbc3ac81e50ac2 0x201404086e883bb)) (q (w 0x6457d45f98eb2 0x204110816910e6 0x156c2bb87f90af2 0x17e434186e9162f) (w 0x1e243bd855b0aee 0x79418485610e16 0x1e3c0ee872f0eb2 0x18fc0cf41dd8ed6))))) (q (q (q (q (w 0x200a58cc5730bf3 0xe0c4574b1b8102 0x2c7615886c6915f 0x1fba12ac5c104a9) (w 0x8ac44d45c1878a 0x15a42c2812e8fdf 0x5ac3fe8220825f 0x5fc04f82548ffb)) (q (w 0x226e50f859e84ab 0x8b6156822d0645 0x245606d89151275 0x9c418bc5d9062d) (w 0x287e1a8888e8bb3 0x4ba58fc0310215 0x21ca590c07700fa 0x2c8e372813314a6))) (q (q (w 0x21cc301841d0775 0xc02592c7f90fc2 0xddc22b4b27829e 0x2ca62a485470822) (w 0x1b82595c0630691 0x9dc3544b2d8102 0x22fc3564277912a 0x34435048bf912a)) (q (w 0x2b72068c4190d62 0x2c56b4b2f819e 0x14a416d854895af 0x18ce31985569663) (w 0x1192599cac50be5 0xd2220dc61b0836 0x212259ac9a1132a 0x6ac41e4849818a)))) (q (q (q (w 0xe3c03d8a98907b 0x119c50983dd07fa 0x214c1b387f108ca 0x19ec493859f11ea) (w 0x19ca54cc11908fa 0x21f259bc2370476 0x227c2804b39854e 0x1e0438d8a98913f)) (q (w 0x2cee3db86d50f4a 0x23d43fc841b1225 0x1a2634482fe8837 0x1a324b7c7ab12dd) (w 0xc7c115869d0562 0xac44b64b3d8642 0x229e45388f4967f 0x15e45074b418fba))) (q (q (w 0x264e02d89929687 0x1a425a2c1830539 0x3145284b4780e6 0x29420b80c29693) (w 0x30e3f889ce814b 0x17ca11fc23f0a99 0x1e02240c48108fe 0x2d2e19b877d11f2)) (q (w 0x1bda5a6c3130ae5 0xa8a59fc6e1167e 0x66445d4a17942e 0x106e093841a9177) (w 0x1b7e0d586df149d 0x21cc2cf80c5142d 0x164e08b8592942f 0x226a5a7c1e513f9))))))) (q (q (q (q (q (q (w 0x226e5a1816905e2 0x2d0e25684a90a6d 0x15f450b85dd1671 0x68415382a29673) (w 0x2d4e178821c96a3 0x2d4610f8b510645 0x2d5626f88af0d31 0x2d5e3c380db0e8d)) (q (w 0x249c429838f08cd 0x24d25acc47b0cf6 0x4d45794b5b895e 0xc002813e95e7) (w 0x2d7e257830096bb 0x19ca5b0c4cf03b1 0x49c39f4b638502 0x2d9e246855496cb))) (q (q (w 0x2d125b4c0bd0209 0x7341514b45830e 0x2db6243899496d7 0x2ce25b1cb630aa9) (w 0x225c3dc4b3980de 0x2dbe06a8912912f 0x204a44dc5611135 0x2dc61718813899e)) (q (w 0x8825b9c58301bd 0x96455c45b18b62 0x2f40844b75858e 0x5a41788b1696ef) (w 0x283c44d85790d06 0xbc618480810ac2 0x2042cf89bb142d 0x8ac59c489b8ac2)))) (q (q (q (w 0x2b843958b6e9377 0xc4082472b80f6 0x15a42c2812c941f 0x3940708624825b) (w 0x12561e1849481c3 0x2aa22c2c56115c5 0xd442604a178356 0x2c5e4ce815a95c7)) (q (w 0x155a58ecb1d0db1 0xf0c3f04b398912 0x2cc4074b6f886a 0x22a5bcc5070a12) (w 0x133c5574b7b841e 0x2dae5b5810c955f 0xa52161c5d10585 0x17a22e8c2ff0482))) (q (q (w 0xf0c0d68b7d87a2 0x1f9c20f83850702 0x10dc52a8a4f133e 0x18342ad860106a2) (w 0x79449b4b7f8cfa 0x24de12082610eaa 0x2ac62108ab10845 0x198c2f984c512f9)) (q (w 0x23d4395857108f2 0x1ec03a8ab101aa 0x18342be8669086e 0x11ec47a472b8cfa) (w 0x2502395c4370e56 0x11f4365494183ca 0x2ac621b85c692fb 0x24125c0c0c51645))))) (q (q (q (q (w 0x19144a34b8388fa 0xe1c234464583ca 0x2b5a5c2c125070f 0x2e0c3644b878412) (w 0x52c3794b898ec6 0x2e360d58aa69717 0x1bca5c7c3070f61 0x45c0b44b919636)) (q (w 0x2e560ab87b89727 0xca25cbc1570f75 0x10dc3ee4b99902a 0x1bcc57686989737) (w 0x2045c94aed8ec6 0x2e763b186f30daa 0x2e7e3b08aa30d1d 0x2ae25d0c2351565))) (q (q (w 0xcc225bc0e9096e 0x10c425b433182ea 0x2e9604086e29747 0x1e6a5d3c1751351) (w 0x12842ff4aed95da 0x2eae16e892e9753 0x4fe18087e3027d 0x1acc3558b1b0d41)) (q (w 0x2c00387108fc7 0x11dc55e400d801a 0x2ebe56b82fe975b 0x5cc5054bb18ce6) (w 0x363cb800c9767 0x1a125dac4450ecd 0x126c1e2869d088a 0xb244f74bb78932)))) (q (q (q (w 0x20c42578bae9773 0x2ed65da86aa975f 0xc9a5ddc2cb103d 0x18344b442338466) (w 0x26a24b4c67d1226 0x281c0d849a982e6 0x2ef60678a508363 0x12bc17f887515ad)) (q (w 0x2efe41881571176 0x2f065da890714d1 0x1a6a5e1c34508b1 0xa45184bc5878a) (w 0x21d25e3c6dd1372 0xf14537487584ae 0x202c3994a6f8c4e 0x2f26273823509f2))) (q (q (w 0x1ebc3c98ab314da 0x20c43394bcb82ae 0x2c125e6c9351486 0x2c160ab870d1576) (w 0x2f3e339800711b5 0x29b425283e11792 0x2c144188a6d82ae 0x2d245e58bcd054e)) (q (w 0x2c1645a84a507c2 0x2d760a7846b16b9 0x9ac002892f0371 0x2f2614f82a3114a) (w 0x55c45d8835179d 0x2d245e482c50596 0x2ef458288f508ee 0x22d45df4bc981e6)))))) (q (q (q (q (q (w 0x3cc5828bc9177f 0x24bc5594b05977a 0x55c25283e11486 0xb2c5a48bca9793) (w 0x2d2625283e11792 0x19844a585f50b71 0xe4c2ce833d0c76 0x224433684dd09b2)) (q (w 0x128433d867d1162 0x225c5a487bb0f8a 0x1eb43c288250862 0x23fa19ec1570f72) (w 0x29ac1e681690706 0x28a428880810222 0x2efc13084a50602 0x111441287b9067a))) (q (q (w 0x55c582843f0886 0x61219ecbbd01e6 0x16e62ab832d16ba 0x29622fac8311341) (w 0x17fa12cc93504b2 0x23fe3798867116e 0x962582c2cf001d 0x2d2619e8a43125e)) (q (w 0x296422284e70c65 0x1bdc5a482c50596 0x1b8a319c33d160a 0x23d423b86f111fe) (w 0x18cc33d88b1088a 0x18ce19e8b050dee 0xbfc14f80a90809 0x2efc130814d0602)))) (q (q (q (w 0x16e247fc633080b 0xc04104820b0162 0x98457287f711e2 0x29642528bbf0b73) (w 0x18cc47f82c50596 0x4643ad433d867a 0x2cc51846338d92 0x10b421582a30052)) (q (w 0x6e247fc0e91572 0x73425b40298052 0x3a421582a307ce 0x24d45568a8c95cb) (w 0x1d9c45c87b8955b 0x1f8c2738b38960b 0x88c19482cb0d6e 0x167c2bc85b5043a))) (q (q (w 0xf840f280810ff2 0x1aac35084a50d76 0x88c3e086849693 0x1ada342c329135e) (w 0x1a1416282cb1176 0x1aec0f2859f0b6a 0xcf435086ab1692 0x2422342c98902ae)) (q (w 0x1a84342869f022e 0x164a3e0c33d0d56 0xcc43b386d9149a 0x1f04166868502ae) (w 0x8840b2892c8b27 0x2e7412081a103ca 0x15e42da829f0546 0x29443fc859f018a))))) (q (q (q (q (w 0x241c3e486ce935f 0x2d7659d879a9693 0x1b42b884810311 0x44c08a8839078a) (w 0x1d5c36487610d1e 0x26bc0b487010eba 0x15f43138331149a 0x164c3fc86030af2)) (q (w 0x1b634287c1059a 0x3a089c4a11139 0x2b94374400f859a 0xf142e38431086e) (w 0xcc4521868704b2 0x1a1400786f7059a 0x23fa12cc06d0f82 0x2a8c2e386e90862))) (q (q (w 0xcc434386f1078a 0x1bdc3fc8603059a 0x1b43e08259001e 0x1b6406821c801f) (w 0x3c4188a4316b5 0x16e212cc3290472 0x44456f4593894a 0x82c3fc83030af2)) (q (w 0xb2c35b859314ba 0x96416282cd059e 0x101212cc00f067a 0x3c12c86a1059a) (w 0x2e7c3ac400f867a 0xcf6039869c84b3 0x342052c2850149 0x55c45d40d1850e)))) (q (q (q (w 0x101605587cc850b 0x222224ac55d0929 0x2d0c4ed44ab8956 0x16e62ae88388b27) (w 0xee2342c55f0fdd 0x27a43bd47c1878a 0x17023e6c3330f06 0x96634782590bf6)) (q (w 0xcaa2e0c20903e9 0x130c27c47ef858a 0x20e61a886f0901b 0xbfc5088135030d) (w 0x1bc50948898606 0x1bd434d879d0dae 0xcb41048bae913b 0x1e6247fc7ef0fee))) (q (q (w 0x61a4d7c6d3023a 0x10dc3ac49db84be 0x25ce1a589728eb3 0x2ab654681c91559) (w 0xbda56fc4b91401 0x10c44c24ae5822e 0x2d6e0078132930b 0x25024b3c9671269)) (q (w 0x1d643b34b9d8482 0x140c46584c0973f 0x10ac21683cd0696 0x21325d7c4a11197) (w 0x7340dc484d81d6 0x98446c88e28373 0x97c07588da839b 0x1f4607487d091b3)))))))) (q (q (q (q (q (q (q (w 0xa82471c0e9175d 0xb4458f42a1854e 0xc0c0f88b5e963f 0x1acc54c86bc83e3) (w 0x1a8c35786a10d3e 0x2a643d946a38d6a 0x1e8437886d30f32 0x61254cc7170efe)) (q (w 0x97e181830104be 0x210c1688037096d 0x2c7c0bc403783e2 0x2dfa0bcc2d116d6) (w 0x247c3cc4b1f8102 0x5725afc7610de2 0x10ac0ee4b6b9342 0x23a5bfc431086e))) (q (q (w 0x7720dcc9190372 0x2f0435049198842 0x29aa5d7c0c501d2 0x3a43508bb50f92) (w 0x12844804bbd818a 0xf341f586bb0d7a 0x244c238846f06fa 0x2ebc3508bb50912)) (q (w 0x1fe42bc80c501d2 0x240633d88911162 0x2a3e0628913151d 0xba2352c7d10d49) (w 0x2d140c7819101e6 0x25f43b641918d4a 0x160406f42e991ea 0x284c489884b0026)))) (q (q (q (w 0x1e2436686e916b2 0x16063fc85790f0e 0x1db2352c48908dd 0x17ca3e8c775156a) (w 0x4c06a857116de 0x1fa4185867e92fb 0x177415f8af112d6 0x2c6c37b4af18afa)) (q (w 0x2efe24486d8968b 0x26142324bc1822e 0x26163fc861b11ea 0x23725e4c913018a) (w 0x105c0b048dd8152 0x2f2e296804d082f 0xbca38cc71910f9 0x1bac37486f5086e))) (q (q (w 0xd725e6c8e70de2 0xd761fc83410812 0x1a8407488671195 0x19b443f8431088a) (w 0x1bd4378867d11ea 0x105e20b852c8813 0xc0c2aa81951795 0x11dc23e86c103e2)) (q (w 0x2f3437586ef0812 0x11ec2f9440991ce 0x5fc0c085028ddf 0xd3c2f985711797) (w 0x279c4f480d901aa 0x137c26d434f87ae 0xc0c2ab846103b6 0x1c7c3db872b02d2))))) (q (q (q (q (w 0x21fc3088579069e 0x1f4c5a1867b1162 0x11ec23c84770cfa 0x2f363fc862b0932) (w 0x36406a83610bd1 0x1c5c3d989e713d2 0x2d0c2e38611179a 0x11ec23c867d0fa6)) (q (w 0x2f363fc862b0932 0x155c50cc1db1431 0x1e443c784a10606 0x1f3423b8bcd0f1a) (w 0x1fe431586110932 0x29725e6c67b1162 0x7c418181951432 0x1e3c5e7c4a11433))) (q (q (w 0x10dc3c6878b0f22 0x4cc33d88b1179a 0x2425e6c8e7007a 0x2f342044bd182de) (w 0x1e6c58f8132979b 0x1e6438787950efa 0x1e1c20488e70f3a 0xe0c4ef4b1f979a)) (q (w 0x11dc23e86d70942 0x1a8c47186d693bf 0x2f2421884450232 0x21fc45889df11ea) (w 0x19ec54c8b3b0cda 0x2c7c20481330cfa 0x1ddc5e787748d47 0x2862471c7710ee6)))) (q (q (q (w 0x22c425089df906a 0x105c2aa4a198cf6 0x105e0f8805f032a 0x2a6623b87a70d32) (w 0x2cee3d584170d35 0x28643d184170d2d 0x238c4dd8a991676 0x19ec45888f508ee)) (q (w 0x2f3a20bcb5b0266 0x2f4435d4a199062 0x13bc2788a190d32 0x134029825714ba) (w 0x19ec45883030602 0x582026c9bb088a 0x10ac1fc840f0816 0x1af41fcc05f01d2))) (q (q (w 0x1a5a207c0090d36 0x103c02687c507f2 0x10c422288e31376 0x4cc33d88b1082e) (w 0x2c7c204800916b6 0x28921fcc8e70d46 0x294406288cb13ba 0x1284207c7990f3a)) (q (w 0x19b43ce800916ba 0x105e3cc867d10fe 0x128447a847713bd 0x22c43ce879b009a) (w 0x105c5ad876d0cf6 0x102458f83f90f32 0x13647383f90e62 0x97a1fcc8d90321)))))) (q (q (q (q (q (w 0x2c6c378404d809a 0x200a204c3070ec2 0x1c7c37a84178e56 0x15e420487b30eca) (w 0x2d0c3fc86110f9a 0x77421b867d0fa6 0x1026026813316b6 0x1b6c3738af10dc5)) (q (w 0x4cc5918add0fc6 0x31407487f90af2 0x1a8e47a847b08f2 0x3145af472b9462) (w 0x1cac0048a310e63 0x28c2395c00916b6 0x10243958445177a 0x13400487f90af2))) (q (q (w 0xd5c1b083ce8813 0x279c21184210e3e 0x28921abc9e70f66 0x25f4401435d86ba) (w 0x15e41a787650e3e 0x19f443f87f90c22 0x1f8e47a847b08f2 0x5f40bf892d0e01)) (q (w 0x200c1a983ce9007 0x10841b0845f08ba 0xef21e7c1dd0846 0x1d8c1a88383174a) (w 0x8ac5aa855688bb 0x24dc372445f900a 0x19fc2c948038eea 0x1b6c185830916de)))) (q (q (q (w 0x1f4c4a088b90dce 0x11e42cf857b0cfa 0x164e21b88f508f6 0x1c6c3c084170de5) (w 0x90422e88030b26 0x129427d80091602 0x19f43e98b430af2 0x77421b87f90c06)) (q (w 0x4a42f444178266 0x24b45b7838306a6 0x1ec40f28b010482 0x105c38b877f0ec2) (w 0x180c252803d0012 0x1f4c5a187f90c22 0x23d423d84790cfa 0x4a609981dd086e))) (q (q (w 0x7944968461129d 0x2d6c094435388ee 0x105e25185548253 0x1a8c22ec8db144a) (w 0x164e5ad88f508ee 0x164a351c3531721 0x12445384593809a 0x1fe4301876311f2)) (q (w 0x24de47c86f291c7 0x238c3518985024e 0x10b41e682410696 0x11145de8b7f11b6) (w 0x15e420481290862 0x4cc33d88b10ff2 0xd4a351cb5b009a 0x1ec439888db0482))))) (q (q (q (q (w 0x1a8c47a85930ec2 0x19ec45884090252 0x170a094c04d0266 0x27a4281853106c2) (w 0x21fc3fc861107ae 0x1b7451243538cfa 0xd4c0ee840981d6 0x126424e847908f6)) (q (w 0x2d6c2be8627050e 0x128404b87570eba 0x232a1a9c7610ec6 0x10c42228b9f177a) (w 0x19b43fc857906a6 0x1284381867d10fe 0xd4e3b287610ec6 0x15e41838b1b0de9))) (q (q (w 0x4cc3fc861103ba 0x2d6c026812906a6 0x158c09583868b27 0x27a400d83611096) (w 0x21943d8809713ce 0x164c38b862d0f66 0x186c30881dd0f9a 0x127409483530ff2)) (q (w 0x11ec23c86691686 0x2d6c2be86270932 0x10240c84097809a 0x25e5ad8129012e) (w 0x2ef42168bc716fd 0x10c421b844503ba 0x2d6c3fc8579012e 0x1b742884097809a)))) (q (q (q (w 0x1294381812b84c6 0x4ac58d862486a7 0x1fe41a98579094a 0x13409480970266) (w 0x128445b84d8812f 0x1e6c458847703ca 0x1d6c3cc867b11ea 0x77409984370f3a)) (q (w 0x13404b812996b6 0x19b420786ea8257 0x1e6c250867d10fe 0x10243ce87990266) (w 0x4ae04b812b06a7 0x14dc2ff831b15bd 0x155c28984df1736 0x15f433484370aaa))) (q (q (w 0xe1e0f2867b1162 0xae415e822504a5 0x25b433b88b905f2 0x11dc3cd81e5070e) (w 0x1e542cf88f50af6 0x4cc21b84fb0eb6 0x1e643b6828703ba 0x22e418d8a0084a7)) (q (w 0x2ae415182410342 0x1acc07482a703ca 0x11dc3cd89ad057e 0x10265ad876d11ea) (w 0x1e6c45c82f10dd5 0x2d6c3b688db0482 0x2ef438787950efa 0x1fe42bc8409088a))))))) (q (q (q (q (q (q (w 0x2d6c129875b0266 0x13404b812b0813 0x16c00483f6809b 0x1dd204bc25f0606) (w 0x11dc43f88b10226 0x1ddc47a867d0cf6 0x61c180412b8ee6 0x14de02d8302881f)) (q (w 0x11bc2388879081e 0x103e02688f508ee 0x128435d80e902f1 0x90443484af0a06) (w 0x10c418088bb1062 0x12da0bcc67d10fe 0x7c442182d10066 0x11dc3d58541178a))) (q (q (w 0xdc3e244af8912 0x249c25781790f46 0xf3420584770912 0x10c45ad847508e2) (w 0x25c1fc8537088a 0xde0268b5b081e 0x1ae435e81130d75 0x3140748918812f)) (q (w 0x44c36e8a308227 0x26b41e682bf012e 0x4ac47a847708de 0x21fc3fc8611009a) (w 0xdc33d88b10cfa 0x24043e2409796b6 0x10c44268a3101d2 0x2dfc2448bae8227)))) (q (q (q (w 0x10dc0ee844508de 0x111408981dc8257 0xdc5ad8097086e 0x105c14f4037809a) (w 0x3144d682a708de 0x1fe430881dd0842 0xf345ad88e707d6 0xa844d6409788de)) (q (w 0x25a089c183030e 0x11bc1f581dd086e 0x2d6c026803711ce 0x7741f5812a812f) (w 0x1fe447a8579086e 0xdc473809708ee 0xdea01bcb5b009a 0x77201ac4d1006a))) (q (q (w 0x10dc2228b7f177a 0x1b4c1a786c0809b 0x11f43e686d70d9a 0x11fc4be409788f2) (w 0x1b3c3c3891302d2 0x25c3be870f0dd6 0x21fc3fc86110af2 0x23d43f083950cfa)) (q (w 0x4ae547835c812f 0x26b415f80970832 0x23d433484771686 0xf409a82e90afa) (w 0x2e141a740978222 0x184430d887f08f2 0x23d41eb862516b2 0x18b440c87f90cfa))))) (q (q (q (q (w 0x64431885f10bb6 0x2d6c04b86670e22 0x26b204bc0370222 0x2a447a84770fd6) (w 0x25e01b8097015e 0x11920bcc1911031 0x11f4489861b013a 0x1b3437487f90b02)) (q (w 0x4ac0c1c7870ef6 0x2d6c1438179026a 0x111421b80370222 0xa7e04b8441087a) (w 0x2c4098842b0305 0x444143829f0152 0x111421b8431006e 0x25e04b8441087a))) (q (q (w 0x23d406284770225 0x18940bc84371226 0x2d6c04b813b027a 0x2e3a04bc0370222) (w 0x1bd2089c3d7156a 0x1f3408987b30fc6 0x4440ee812906ae 0x184401b8145007a)) (q (w 0x1f841ca87f90c36 0x15f43348b4311ea 0x512089c09716b6 0xd4c04b80370e56) (w 0x44409541138226 0x44c21b81dd088a 0x44e5ad8097006e 0x44a094c3fb0c5d)))) (q (q (q (w 0x27f2089c03711ba 0x1c1c31681e5070e 0x23ea095c6670e06 0x11dc4ca897f081a) (w 0x26b20c1c11311ea 0x3145478b23057e 0x1d545d48776853f 0x28c2150c7750ee6)) (q (w 0x10640888b5b053e 0xdc47a847711ba 0x28c20c1c183012e 0x11140ee884d151e) (w 0x2d6c0c18431086e 0x44c04b80370222 0x44e02b87f6812f 0x1c7405883f50322))) (q (q (w 0xdc5ad826111e2 0x2bb20c1c4a5012e 0x6e4526825908be 0x26b415381330546) (w 0x1441e780c51006 0x4ac580803d0096 0x18340888b59094a 0x22c42cf87f10b6a)) (q (w 0xefc2ad86010cf6 0x94c47a84770fc2 0x4cc33e87d31686 0x2e6a028c1dd086e) (w 0x2c428685130fd6 0x129402880af0152 0x25c01b8b5b03ba 0xa7c22e40518306)))))) (q (q (q (q (q (w 0x106408888f508ee 0x2a60288b5b006e 0x1340c8c41711b5 0x1fc45de898508ee) (w 0x44402884450b3e 0x60c5ad8409006e 0x25a2028c0a9012e 0x5e431280c5086e)) (q (w 0x23c409e81cd08d6 0x144252803716b6 0x3140c840a9812e 0x16423683cd0842) (w 0x23d430684770256 0x14421b81110cfa 0x4cc0ee8b5b006e 0x1442054cb5b0152))) (q (q (w 0x1ab2095c0af0162 0x11145da8a691542 0x13e4074822311ea 0x153c462836f1476) (w 0x11b423b84871086 0x21b40c38059026e 0xfac5148ac111e2 0x1440958b5b0152)) (q (w 0xde01b8097094a 0x2ada028c00904bd 0xf6c5be40598942 0xdfc219884a812f) (w 0x158c52a82f316de 0x1e4c52880d501b2 0xf43d687850e46 0x1ed43fc86030f76)))) (q (q (q (w 0xd740628adc8153 0x15e437b879f0152 0x2a601b86530ff2 0x1cf209bcb1b0ecd) (w 0x2952054c0370152 0x5e63c983f706fa 0x140c0c1c4a10f71 0x289446d83cd0482)) (q (w 0x194c0bc8add018a 0x1fe430185790f76 0x1ed439e867d10fe 0x91c1e8850082f3) (w 0xb041c785f304f2 0x29545928b6f12ba 0x1eb43c28723019e 0x20433e887f0c06))) (q (q (w 0x6463fc857915ba 0x2c1411082471465 0x16d43d68785112e 0x8943b3873d0b3e) (w 0xbc40b48677023e 0x15e40bc87670102 0x1eb43c287230ff2 0xf45ad87790dee)) (q (w 0x1eec3da873d0ca6 0x147201ec0a9006e 0x19dc0e18225112e 0x167c2bd82f115fe) (w 0x1cf43d687850e46 0xf4473876709f6 0x2d6c3bc86f7050e 0x146028803d806e))))) (q (q (w 0x1e7c3fc8579026e 0x2a601b873d0dee 0x8940c88a2703b9 0x19dc06281230386) (w 0xbc4528816915fe 0x15e402887670102 0x1e1439182870ff2 0x2d6c3bc86f70f5a)) (q (w 0x1eec3da873d007a 0x2882028c0a9006e 0x2f0439040eb81d6 0x204075879306a2) (w 0x1d9c237847506fa 0x14405488e707e2 0x1bdc3da87af0e7a 0x1ec03d006e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,981883686357368922),(7,106115154051119),(20,13356040359),(26,534854177714488233604045676689),(27,1116993321895460985),(30,1116993323237687424),(38,5801383230798068956166907185012825),(44,13355960682153648021546),(46,47193029763942231168648880212066566154),(51,8117342099539577962640),(54,1771099123350428139534),(75,19109680895795185690677187267669344262),(82,134700644655253),(90,16711516190),(91,119853948690462),(97,238054669541390),(104,83568722632727),(110,117660227911766),(112,824242854582894622),(137,1094477526070419595),(141,13651113095330943262770),(148,1589867983831310392),(149,133605830647955),(150,1338782645162543749576811622776838),(151,1825580289944514897476308764278790),(153,46),(159,981887535050621074),(160,119859250954395),(161,7822338331537795268742),(164,13651680549434284195870),(165,1558304301117038618),(166,1094477526137757831),(171,2040001),(193,1116958686003912803),(194,94018043199622),(195,98416089710726),(196,8120926288),(198,14905419600110310195234),(199,92918531571846),(207,108816532174561988472799270),(216,9003105606939157668054),(217,10847144907794660253702),(218,10847144912192706764806),(224,16711909557),(232,60453412252694212653424774),(238,117660630597718),(241,963870386016665623),(244,13355924648406880313355),(245,10994520702001000833034),(246,10994736874783114616842),(247,10994736881380184383498),(248,8412557571358463312011),(249,12483657899),(250,11544125578),(251,8120926233),(257,25942769225122153660684405521167855167062856146970),(278,11806492703664235683857),(279,247603725700719154157431570448),(281,869295894763405457),(287,75264192533143951865381008),(289,1292559484488859662),(296,11289668611578937106450),(298,282270278373146871828672757766),(307,837769598330101906),(308,1089971177462849682),(309,1089973376486105234),(315,1116992773347090489),(322,16241926317),(336,109416715764049006018691119),(341,125358554357905),(345,11437526291494759424041),(353,2434136759790973803798492227059736),(367,136904835539117),(387,12618090917005437370455),(394,13318999609771288756258),(395,247606446115881701997610811420),(398,11585037196439035723823),(408,106115221364881),(414,1116971880478531599),(428,869297543963713689),(430,8929206034601757261958),(439,1094502817254269129),(442,136903225057464),(452,12175328519691929477130),(460,963869288183242838),(461,1026940026280878283),(462,120410617782426),(463,14765629643),(475,67797402372312751034125638329052971018),(495,12470404365078758055954),(496,133605830877365),(497,12470512453668838203410),(500,9187573048775831871688),(507,599229175598864247485581377675),(513,931043344366741608341088698420),(514,12550594707),(525,4722780864068981317663),(552,1121521666105114777),(561,14027169822),(569,1089973926376145066),(576,15052993575241854238749),(586,193522167414857),(587,1292596872448065586),(593,136355885244595),(594,227),(597,4021732510230617849890),(600,16711983320),(601,837753101695549498),(612,1621353597059530792),(613,1621361843598065704),(617,9150648024434629542056),(624,120409074057373),(625,200118431744044),(633,981870484633411611),(634,12765561280206010277917),(653,963849490866233359),(654,52174511276858908223245567086349860904),(656,6174736449),(662,1117027414004367540),(664,576524531696156754),(672,1089954680828477532),(677,1121523865061097589),(680,123615100291544634567647238),(684,1117022464725639347),(685,3473536),(689,14351864145614343323654),(690,2973999),(691,14499438098204019736582),(692,14647012050793696149510),(693,14315123789751604543522),(694,2312442300355490579888528234397714),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,3481903),(700,3514655),(701,3547451),(702,3383424),(706,66524816007216),(707,3416349),(708,3514653),(709,3383583),(714,2351232),(715,14499591230488700059682),(716,14647165183078376472610),(717,14794739135668052885538),(718,14499591248083033849922),(719,3539072),(720,136905506881720),(723,3186987),(725,3383599),(728,576486593645559822),(730,3547439),(732,23623311433),(734,3186995),(736,11879669898),(738,3383607),(739,8120893520),(740,157788509274192),(742,1292563332980850710),(743,3547447),(744,11437823592292419944470),(745,1508763056686776390),(746,3416379),(747,13430860047556110811178),(748,247606446115877198397983440924),(751,73148055839996933675049160),(754,3547457),(755,118761685926023),(756,2028448957264014187361744988487686),(757,6288294709540321106910483858055195),(758,14647165200672710262850),(759,14942313105852063088706),(761,15052993570294320398402),(762,14832697501),(764,123323642009937538569273382),(765,3383631),(766,576519582283071502),(767,13355929156955920621615),(768,3481935),(769,3514703),(771,282280555275775397087943393298),(773,12507189738243388162054),(774,3449175),(775,34760602292582301121052759),(776,3514711),(778,3383643),(779,2842911),(780,7342218522535402225678),(781,3514715),(784,247616118703174372530829410332),(789,3514721),(792,1089951383434608754),(793,8043618171433854951451),(794,3481959),(798,19940752678828459972228400124432670767),(800,11437958663447668777010),(802,264948790484262715057731133471),(803,2974031),(810,134702725243050),(811,287236849347309189185243791398),(812,35063092006408789468790858),(814,35063091961364546388115530),(819,80273610948714),(821,15532735037343984713784),(822,3449191),(824,837771247530205330),(825,1026919683100868776),(826,11806492703664504242205),(827,70373106745392),(828,4722780858020794720273),(829,3408000),(830,3440768),(831,2454431560583041301546289728946210),(832,576524531696025650),(833,117269494144196338226946082),(834,11806461178466844139537),(836,12550815916),(837,1121523865061089449),(850,120410617389210),(851,601707171482019217629267410998),(856,963870386016215063),(859,810742502202212376),(866,4722780858017908998166),(879,31133049948863736691679246),(887,123314123368391716492607554),(892,1062977069368320145),(893,1396214294534086678),(895,819735405792378934),(900,981878737481195666),(902,963869287847886934),(904,981864992377716826),(905,116011027546259),(906,1445686270402904086),(908,576496490189807633),(910,133605831123122),(912,333304857412976654),(914,133605830910133),(915,1540287703315832914),(916,4722762843619399516182),(921,129757674610888),(922,200118431785004),(923,2066283061724846432270),(924,16309256373),(940,963872582959571002),(990,1094495120471548102),(991,1026940026280878284),(992,183623408033806),(993,176473696845846),(995,38688024556625685324677134),(996,1288079525166702614),(997,10552654622728702066710),(999,1950129011758137392),(1000,12766128789284396204058),(1001,3449209),(1002,1117012018828288152),(1003,1026940026482163865),(1004,4722911482202406191160),(1005,3247018808625449877526),(1006,576527280542253112),(1007,2891904),(1008,8590655568),(1010,35737819283481),(1011,4722884455657577693222),(1012,576527279736946744),(1014,1094495670428688586),(1015,106115154485408),(1016,3547423),(1017,576510784042164238),(1018,11142297321521979711530),(1019,133603213631658),(1020,3506304),(1021,2547840),(1022,1734183115005848895502),(1023,108205613165563492789141574),(1024,8412683683694915035271),(1026,11142315338119512449038),(1027,1094477525801844870),(1028,11437526296992653131814),(1029,118211527385238),(1030,129756332163177),(1031,837771247731761298),(1032,16375963786),(1033,1121514517064655001),(1034,869297544836251801),(1035,136905573990601),(1036,963850593868234838),(1037,55314591967526261657600136),(1038,2744448),(1039,106115221495968),(1040,12885958686),(1041,105563317870616),(1042,136353804386393),(1043,950361788171845811),(1044,105565599572026),(1045,119859653386330),(1046,120959232483488),(1047,85768014356507),(1048,229),(1049,1292563883072208918),(1050,1876188),(1051,2810143),(1052,5839052830),(1053,2547999),(1054,4722830383871055749134),(1055,2810191),(1056,9150548936445525671993),(1057,125359158419656),(1058,1117010367546597430),(1059,1121530462063755417),(1060,1121496924475826199),(1061,14315123807345938333762),(1063,63228831621150),(1064,136905506963634),(1065,3416411),(1066,136905507012824),(1067,2744607),(1068,157785287868430),(1069,16644055070),(1070,16644571265),(1071,136351656714294),(1072,12953428128),(1073,3247018808625449869326),(1074,1089990963436904531),(1075,133047819984926),(1077,16644055142),(1079,31131869213123432016953358),(1080,102265051201563),(1081,70370824732686),(1082,12550856885),(1083,16711983288),(1085,1116994424628682904),(1086,11806492703664302841873),(1087,3449203),(1088,120410617364618),(1089,981884780365078567),(1090,963872585039691799),(1091,102816753819802),(1092,102815746990214),(1093,29922832695026112912244742),(1094,2170465435547780508135207559380998),(1095,13208332681418425950255),(1096,3416435),(1097,11142315338119445266446),(1098,1116976274834137143),(1099,136351925076011),(1100,183624683593798),(1101,824194469158314015),(1102,86447125308448151752818735),(1103,1666452816124330034),(1104,864757652734271518),(1105,1026941125658230984),(1106,14765433011),(1107,8590893144),(1108,990912328639144083),(1109,3481963),(1110,11585073225236054728730),(1111,13355929156955450859567),(1112,3416427),(1113,5608057922228349820951),(1114,12953510057),(1116,4722848401019082522671),(1117,16644980909),(1118,16711909589),(1119,1116998270905163831),(1120,1094495120404332698),(1121,118211594215559),(1122,8412710711340798935190),(1123,972895731106144403),(1124,134704738697353),(1125,7505377983709173572520184189345890),(1126,1116998273120706712),(1127,105560834596928),(1128,136904768413877),(1129,136903694680169),(1130,1914089222441615402),(1131,1914056233065988110),(1132,968376736503980166),(1135,9150454355355659141272),(1136,69955552220664109067963232467118645286),(1138,15839469781),(1139,133603213631642),(1140,1094498968963555482),(1141,136905573990569),(1142,118211594494102),(1143,819738705199775883),(1144,1094498968359362743),(1145,15385066493217536729117),(1146,8590688344),(1147,576511335945879578),(1148,576519582350270546),(1149,120960977617100),(1150,2066283061724846407694),(1151,8965986917367544086688),(1153,106115221397657),(1154,12765628834750780399645),(1155,1288061931101593622),(1156,70371898548250),(1157,1099011914909311159),(1158,576491542320398358),(1159,194069171617862),(1160,576509136184361030),(1161,70370824765462),(1162,3209985700644520189978),(1163,27505239328232134907518990),(1165,576509136654090262),(1166,576517383058546710),(1167,576510784042164246),(1168,16376340693),(1169,100616656593031),(1170,1998941),(1171,8590688336),(1172,53199119357155448965939336),(1173,576493741612089370),(1174,576493191252230170),(1175,12953518249),(1176,118761685926088),(1177,118211594485849),(1178,101167352135848),(1179,576511335945879582),(1180,1999021),(1181,1288077325875011610),(1182,136905506963666),(1183,136905507045596),(1185,14563672156),(1186,14832836736),(1187,12765561280205473407007),(1188,16712098028),(1189,891425031574011810672575840326),(1190,1089988771796639931),(1192,11437373169657520209951),(1193,14832107600),(1194,128106058088617),(1195,157232243359761),(1196,1121530462130938039),(1197,193519952724033),(1198,1012721393541574235948121702410),(1199,1121526614645743769),(1200,70373106712624),(1201,98967590600806),(1202,12953452601),(1203,101167352135857),(1205,11806492703664504217625),(1206,70373106745400),(1207,1089970077414260850),(1208,1089990971021205705),(1209,118761684787223),(1210,13318846477486608433158),(1211,1878064824006230098),(1212,259998239548003133278107533346),(1213,120960977158219),(1215,8929215044004330766540),(1216,9187541523578440220872),(1217,120960976576587),(1219,12549775387),(1220,106115154288793),(1221,118211594018951),(1222,1933405),(1223,16376553682),(1224,110025605509579661912916011),(1225,15906463915),(1226,1802445),(1227,16309256405),(1228,1103483076057931942),(1229,1558304301117038674),(1230,125359158403281),(1231,12618090908207934595091),(1232,125359158263965),(1233,8117382631936224346265),(1234,8929206035155875692742),(1235,123615100178952993743429642),(1236,12953297041),(1237,133605831139541),(1238,990862294886580280),(1239,981870487519322139),(1240,14942313105852398665794),(1241,8154424767462272884882),(1242,9003105553055637799003),(1243,972895730502123655),(1244,8929061901822569136274),(1246,1121521666105204940),(1247,1121523865061171353),(1248,3209985700644520189966),(1249,9187573048775898988744),(1250,1121521666306441416),(1251,1121526614914212056),(1252,102814673199251),(1253,995415378108162204),(1254,13208413748962376736809),(1255,157240564899854),(1256,1288077325875011598),(1257,492746647754446132791208009302057658155042),(1258,16616688715106468934918845048620662790),(1259,1117020815256895700),(1260,1562766114872803342),(1261,842273747645841542),(1262,1089990971155439762),(1264,1067478470241165512),(1265,1666452822567051362),(1266,16712098012),(1268,12618090910408166268998),(1269,1094477524124123270),(1270,83571004612638),(1271,136903694680245),(1272,128107601912018),(1273,990912329109119180),(1274,576524531696156722),(1275,16712040629),(1276,1630433370859986986),(1277,16309387445),(1278,576493741612023834),(1279,122105197422654854925770786),(1280,576487143736950822),(1281,100065222467638),(1282,120409073991837),(1283,133605831155925),(1284,106115020095641),(1285,106114483224721),(1286,133603213394067),(1287,55616823422429918951276689),(1288,12550750355),(1289,1288079523287638030),(1290,1026941125658214554),(1291,13208337187767973240879),(1293,1103514961828012178),(1294,14765662413),(1295,13208332681419566800943),(1296,8966144560948835467414),(1297,8966135548799832473746),(1298,118211594076294),(1300,1094498968963571890),(1301,1094498968963571893),(1302,16616688737389691836617105506075492358),(1303,73450582456316567458594962),(1305,2089335797133173826439968242941962),(1306,134155050057884),(1307,13651113095330943262802),(1308,1116992771199459367),(1309,1094495120404390089),(1310,1504242962169978911),(1311,11437499272096421175334),(1312,15839174835),(1313,12953518253),(1314,128107534688406),(1315,8929061901821495361679),(1316,981847947598389338),(1317,1121529913046163639),(1318,9664061455),(1319,1504258906229702670),(1320,70371898548246),(1321,105557411618831),(1322,12322888959833321889823),(1323,837768498281513018),(1324,98967590600734),(1325,133055739748507),(1326,136355684122804),(1327,864790096045736000),(1328,134156727574675),(1329,995415378779332754),(1330,14295589002),(1331,102816753819818),(1333,1117012564556595289),(1334,73450656225266368957972630),(1335,194068768497678),(1336,1504261105521393734),(1337,1504261105521393678),(1338,102815948292235),(1339,1999025),(1340,102814673133707),(1341,819718361281486902),(1342,102816216883354),(1343,995413179554291858),(1344,7969961829223346929810),(1345,11437373169657520111647),(1346,4362534960),(1347,98967925956638),(1348,65289410570967669760229521),(1349,1089954680358510679),(1350,8929061902373466046630),(1352,106114953125918),(1353,102816485163155),(1354,14765727957),(1355,65288783476248604570755208),(1357,75263159357832243644145800),(1358,106115020071065),(1359,175926223011896),(1360,35738087718941),(1361,1504258906229432337),(1362,120406858768467),(1363,13208386729564038815782),(1364,1612345848116207654),(1365,869296445190406190),(1366,8929061902373466046641),(1367,136905506619561),(1368,8120885328),(1369,1116991675178483832),(1371,1630361895557619754),(1372,968375087236792473),(1373,1417333),(1374,1802413),(1375,13651113095330339184727),(1376,1099011914909573335),(1377,1094495120471548039),(1378,123615100178952994481725446),(1379,1012654900665982928595003260938),(1380,990912328102273181),(1381,1932092074401251350),(1382,1878064824006230066),(1383,968367938397724810),(1384,70373710807054),(1385,1094495120404078731),(1386,98967590600810),(1387,1026919682631098536),(1388,134703060787329),(1389,10552519480646496935950),(1390,157233317142550),(1392,122406174417886809864421391),(1393,1612345298024849446),(1394,11584825526706189361181),(1395,1099011913835569335),(1396,972895731106341011),(1397,1288055334031802385),(1398,10552519497144876220463),(1399,576519582752784426),(1401,7896048723000072126550),(1402,282280555275775397087943393307),(1403,6490985156112635803111942389243952),(1404,1914089222441812010),(1405,117570471193471488694116358),(1406,64684172933940255078326358),(1407,4362567736),(1409,117570471175457090184601610),(1411,38687876996188294187540502),(1412,4362567728),(1413,112443752355270242096021554),(1414,117660630130774),(1415,4722884429816101527578),(1416,70374851739677),(1417,1288059732078215175),(1418,16616688732437931716369072554770653190),(1419,564566249851307184059699069068),(1420,59485386955573298366970991795922845730),(1422,9150404801458388541468),(1424,1825580289944514910987658006249487),(1425,105561706725398),(1427,995398333932773533),(1428,9187577548526832779416),(1429,8412670170694258139277),(1430,100059182391311),(1431,1288077325338140697),(1432,136903694655641),(1433,16617053857906804222867422093791944710),(1434,125358554284189),(1435,1026919683100909713),(1436,15839486109),(1438,792356585258722914493996171311),(1439,9150404786065225777182),(1440,70376865071160),(1441,1693423836756484184),(1442,10552654568846256463919),(1443,864770297587687439),(1444,10552519480646496935958),(1445,119855358115907),(1446,1012665177679282903948303024157),(1447,4722848401019082498074),(1448,6491118844266153752437046743785486),(1449,91276150149420264703877134),(1451,8043744286519219970071),(1452,70374851715098),(1453,12953510016),(1456,9187307307807158878344),(1457,1026941673333424296),(1458,6863008500583537827867),(1459,16376242333),(1460,55617266144289887205113992),(1461,8412616105508497211540),(1462,1794253),(1464,136903627448473),(1465,118477903405421912725274630),(1466,1094492919233421465),(1467,65288783476248604570755222),(1468,9003105606937009922230),(1469,71635238106271946609098888),(1472,105563250753600),(1473,1558304301049438237),(1474,12765628834200420605963),(1475,1026919682966642856),(1476,12765984654305714978847),(1477,1558296054712221722),(1478,108203104088588605979025455),(1481,1288061931101593614),(1482,12952993898),(1483,133053859954802),(1484,869297544232272025),(1486,94907281256061970101428255),(1487,1117010367815032890),(1488,9150454354255946252408),(1489,532378296750379157181982376025),(1490,102258474082319),(1491,12953264273),(1493,12953395353),(1494,1417309),(1496,1026923531458674856),(1497,106114483200145),(1499,12987624804171660656732),(1500,136903694672053),(1501,106115154387104),(1503,1117014218320576540),(1505,1117012018358452376),(1506,133050571571281),(1507,8929174500610688868502),(1509,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568226,get4 s2568226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14613183ef0a21 0x2a6004813d07ed 0x78a075c3ed1151 0x8d456b40d181a2) (w 0x5e645f8740826f 0x294c3b9886f0e81 0x24dc37541918dca 0x73609384648373)) (q (w 0x245a0f1c7c90c2e 0x2a4456a800d03ca 0x126a129c2390446 0x9661e2807314de) (w 0x16c212fc6170295 0x17244ab42638356 0x7941314279878a 0x1a2a14fc7470102))) (q (q (w 0x7340dc42c1899e 0xbc61f7826685d3 0x127c2bd8b9d0a11 0xe0c0a586450c3a) (w 0xb6417842f3824e 0x25642a485070a12 0xbc64cd86f285b3 0x214c47c84f50da9)) (q (w 0x3145a4434f8cf6 0x52c1e686f30856 0x19ec429882f069e 0x20021a7c7f90af2) (w 0x21741a7435386b6 0x1e6c1868b4e869f 0x13cc1a7876d0d9e 0x24c41e681b90266)))) (q (q (q (w 0x12944d5848f067e 0x14421a7c85d08ee 0xd5e2158a230156 0xd5c062804d0f95) (w 0x129417483cd0856 0x1fe4429857911ea 0x217417584770cf6 0xc2433f8402809b)) (q (w 0x1d1a1bfc31f0616 0xa9c158810d01d2 0x1e640b7803306fe 0xf142f786950cc6) (w 0x19a4535843d0782 0x15f447a89270bca 0x1df427d84770b3e 0xd7c3cf870f0f2a))) (q (q (w 0x1343b687971342 0xbc2026c34f10ba 0x17c38840e9839a 0xd3e19f89ca85e3) (w 0x28d21bfc0ed136d 0x13428f84a51356 0x14241f78670870f 0x268452284a513e2)) (q (w 0x12c42d082eb070e 0x136026851f0a8a 0x157442d82f31729 0x1e62179c55d0f3e) (w 0x186c174879b053e 0x3c14fc1b90ff2 0xf3423b813305e6 0x13e2174c04d131e))))) (q (q (q (q (w 0x2aca1c3c4d312aa 0x8d412943cf8aba 0xa7c42d83870102 0x11dc3998931079a) (w 0xba4292854f096a 0xf461a7804d0266 0x8d41e681e30019 0x1ccc1c3893110b6)) (q (w 0x2d6c292854f08ee 0x12d445a8a6d018a 0xd3c1e8804d05d2 0x78e2528356801b) (w 0xbac1e8c55d112d 0xfd62ae879e87db 0x8842d68853039a 0x217c04081ab07da))) (q (q (w 0x4cc14f885b10d6 0xbac23b81e3079a 0xa7e11a84f883c7 0x14444f8836b0ce6) (w 0x49c4ec43f78852 0xfdc1e683f501d2 0x29b4062885b0102 0x2d6c25288b50266)) (q (w 0x149400689a103c6 0x11dc17484b50a9e 0x1574007400d809a 0x147c25282d8801f) (w 0x36175804d001a 0x11dc006885d1285 0x3a613b8322809b 0x320f1c4e7053d)))) (q (q (q (w 0x8e45d0429f928a 0x157451a83870a4a 0xe8c1a7804d053e 0x34208848f074e) (w 0x149412984f8853f 0x216c17980810a9e 0x1f541bb81e3128a 0x34208847708b2)) (q (w 0x12343eb804d0266 0x136006829f1062 0x13428f84111469 0x13422585f5001a) (w 0x23cc33d400d801a 0x1dd436586e5009b 0x1a5c0d5868c84a7 0xb661e28678853f))) (q (q (w 0x5a2174cae91501 0x10f4303425f84be 0x17c03081f485e7 0x10b41e6861887ef) (w 0x4c40c243f98856 0xfee3fb88e700ae 0x201c098818505fd 0x2b72098c9eb026a)) (q (w 0x5c41734135819a 0x102615888e0830b 0x103620584111261 0x103e0d588b30de1) (w 0x105e205841515cd 0x1b8a22cc7370d65 0x11763fc861b120a 0x126c24c83c105e5)))))) (q (q (q (q (q (w 0x186c24a814b0142 0x23e42be87f90c4e 0x1d7423b84190ece 0x1d8a179c8290ec6) (w 0x20a4179851f136a 0x343ad84fb08ee 0x1fe430d8b8285e7 0x1d8c3ad86c90dc6)) (q (w 0x117e00687670aba 0x1b8c16c89a90d1d 0x11dc3b3855d08be 0x343ad87630706) (w 0xbcc0ab82d985e6 0x26844de881688bf 0x12564198adc88cb 0x1bea129c2530ed9))) (q (q (w 0x231428885cf018a 0x11dc47c83cd0b3e 0x1ee402686f6893f 0xba4288404d8db2) (w 0x12c64068408895f 0x23e447a83cd1265 0x26c21e85e8896b 0x131424c807f00f2)) (q (w 0x18ac10f88090526 0x178c2d585c50812 0x6ac19185dd0bc2 0x12d43a744b78562) (w 0x12c42c744c58e8e 0x6ac25b8a130446 0x1b5437987b10102 0x13425a871b0f4a)))) (q (q (q (w 0xc4c446404d9696 0x17842d7831f0442 0x34c27c84c30812 0x1254111822901ae) (w 0xac404081ab096e 0x1e6c3cf86eb0f32 0x1343ca870f0d9e 0x4cc5a584c504a6)) (q (w 0xe3423b834f10ba 0x26ac24783a70746 0x33424a404d894a 0x1bac0968b8a84a7) (w 0x104040807f0136 0x87c404829302fa 0x16ac2e286150436 0x2d2c15883230bba))) (q (q (w 0x25402f8130825b 0x1aec0b7803306a6 0x31406686991016 0x4b424a82230456) (w 0x51c37987b10356 0x252098c2b10266 0xcc1f7835305e2 0x202c46286b302de)) (q (w 0x8ac06280cd0d2a 0x6ac09684950446 0x4c424f87990dd6 0x51c00684770562) (w 0x20c44d0885d091a 0x13e2096c133094a 0x14444f8854f166e 0xefc218869d0a0e))))) (q (q (q (q (w 0x249c47a8259079a 0x1e7c3dc838311f2 0x217423b8133025a 0x1294392804d1062) (w 0x484370412d88be 0xf0421e814b0c0e 0x19ec0c488f510a6 0x1d4c3a4874f11f2)) (q (w 0x11dc20c812d0e8e 0x26841af885d09f6 0x2312096c04d1062 0x1dd447c83cd1702) (w 0x2174246877108ee 0x136026812d0eda 0x1ec435d81ab04a5 0x8d45d8412d8de6))) (q (q (w 0xe8c1d383870472 0x12942068725091e 0x4c622f804d1062 0x4b4213838307f1) (w 0xca40ea82a706f6 0x142427684f10ce6 0x1c9441885531272 0xd3c098412d894a)) (q (w 0x23f4459828e8263 0x75450183ba83ab 0x18bc31385cf0bf6 0x6e652681b9176e) (w 0x216c42f812d08b1 0xa9c216834b0372 0x13c4001832901de 0x14142a9881109de)))) (q (q (q (w 0x90425284af079a 0x1afa096c133149a 0x216c42f87370aba 0x8e419482a711ea) (w 0x26741bb81e30ce6 0x4cc526812d0862 0x28340b988311342 0x53c18082410606)) (q (w 0x4c4252872511be 0x4b623b804d08be 0xcb440a82091111 0x4b40b8890306a6) (w 0x20c4098848d1342 0x1bca026c45f009a 0x8e409b40b7816e 0x147c2068a34825b))) (q (q (w 0x1192098c34f009a 0x147c098848d1062 0x157c22e404d809a 0x1d5436487630ece) (w 0x4c6006875b08ee 0x12ca09bc37f006d 0x1d542af8137089a 0x1d7c09889a10ece)) (q (w 0x4c6026800d08ee 0x14447387090fed 0x44c4734051894a 0x13402881308227) (w 0x7d41a988cc826f 0x20c4089814d0692 0x4dc24683fb0fee 0x44e0268131082e))))))) (q (q (q (q (q (q (w 0x23fa098c55d16b5 0x44c0288b271776 0x14602682d904c2 0x2522089c4a51495) (w 0xbcc4ac89bd074e 0x14428f81130ebe 0x1dda006c00d009a 0x20d44e1404d8ac2)) (q (w 0x1ac406886e080a3 0x147c40b805081a3 0xd442e983bc80a3 0x4de41b84248227) (w 0x1e3437889c10e99 0x6e6038816a829f 0xeea0eac9770b19 0x110c2f942d992e6))) (q (q (w 0x26642a442f1887e 0x25ba179ca8d0592 0x11ec24d437f83f2 0x31c2b843878782) (w 0x1bc121816a87f7 0xeac1d381628487 0x3ee22b834901f6 0xeae1ff80a10bd1)) (q (w 0x11400c81bf1459 0x5a410f821d0132 0x9d43f885b502d6 0x64022857084eb) (w 0x5a410f821d0132 0x2042c585ab15ba 0xc8c13a83208033 0x16d45a842758bca)))) (q (q (q (w 0xaac04644178bca 0x3d607a80bf084f 0x113616e82d712dd 0x25222bca0f12dd) (w 0x18c0adc15b0202 0x11760f2892c88b3 0x126222fc4131241 0x15745cb4465888a)) (q (w 0x12be06287da893f 0x2b609d80ad1101 0xc1a258c0370ef1 0x23da183ca4f107e) (w 0xf1c4c044b387ae 0x45c48a44b58792 0x2d437b44b7849a 0x1c442c81b8898b))) (q (q (w 0x14262b08a5e89db 0x1d02286c54515b2 0x1dcc3ba87770c7a 0x14de2b0876f0ed2) (w 0x6740cb819b0a11 0x6762b08772832f 0xa822c0c5610ee9 0x15843a042a18ac2)) (q (w 0xb4c16485088b27 0x192c27145ab8a6e 0x170e2b0876e8b63 0x25d22e4c5610d95) (w 0x540bd833707b6 0x86c20f894b00f2 0x16d4306866d100a 0x79415086490c86))))) (q (q (q (q (w 0xbac2e1885d0a5e 0xd442c0804d0942 0x147c0d84079833a 0x10c4415860f009a) (w 0x2a20d8cb0d10ba 0xa860fa80a980b6 0xf6e28f854f12fd 0x2cc28482d3101d)) (q (w 0x2174428850704fa 0x153e16985088167 0x151c15380b30b55 0x4cc252885d0a5e) (w 0x2a440840b39052 0x299c2a784728153 0x21741ed84e70152 0x173c32085928153))) (q (q (w 0x9041e6841f0c26 0x2a442885071216 0xf6c2a380b3054e 0x129442e843109ce) (w 0x2a60ce8b0d06a2 0x208408884af0545 0x724150830308e6 0x67458683510326)) (q (w 0x44424b81688167 0x208452681c98482 0x8dc10482ff0606 0x13425080b30a12) (w 0x154c289851f0a86 0x67442e843113ee 0x2ce05481330b02 0x2cc414894900f1)))) (q (q (q (w 0x6c405484f90446 0xd7c1bb844b161a 0x2174218833f0682 0x4cc2c0819d094a) (w 0x1fc1a685e880f3 0x86c10f84c103ce 0x190c1e985b50cda 0xe0c26b86590c92)) (q (w 0x210c2ab407f8942 0x1da403f876d0153 0x16040ce85c3032e 0x88c272838d0266) (w 0x2a6054882a80ff 0x5fc127856100fd 0x1fe099819d0356 0x87c26083b509ad))) (q (q (w 0x196c2da86351156 0x6ac03f84ff0cbe 0x128409989670b26 0x1fe1118581033a) (w 0x22ac26b83830151 0x1fc12084ff0cb6 0x13427284a109f2 0x147c29f85430692)) (q (w 0x65c42e85130a4e 0x1fe03c8581033a 0xd240d8841113e5 0x1fc2a984e5137a) (w 0x12940cb885d00f2 0x154a03cc581033a 0x137c42e84f90a7e 0x93432b407f80f2)))))) (q (q (q (q (q (w 0x2ab42c940a98356 0x4cc41481e50152 0x67402684a10446 0x6c62b08b468167) (w 0x13fc32f85b5043a 0x88c0cb8241166e 0x2c3422588a2869b 0x287c1be882b079a)) (q (w 0x19b426e8ab709fa 0x16b42d788b11122 0x259c2c981ab0436 0x88c0998197069a) (w 0x12842a185290a26 0x1fc2a9851f009a 0x67442e807909be 0x76c239434d8b02))) (q (q (w 0x147c2a180b3069a 0x154c29485810a26 0x217403c84df00fe 0x31456e88208167) (w 0x6c410f81a10546 0x13fc32f85b50fe2 0x2cc4b38241166e 0x147c2a1804d0942)) (q (w 0x88c2a985130a52 0x4cc03c84df00fe 0x65c42e819d0b02 0x134183882a80f3) (w 0x217449f84b5033a 0x2c3427783bf032e 0x267442e82ab088e 0x1fe03c8431032e)))) (q (q (q (w 0x267403f8a1d0795 0x1fe03c8373032e 0xaac47284ef00f1 0x1fc0d8819700f2) (w 0x7fc17c40798266 0x9dc0bc407f840e 0x5e612682948167 0x23ea0d8c0cf09d9)) (q (w 0x1e42a2420789ca 0x121c2ab427790ba 0x149c2ef83f2860f 0xd7e2b08690869b) (w 0xf2e41080810265 0x7ca1edc9c709f1 0x8ec28641f38542 0xd2426683db046e))) (q (q (w 0x21740cb8487090a 0x8fc1ed42a180f2 0x121c2428349099a 0xa8403c885d032e) (w 0x11cc29b8828847f 0x1a7a1f9c85d0a5e 0x15e446586cd165e 0x31408b88910cda)) (q (w 0x1b42d685af0b66 0x1e40f288050486 0xc0a121c4a10796 0x90c41482ff0392) (w 0x153415383f305aa 0x66410489390a26 0x4cc0ce84a1047e 0x13424488210796))))) (q (q (q (q (w 0xf6c11188550b02 0x121c2428349099a 0xd7c03c885d032e 0x202c58641c98542) (w 0x6ac24a80c501b6 0x21741ba82a71042 0x6c61a881b08413 0x3141e681d50371)) (q (w 0x6c4586842d0852 0x8242c982d51046 0x16040ce81330942 0xdac42a804d1042) (w 0xd7c2a2851306ea 0x217426683bf0792 0x65c1a481c900f2 0x25fa0d8c487090a))) (q (q (w 0x6c419f834100a2 0xd22028c07910ba 0x142429384e7060e 0x6c441a88d10a8a) (w 0x72603c885d0582 0x180421289830779 0x36c2c785910c1a 0x44439041d593a2)) (q (w 0x8262368a1506fa 0xdf431b80c308e1 0x160425081130976 0x130c10483e9009a) (w 0x7542c980510392 0x217420c819d06a2 0x20840d888350796 0xd2c1be83bc80a3)))) (q (q (q (w 0x314088842d08e2 0x1fc4300816b02d2 0x1602061c65f0cb6 0x81c0ce83cd146e) (w 0x144c28f804d0aae 0x14458680c30aaa 0x6c41e5885d00f2 0x2b642aa40519042)) (q (w 0x27442c940c38a12 0x2d403c82c10796 0x1602089c85d0326 0x18041de882b0706) (w 0xf2c1a881130b22 0x44e586819d00a2 0xe0c0b588570779 0x20ac2c98581019a))) (q (q (w 0xb8c4d288230696 0x44c475854d0a4e 0x2d416080510796 0x1e426788550326) (w 0x2af4061411390ba 0x4642e440c38226 0x97c2c041b19056 0x13340d8c9a10362)) (q (w 0x65c1e5885d04ee 0x11dc028882b1042 0xf2c0d841c98186 0x1444158821032e) (w 0xf6a0cbc0c308ee 0xf5c586897114fa 0x1e40ce84a10cba 0x44c29485090a26)))))))) (q (q (q (q (q (q (q (w 0x147c0cb84cd009a 0x4441c1885d0392 0x160412f81271052 0x20841e580c308ee) (w 0x21cc026c0511056 0x1e61eb842480a3 0x11a40b683b50849 0x1ba428d81688187)) (q (w 0x20645798a928227 0x65e46a855a82db 0x6760ee898901b9 0x6c601780e51035) (w 0x18c111845115ed 0x11dc0b180670126 0x10c43948499077e 0xbc0c9878b021e))) (q (q (w 0x189c2ee8af3003e 0x1ba406281670b16 0x240c3b5804d0222 0x13dc1bd4067833a) (w 0x2bcc01784d103b2 0x2bcc01380250aae 0x1f02012c0f902a6 0x1a4c038878f0706)) (q (w 0xd242ab83a5011a 0x2fc0a88153004a 0x4e43c3878b00ce 0x1804579801f005e) (w 0x67406281670b22 0x1762012c1110dd2 0xc8c14880678402 0xb74026876b063e)))) (q (q (q (w 0x15d42ee8025054e 0x3140b3858f0b16 0x1ba40a3870b0f12 0x6743a2811105d6) (w 0x1343fc40258376 0x240a0e4c57901f3 0x2a5422a41d585ba 0x1a4a104c36d1342)) (q (w 0x41a11fc6e912ae 0x8fc045820902a2 0x1e2c0b4806b0056 0x2bcc01781110dd2) (w 0xb8c0e581cf033a 0xae0ea80250392 0x72e1df83990129 0x14ea104c78b12bd))) (q (q (w 0x82610487931082 0x1ac0b4858f0fa6 0x10c402681110dd2 0x155c2aa8513021a) (w 0x94015810502a6 0x6740ea8af3005e 0x1343348208847f 0x162c4ab42098862)) (q (w 0x44437486930412 0x15542898557021a 0x94015810502a6 0x6740ea8af3005e) (w 0x2341b989e08413 0x54c2ab823f0412 0x41408680bf02a2 0x1e2c01780250056))))) (q (q (q (q (w 0x1c32012c19d15e6 0xae05e815116f6 0xbe2a1828305c9 0x83c27587bf0129) (w 0x1e2c05e81510e1a 0x1e4c420866a8413 0x3ec0b384530b1e 0xbc1048105018a)) (q (w 0x4443c585130826 0x1f3a07dc431009a 0x114431782231082 0x5542468499012a) (w 0x3ec2aa8477133a 0x134579802d0f16 0x9437484310ed6 0xac08340fb833a))) (q (q (w 0x5a40b3806b018a 0x7c08342098222 0xb404a809302a2 0x90e05f82aa847f) (w 0xa0c57e42778f16 0x155413b810f02c6 0x8fc1df849b08ee 0x8fe026802d0446)) (q (w 0x434087801f0055 0x189c11f8323054e 0x3ec104858b0bba 0x2bcc01680250dd2) (w 0xae3b5804d033a 0xc8a07dc1530aad 0x41c15380c50f86 0xb408880fb021e)))) (q (q (q (w 0xbc2a9415395e6 0x5560aa8556805f 0x7c39483bf011a 0xb408886e9018a) (w 0xac026819d15e6 0x3ec08242098862 0x1ba40a9802f0412 0x674579802d004a)) (q (w 0x3ee015876b009a 0x5440a9c2ab0129 0x2bcc016878b017e 0xbc08241518446) (w 0x544579802d0412 0x674012802b01f6 0x7c0aa808a805f 0x88c0a8802f020e))) (q (q (w 0x2bcc016802b01f6 0x2a74386402b833a 0x96012802b1766 0x22458b402b82de) (w 0x1774033831e805f 0x5ac47e87c70b16 0x43c08382a7018a 0xbac3a2870b0f12)) (q (w 0x1dac02681bb028e 0x1ac37480dd03aa 0x17c0e7815280cf 0x1e2c078818f021a) (w 0xc403380bb017e 0xdec595408982de 0x73c0eb82ab012a 0x22400f8023021a)))))) (q (q (q (q (q (w 0x5bc3c58067017e 0x642f940678062 0xc8c29d85dd080e 0x116422887931082) (w 0xf0c1e084770732 0x19bc24e8499077e 0x1c2c3c482750c5e 0x6540b7878b0ef6)) (q (w 0xac0ea876b009a 0x2fc22a40198862 0x2260eb8377020a 0xbc04a83f70605) (w 0x5bc04481d90206 0xb8c5b040898062 0x1cbc00c82230112 0xc43c5801f0042))) (q (q (w 0x226035802b01ba 0x3ee03183c70129 0x12604a80490105 0x1240b78243005d) (w 0xac018816f0f16 0xbe37480670112 0xbc11180190e5d 0x66374806b00ce)) (q (w 0xbe3c5899d02b9 0x314024cadd0265 0x18bc3f8802f020e 0xefc155895b017e) (w 0x5bc3c583990126 0x7543b58031032a 0xbe00c86e90056 0x5401f827113a9)))) (q (q (q (w 0x173c0b582910526 0x126c362862f0fe2 0xc7c100815d08ee 0x15c437740678646) (w 0x5401f809f025e 0x59c14882930936 0x162c2e2862b02d6 0xefc03385dd0bc6)) (q (w 0x1e4c0498441087a 0xa9c17181cf018a 0x1c2c3c4810f020e 0x51c17587450ef6) (w 0x13401881bb02de 0xac06e81d50ed6 0xbc21880190dd2 0xdea041c27700cf))) (q (q (w 0x4340c78349004e 0x73c0e9805f00c6 0x2ec0418093011a 0xbc2188067017e) (w 0xc40b7878b0032 0x2ec53a88188033 0x9406e806102b2 0x4a4049402782de)) (q (w 0x11dc218899d0932 0x56402f816c805f 0x5bc012870d017a 0x9e01380dd0032) (w 0x56403088870e19 0x37400c816f004a 0x1dac420802e80cf 0x15740338a971206))))) (q (q (q (q (w 0x1843868a9b0f26 0x1e2c0ae81590752 0xb40b780250032 0x18407a4067804e) (w 0x1e2c03380bd0e1a 0x109a033c16f0032 0x2fc05e870d00c2 0x1daa041c16f0f16)) (q (w 0x1e4c16b855d005e 0x18415384510e1a 0x56408281070752 0xb4033808302ba) (w 0x9400c878b004e 0x2724078402582de 0x9406e801f15e6 0x8040e28316803f))) (q (q (w 0x1f4c191831f0a7a 0x126431786290bca 0xa9c3c9804d0ed6 0x9b454d82d70862) (w 0x21c3868107020a 0x56423b83a900c2 0xbac385878902ba 0x37400c816f028e)) (q (w 0x54a00fc01f004a 0x126c31782750446 0x1e24016872f0396 0x1ac3c5877b0e16) (w 0x9c53c8818804f 0x11dc5d9804d0ed6 0x2f4386806102be 0xac00f80bf0176)))) (q (q (q (w 0x5bc00c86e9004a 0x1144594401981ba 0x11442d0401f8b42 0xd141a089c4804b) (w 0x9c42b64027890a 0xbe32a85528057 0x67a033c1c512f1 0x2d3424040838512)) (q (w 0x16e418f80190d9a 0x22f43c98841104a 0x1c2c3c48229044a 0x1e2c155872f0ef6) (w 0x1e4a00cc31908ee 0x1d1400c8585117a 0xaac2be86270bba 0x1f8449384770f16))) (q (q (w 0x20544124019877e 0x8f41948157050a 0x3743f080190ed6 0x4440894019877e) (w 0x19f2043c1db0606 0x1e443c78b8d0cda 0x1a4c01783988113 0x20f410d807303b6)) (q (w 0x1e340d5822309e2 0x11c44e786e8811b 0xe0c1d7878712a6 0x137c26b837d076a) (w 0x128406e808d09f2 0x1e440d5878f0fce 0x1cbc3c680890986 0x167c3f885b50e8a))))))) (q (q (q (q (q (q (w 0x98a044c55b1156 0x643498073010e 0x1e342cf87f10112 0x66397874501ba) (w 0x1340ab855d0f25 0x15745a040198032 0xca415382dd104a 0x55c3c9870d0472)) (q (w 0x35c1c08b3280e7 0x1e3c24a825904f2 0x1f640d5843d0882 0x1b34374855d0f1a) (w 0x5d40b884770d26 0x155c289872f054e 0x24e44308a4310f6 0x1dec385878909ce))) (q (q (w 0x21e0ab87930e8a 0x15542858a6114fd 0x22612e85250602 0x37400c808700e6) (w 0x21e1c1819680e7 0x641538aaf1081 0x1fec147408d80e6 0x3743a286890482)) (q (w 0x6ac386808d009a 0x1cbc252878d0e4a 0x1cc06e80190e8a 0x144409589b2811b) (w 0xaac27c40f58602 0x88c34984c30207 0x19a4191887d0a72 0x90414785c50bba)))) (q (q (q (w 0x12943c681ab01ea 0x148c39787931082 0x24e44a485570a26 0x1e2c3a2808d09ce) (w 0x1dac02680dd0032 0x664344401980e6 0x10c2f4407384ba 0x13d44a3809d07fa)) (q (w 0x5a4009861b16b2 0x45c48987f90af2 0x23649388f506ce 0x37621984350be5) (w 0xcb419581cf170d 0x4360268912820f 0x19b421888d30975 0xd44250867d123a))) (q (q (w 0x44e026867a821f 0x4a63b382b10ea9 0x5463a889d10de9 0x24b20a9c4fb1175) (w 0x12240bb4155849a 0x1edc0f28a0082b3 0x8e44b7416d8eca 0x33448f418f846a)) (q (w 0x65e2448ac8832b 0x27420cec16f1511 0x27d209bc0db026e 0x22440a441cb8942) (w 0x52602681131226 0x1ba4378810f0de5 0x134528804d0dea 0x23d45528420821f))))) (q (q (q (q (w 0x43a0e7c67d0c1a 0x31414b89db01da 0x43e0ab813304c2 0x52203cc35100f1) (w 0x7c42a981110a26 0x55c05a819309ce 0x31413082410dea 0x52614b8877021e)) (q (w 0x7c408881570219 0x1a5a086c8770326 0x1bc34c869b0396 0x55c026823b00a2) (w 0x13941e384f880a3 0xde407e88c90072 0x144099403983b2 0xb042a385130072))) (q (q (w 0x9040868673099e 0xa64062825704c2 0xa5c43b810f0006 0x46c3cd40398292) (w 0x1b5207ec79d00a3 0xf5c07e410d8236 0x215c51e40fd8a02 0x2b34089410f95ba)) (q (w 0x46e37a86f110ce 0xb14559800f1555 0x15743ec400f8596 0x7562ae869c8293) (w 0x2eec43087ef079d 0xe415141d782ae 0x3d4235800c8073 0x23c4273855711ce)))) (q (q (q (w 0x1dda07ac2610e3a 0x1343ba87730396 0x7c60cc84728397 0xa72104c4370931) (w 0x40c34c40398072 0xb4414d41038456 0x28a20dbc0e5036e 0x127c026423b894a)) (q (w 0x90e00288d8847f 0x132007c2cf001d 0xd1c01341d783ae 0xde2ae8036804f) (w 0x2b212cc33f06a5 0x20c439940ad8012 0x9e61a0840c84ef 0x19a148c04d0961))) (q (q (w 0xd0401a40678952 0xa5e19b83aa806b 0x25a14cc16f08b1 0x88c0814097866e) (w 0xa6e29f834c8207 0x26b214ec55f0811 0x13419042a18abe 0x14bc01b42c58632)) (q (w 0x9661a18258806f 0x2c8a01ac3c90069 0x1e9c08142cb809a 0xa6e28f829a8207) (w 0xb3e16e82d7000d 0x4de1a88071026d 0x1b82171c4370291 0x12a425e42e59142)))))) (q (q (q (q (q (w 0x2a740b88106860f 0x136c2b282208683 0x18143f88b448687 0x1bdc417825e868b) (w 0xee434e849302e6 0x97e1c1855d0f82 0xd1412f80810ded 0x3c194425f8aba)) (q (w 0x5621a2c4e7001f 0x1e7c5218557059a 0x1d9c39e87b904be 0x3c1a28b5b03ae) (w 0x259c26f8a40801f 0x22c43dd84a10bfe 0x87455985ad07c2 0x88c19282350472))) (q (q (w 0x1ed40eb833d001e 0x2d6c3b383ed0e7a 0x8c2007c4a50f72 0xc440d285990b76) (w 0xbe417d822104e2 0x16342c885d50aee 0x45c0408b9300da 0x2140b986f70db2)) (q (w 0xc643b383ed001e 0x75c3da87ad0e46 0x3d2007c73d16b6 0x2aca036c8bb094a) (w 0x3c45a806d10ea 0x20c45d8400f8262 0x3d60d0803880db 0x2192007c157001d)))) (q (q (q (w 0x3f6340889101fa 0x4c642d84650ded 0x5140a0804b02c5 0x4240ba803a8097) (w 0xad43ee403b8216 0x5162e68adc8283 0x56656d863302d1 0x58e1f782650a21)) (q (w 0x249a0b9c9bd0d15 0x9bc12a41a5878a 0x97e17286f683af 0x232094c1290e7d) (w 0x191c1dc408d88fa 0xbe60668a50859b 0x19a025c04b02b9 0x3c00c40678cfe))) (q (q (w 0xafc37b41dd83ba 0xa9c55c82fb8d42 0x80e1b38202864b 0x10c421b8ac303b9) (w 0x34421d891c868b 0xcb21a3c6a10dd2 0x13cc319434d9522 0xd7e5b2874686a7)) (q (w 0xf5c25989870d01 0x126c101849886d7 0x17743138321063e 0xc342c6858b0b0e) (w 0x256c21a84808407 0x97408343218936 0x135a12ec3010606 0x12f21b6c38f072e))))) (q (q (q (q (w 0x10aa1b9c1c7037e 0x265a1bac3e70892 0x2de42a443778916 0x1d8c250876086f7) (w 0xe9653d874e8733 0x132a1d4c1e50fe9 0x19b450f43ab8c7e 0xef4131867d09aa)) (q (w 0x7ba1dac351103a 0xfac4c541ef8b52 0x1141aa85e8878f 0xd841ee83d3156e) (w 0x12840a583bd06da 0x18041c18a7311f2 0x1fe430d855b1156 0x7e28f801e8797))) (q (q (w 0x1a6c1e9c06f04e9 0xf4a1eec7830dea 0x2afc3c443d38456 0x12b425387950f52) (w 0x3f607e867a87c3 0x1f7a1e9c3d30b3d 0x88c10843e7809a 0xb1c5b443ed8646)) (q (w 0x8441d3815e858f 0x15745ca406580ca 0xa4216415f809a 0x846389813e8053) (w 0x5f40c08ab70e35 0xfce4b58b14874f 0x3c3a8896511f9 0xfde0c7869b00de)))) (q (q (q (w 0x11dc2bc80eb1139 0x1af40b889270ff2 0xfdc06d80cd0f22 0x3c3a8823f178a) (w 0x1cec12d82410dea 0x1cdc153832a87ef 0x742204c00f0ea2 0x416082810906f2)) (q (w 0x1af408288610899 0x1a6c03783f70812 0x1437a82410e76 0x1132082c0a70156) (w 0x115a084c1751416 0x4260ba81090466 0x33411f8a510e75 0x42400787510d7a))) (q (q (w 0x2ac12d80a7020a 0xbe437a40a78dea 0x3c3a8873b020b 0x8fc4394109847e) (w 0x68c113856a83a3 0x2c0c0ed8221043a 0x1fc40b481150606 0x1c7c0e8859f0b6a)) (q (w 0x3c3a887a90f06 0x1a6c03786d7047e 0xcac0ba81710dea 0x9b439d81090d7a) (w 0x3c053826904fa 0x33419886bc8213 0x44400787511226 0x1a6c2ca8aea83a3))))))))) (q (q (q (q (q (q (q (q (w 0x1bd439d823f03a2 0x3c053826904fa 0x1a22053c1090222 0x29e0538109850a) (w 0x21ca0c7c18f065d 0x8fc0078751019a 0x11340c741d18102 0x1b5c0b88861153a)) (q (w 0x1af43fc85791726 0x8fc37a808103a2 0x29e39d80a70eca 0xda4033418f87ce) (w 0x1fa413d8201080e 0xe544b689610fba 0x1c7c0c78499093a 0x1ddc15f804d0f06))) (q (q (w 0x19a0c7c445014e 0x80420383690782 0x1f743f487e104f6 0x1c7c4b6854112c2) (w 0x1ddc15f804d0f06 0x1af2033c6bd088a 0x133c1bf418f831e 0xadc2a689ef0ae6)) (q (w 0x1ea438f82a70576 0xe2c02f816083a3 0x3ac564833f0182 0x1b5c09c8489166a) (w 0x27fc013826d0626 0x17bc0e8896d12c2 0x10fc22183c105e2 0x1c7c47a89270862)))) (q (q (q (w 0x1cec3d587a90f06 0x29c3bb86bd009a 0x1482013c18f0f76 0x1af401387910872) (w 0xc8a013c0a70eee 0xbc42f789ff03a2 0x1cec3d487830e3e 0x1eec0538777009a)) (q (w 0x306221843f0862 0x3041c7839709b5 0x17744b587b703ca 0x156c2be89271156) (w 0x1cec013876511ea 0x29c3bb86bd009a 0x20437a4027831e 0x31452886f48183))) (q (q (w 0x1cec1dd834b085a 0x29c02687f90c06 0x12443c8873b0182 0x3ae01384311516) (w 0x1d4415381a105e5 0x1ddc3f2832302da 0x29c026859f0bca 0x2af44b741618e76)) (q (w 0x5b63a882c11772 0x12ac445804309b5 0xa4c0cf824b0026 0xabc0d5828f04c6) (w 0x165c3d9863b02da 0x1c7c0b082250452 0x19b42e787bb0f52 0xbac2ad88ab0cfa))))) (q (q (q (q (w 0x17944b587b703ca 0x1343bb873b0b3e 0x26544de4161814e 0x117c4bf416d8f56) (w 0x1eec0b0816d132a 0x5cc082875082c3 0x13941e687270f22 0x25bc26784f9040e)) (q (w 0x88c3d981c1157a 0x1fe430887bb0f56 0x29c02687e1077e 0x87a082c4770e76) (w 0xa9c01c81a10182 0x4143f283230ea2 0x1f841ca81610eca 0x1ddc013847701d6))) (q (q (w 0x17940c787bb0d7a 0x29c026859f0b6a 0x84c04340278e76 0x8a418b8271051e) (w 0x173c3f2896d044a 0x155c26f87b70b3e 0x11dc3d4871f05d6 0x1ddc39d82af08fa)) (q (w 0x1bd2060c0a7009a 0x1d94053804d032a 0x9c414740c18182 0x17cc3d985730356) (w 0x15d41e082250452 0x1f944b6843f0886 0x1c7c47a867d124e 0x1cec15787a90f06)))) (q (q (q (w 0x29c02687770d7a 0x9c35e879d0182 0x139c16f84f88183 0x249c293892481d7) (w 0x88c07583bf0556 0xb24169832312de 0x17743bb87ab054e 0x416053804d0afa)) (q (w 0x10fc545844315e9 0x1edc24c88f90296 0x25bc273855708ee 0x18ac1c3861b0f52) (w 0x1e74053804d0ff2 0x2aa20b0c6bd004e 0x21c3c884cb0426 0x167426f81730c76))) (q (q (w 0xf0c3d984f9132a 0x1f84155847708f2 0x10c43db852711ea 0x1e0c26782c10a8e) (w 0x19f433687ab0f52 0x1343fc862b070e 0x1cec11482230f76 0xc5a043c0a70eee)) (q (w 0x23d43db847d115e 0x9b45dc84ab0862 0x1ea438f808702c2 0x1eec082855b1156) (w 0x1fe4315838700ce 0x1e740608751009a 0x1cec1148225004e 0x26c2043c0a70eee)))))) (q (q (q (q (q (w 0xbc447a87e108f2 0xc7c15b89ff0ae6 0x1c7c1128229010e 0x15f42ee87a90f06) (w 0x1cec3fc862b070e 0x9c3ce87770d7a 0x86a043c0a7009a 0xc2c0fe876501ea)) (q (w 0x3d605387770e76 0x1f8423c83c30be5 0x18ac1c382f111ea 0x3d433b41618ff2) (w 0x15dc3bb873b044a 0x3d6053804d0ab6 0x15cc15b80870645 0x5842be85dd0e3e))) (q (q (w 0x41407a87830f52 0x19c3dd879d009a 0x1af401380c10ea2 0x2582013c0a70eee) (w 0x9c033c2290576 0x1ddc35e804d0e76 0xf742cf4027814e 0x8ac02687a90e3e)) (q (w 0x1cec05387770d36 0x2742344027804e 0x1fe430d81211226 0x76405f89d6810f) (w 0x1844b781b105a2 0xb40108095058e 0x56a010c02702de 0x8404940c182de)))) (q (q (q (w 0x5bc05d81010c62 0x30402f815d004e 0x1f5c228879102a2 0x294406287ab0532) (w 0x167c3c182750446 0x5a408887a90e3e 0x5bc2bc873b0102 0x11dc3f083bf004e)) (q (w 0x1343fc862b0932 0x25ba010c0a70eee 0xd240118061006a 0xb407d8093012a) (w 0xeb2011c16f0f56 0xc41a4896f09d2 0x24404a80550066 0x2f4011863100be))) (q (q (w 0x840ae80bb017e 0x1f8424c83bf08ee 0x9d4111862b0f56 0x1ea438f859f0f06) (w 0x1cec04081690222 0x1343fc85790eee 0x86013816f014e 0xc41a4806512dd)) (q (w 0x24404a80530066 0xaac011863100be 0x1eac05d80bf017a 0x6745b5402382de) (w 0x5bc01084310046 0x294406280270f56 0x167c3c182750446 0x5a408887a90e3e))))) (q (q (q (q (w 0x15e43bb873b0102 0x86053804d0ff2 0x15fc05c831300b9 0x158c2f9848113fe) (w 0x6c1e08ac50ade 0x20451e83b906c2 0x8e08a8099044a 0xc611084d50981)) (q (w 0x2bfc1538ba31299 0x28cc0d583130ea2 0xcc3db87b30062 0x23d449383af1086) (w 0x11c423a84770816 0x1e743b2802306fa 0x1b5c08c81151726 0x89408880990042))) (q (q (w 0x204528827502d2 0x15e4301866d0aee 0x19f42ad859f0b12 0x1ea43c1871f0ff2) (w 0x1ddc026873b0f56 0x860428027014e 0x1ea43c1871f07a5 0x1a6c0538777009a)) (q (w 0x8637a873b0042 0x1552011c9930aad 0x35406140278a56 0x11dc150403187b2) (w 0x14e1fd82f0806b 0x1344898b0712d9 0x10ec150405d8632 0xf54281405f857e)))) (q (q (q (w 0x19342b185ed0492 0x71427184ab0c96 0xd940218017040a 0x16d455382211402) (w 0x22442ad86350b3e 0x128457783930cf6 0x19640e8a708087 0x21603882d90371)) (q (w 0x24623c847b1095 0x1afa053ca290041 0x1a7205cc55d02ae 0x171c37b40bb80e2) (w 0x1d4c48a86f6817b 0x90428980c185c6 0x44423b82ff0aa6 0x41c15382e1041e))) (q (q (w 0xcac196825d105a 0xa140cc88310032 0x2eb406040c3801e 0x155c23b82e28183) (w 0x90417f80f58416 0xb8415380190182 0x3d418140c1801e 0xa9c00c80c10222)) (q (w 0x2a0a060cabb001e 0x5ac2c785751472 0x1bdc34e80db00de 0xa9c17080c10ea6) (w 0x5d400781330032 0xb9a037ca430186 0x290c0c9819902ae 0x1742037c00f00de))))))) (q (q (q (q (q (q (w 0x1ff42c781db0aea 0x342060c1ab02d6 0x21ac52840c3801e 0x131207ac1330de2) (w 0x173c09a8293056a 0xd4421186130fe2 0x4cc03780f50356 0x3c00c8157104a)) (q (w 0x20406040f58186 0x4cc07a86b90d42 0x209448e40c18186 0x55c42f80c30032) (w 0x30600780c10e9a 0x1b434482fd005d 0xbe194823909e2 0x30e060806f102a))) (q (q (w 0xd3c07884110075 0x17040f98003091e 0x96c13f855309ca 0x4b45b180890502) (w 0x30c18183010472 0x3041ac88150652 0xee007883100de 0x1be026815707a1)) (q (w 0x217a017ca43005d 0x226026800f02ae 0xbe026802f0605 0x204147883b02d1) (w 0xbc153886b0356 0xc0c0ab82410222 0x1340ed808905fe 0x132017c85b00de)))) (q (q (q (w 0x55c017406f8172 0xa0453b402f809a 0x217c06d885a8113 0xf3a05cc04d001e) (w 0x8e411a81570112 0x20442d4089809a 0x172c2bb82210183 0x217c43581ab051e)) (q (w 0xbc0ab804d001e 0x13419482a70482 0x15743b340898112 0xf3c01383488187) (w 0x1340ab84e709ca 0x6144304027906a 0x3c0cc81931486 0xa0c19440f182ae))) (q (q (w 0x3ee27d8a5c81eb 0xb74037825310b5 0x6ac11c8329054e 0x3c0ab885f10d6) (w 0xb3426d406f809a 0x8842b284d88203 0x21ac082c1ab0942 0x9dc4218026820f)) (q (w 0x41c42f40279062 0x55c0af802f001e 0xf3409b4107809a 0x28ec288885b0032) (w 0x129443581070042 0xfd401383c903aa 0xbc1df81010706 0x3c42f815f0112))))) (q (q (q (q (w 0x9e026815700de 0x143c1e680b90849 0x130c0f183cf0a4a 0x28a400c8351142e) (w 0xe0c306866d07ea 0x8841a180210b5e 0x129443581ab020a 0x217c0af8089005e)) (q (w 0x1340ab806f001e 0x2a40614027804e 0x12842a985130d12 0x217c0af808910d6) (w 0x840178223001e 0x137c11a83cf13f6 0x55c03780c1004e 0x3d41e7402f809a))) (q (q (w 0x1340ab82850aa6 0x28a400640a989f6 0x216c0ea81370032 0x14444358175079a) (w 0x1294521886110f6 0x844fd8557079e 0x9c26f802f0152 0x3c42f806f0182)) (q (w 0x9e02681570112 0xbe375882f1715 0xc0409f8211118d 0x1294428404d8076) (w 0x91c17b406f8042 0x9c0994089861e 0x2a649d8595004f 0x173c05cc0270b3d)))) (q (q (q (w 0x1ee42fe879e8183 0x9c48440c3804e 0xc6090803081eb 0x9c22288a70281) (w 0x4164f686f68203 0x82083c23d1499 0x13ec135411987d6 0x4de27d852c825b)) (q (w 0x9a209fc8070041 0x9c24c414189f6 0x56e28f802082a3 0x14e20afc0270a75) (w 0xfc4010416d804e 0x6161f7802082e7 0x126a0c7c5050041 0x9840104195804e))) (q (q (w 0x6c61328020833b 0x820e0c02710e5 0x9c47a41d19182 0x766474802083ab) (w 0x24320f9c0271221 0x26ac0104207804e 0x83e013857c8417 0x19f2108c0270fb9)) (q (w 0x9c33d421b804e 0x89e01387f8843b 0x244a119c0270ab5 0x1ef40104239804e) (w 0x9261f48020847f 0x82125ca070041 0x28ac0104253945e 0x97627d89b884b7)))))) (q (q (q (q (q (w 0x291a130c0270fc1 0x1a9c010426589f6 0x9ae27d8a5a84d3 0x14c213fc0270fcd) (w 0x21440104281804e 0xa6656180208507 0x249a15acac10041 0x53401042bb804e)) (q (w 0xafe4a48020829b 0x82160ca230041 0x9c49542c995a6 0xb4e51d8020859b) (w 0x8216cca210041 0x9c56842df8e4a 0xbc61b7802085c7 0x82179c0271171))) (q (q (w 0x168401042f793ca 0xbf6013840285f3 0x2802187c0271621 0x2dd4010431f804e) (w 0xcae0138b3e8647 0x2d0a196c0270835 0x9c43e432f804e 0xd0e013883c8663)) (q (w 0x27f21b4c02714a1 0x9c116436f804e 0xde627d8472845b 0x2f1a1bfc027161d) (w 0x13ec142439589f6 0xe5e01387e8850b 0x247a1d6c0270e31 0x13ec1ae43af804e)))) (q (q (q (w 0xf6013803c86bb 0x82095c12b0041 0x9c131400d801a 0x3a601380e884c7) (w 0x821abc3570041 0xa7401043cf8fda 0xe1e0138386853b 0x105a13ac02704e9)) (q (w 0x24f401043d1804e 0xf6642a802087ab 0x19d21eec4fb1435 0x9401043e7804e) (w 0x5560138154804b 0x24721f4c0271679 0x9c57743eb804e 0x1ce039802087df))) (q (q (w 0x822046c0270119 0x9c0e74209804e 0xfc6013891a839f 0x820e5c4fb0395) (w 0x13ec4ee43f591ce 0x8ee11d802087ef 0x1a0208dc4fb0235 0x13ec0f843fb804e)) (q (w 0x100e39c802083e3 0x11721a3c027068d 0x9c3f94409804e 0xd161a280208817) (w 0x82190c0270641 0x9c101416382c6 0xdae013836a8407 0x19a1bbc3770041))))) (q (q (q (q (w 0x9c1e94067804e 0x7e00f802087a7 0xf2a206c027169d 0x9c0d243cb804e) (w 0xed601383b4834b 0x3f627d802701f9 0x5821f0c4fb07c1 0xdd40104161804e)) (q (w 0xfce01383f286eb 0x821f6c02707d9 0xf1c010437b86f6 0x21e01380868043) (w 0x192021c0270085 0x13ec0844027804e 0x42608c888080cb 0x2be21e3c2af15fd))) (q (q (w 0x1e7a208c2330942 0x9fc3b04413886e 0x213c2ff44178ec6 0xfea20dc6f10de6) (w 0x15ec123831d04f6 0x2e3439f427b8172 0x72a212c7630ec2 0x1d02213c741049a)) (q (w 0x19845854429971a 0x1dcc21487748867 0x10ee12684088853 0x11dc21fc43103a9) (w 0xcfe19f8bc28887 0x2d32222c60d0435 0x1a7406e82c5045a 0x1eb439186d90ef2)))) (q (q (q (w 0x7542ee84370f0a 0x10dc0ea4447841e 0x1de41e986f68893 0x1e143d687230d3a) (w 0x8dc11a81330892 0x8ac36f444d88ee 0xcf634e833d078a 0x285c228c6350465)) (q (w 0xcf41e484f90986 0x5d4526433d8ef2 0x218452182e7076a 0x1ee439e87b5067a) (w 0xa1c00c81930332 0x64226844909ce 0x66c4218477050e 0x225438a80e885cf))) (q (q (w 0x4f40c8818704b2 0x4cc1118b870606 0x78c27c82410582 0xb4c05380c50156) (w 0xb9c08c88c505e2 0x6641438843094a 0x121c273819b0326 0x139c15f84e70aae)) (q (w 0x1a4415383ec81d3 0x8dc5c3820d0a9a 0xaec1df83c509f2 0x13340cd81930332) (w 0x210c0c3c0b90bca 0xa14273819b08ee 0x10c40a8419181d2 0x83c31384770322)))))))) (q (q (q (q (q (q (w 0x78e1e486f88323 0x54c27381910aad 0x13340f140e981d2 0x6444d08abc8323) (w 0x61a106c4e70336 0x66c4d0815709ce 0x11dc21f8abd08ee 0x9660a98187957a)) (q (w 0x189c104800d0031 0x9642ab8477041e 0xb0614380e909ce 0x342618a170031) (w 0xc5a0f1c28703c6 0x8ac11682a90752 0x78c1f4869d0662 0x86c2f285b50cda))) (q (q (w 0x1ee43da8b350172 0xb043d687230ef2 0x7e40cd82870266 0xddc0c3814701d2) (w 0x3c427382590aae 0xd3c13b84d281e3 0x55c27381930aae 0x61e07880e9046a)) (q (w 0x198431f80831615 0xaa4156859b0ae6 0x66e1148b188107 0x4cc0d583070356) (w 0x86c33681f9150a 0x20c144830683c7 0x13fc0bf824503c6 0x139c0fc85530a26)))) (q (q (q (w 0x78e10d887f0cda 0x133429f829b13e1 0x76c00c831f0206 0x4cc0d581f106d6) (w 0x154c23b85130a4e 0x12841cc879b0aae 0x14bc273828703c6 0x76c1bc410381d2)) (q (w 0x1dd42508775156e 0xa1c081876d0eaa 0x61c11988ab0332 0x2414378410381d2) (w 0x1b4c2ab84770f32 0x214c0a981030f62 0x3a407884e7043a 0x1dcc186837e8207))) (q (q (w 0x20a0f1c9af0da6 0x4740be87951492 0xf9c45682f50562 0x179412681f9061a) (w 0x21fc33680b90af6 0x61c08181e30436 0x109a08ec0e901e2 0xa1c08e85530a26)) (q (w 0x476081818709ce 0x139c2a985130219 0x86c43f81e3023a 0x61c0788103049a) (w 0x111c00c410381d2 0xe3423b81f9001a 0x61c11b82870446 0x105424783a309a6))))) (q (q (q (q (w 0x3a41a781930aa6 0x139c15f80f10aae 0x18404a40f18206 0xb740054061846e) (w 0x2ac16c400b85ae 0x25612980a70256 0xca418182c90b81 0x1d4c0a482a70166)) (q (w 0x144c21887d7137a 0x12943a58095056a 0x4642378477073a 0x1a3459b808e8157) (w 0x652081c74b078a 0x1540278103121e 0x8fc37f834b06e2 0xdf416980ab0532))) (q (q (w 0x7441ce834908ee 0x96c08c81d908de 0x129404a80a70362 0xcfc47d404f8e96) (w 0x9a4073823f07aa 0x1d2c04a846f027a 0x59a02ac119085e 0x18bc46287f1018a)) (q (w 0xa642188151090e 0x46409e82690dc2 0x44423b874b012a 0x40c0f9404f809e) (w 0x92c1cd83490742 0xa641ad801d0862 0x4f41a582690042 0xf3c237805506fa)))) (q (q (q (w 0x29c12d8095009e 0x13e25281190e96 0x2a7a02ac87f0435 0x2b2c11340ab8562) (w 0x43623b82f68207 0x98a08ec8a504cd 0xcac372412b83ca 0x61e16e881e8293)) (q (w 0x5c448188610015 0x20c4007800301de 0x306060829281df 0x210a0e8c8310691) (w 0x20c400341d99062 0x78e41889bc800f 0x228a0f8c8310491 0x20c416c41f39062))) (q (q (w 0x8d64188b36845b 0x9211fc8310555 0x20c45c340259062 0x92e41883408493) (w 0x2cd2129c831059d 0x20c400f42599062 0x2e418800a803f 0xf8a04ac8310129)) (q (w 0x40c1fe80a10c16 0xfc03e835107d6 0x2a12050c1c10472 0x7941f7425b851a) (w 0x1d5c19c83350266 0x6ac22884c084cf 0xce4199877f0e5a 0x15602a850284d3)))))) (q (q (q (q (w 0xcdc1998445083d 0x1abc424878484ef 0x9dc21c84370206 0x1d0c0ce83370666) (w 0x12941ea427784d2 0x1c84040872c8513 0x1b9c19a83330222 0x314087872c851b)) (q (w 0xccc373828d045a 0x9dc133410f866a 0x43e087877b0f02 0x4441fa82670f01) (w 0xcd407c861b08d2 0x43c3be800f066e 0xbda087c2690e86 0xce402a4267801a))) (q (q (w 0x2b9202ac10f066e 0x19b43ff410f861a 0x9de02a821b0482 0xbbc15380390ead) (w 0x1543b48b09150a 0x86c33684c10342 0xce41348743001e 0x1cb202ac77f0666)) (q (w 0xdc3c28055042e 0x19b43bd84c101da 0x86c0e082390206 0x1b9c19b83390666) (w 0x3143bf82690e86 0xce4199877f04ee 0x5a202ac2690e86 0x2b1a134c077024a)))) (q (q (q (w 0x269a063c055018e 0x31c0b381c10242 0x1dbc356816104d2 0x2e43f886e50e0a) (w 0x233c1f7427780aa 0x6561e08194851b 0x9e61f2827908dd 0x752098c1310d41)) (q (w 0x75214cc477020a 0xfc0eb429b924a 0x24ec4e882951506 0x75e02a87f10b9e) (w 0xaae10282290955 0x5ec12d874904e9 0x2e41b48081043e 0x96e02a82330aee))) (q (w 0x15407a80451605 0x1ec10b81d6857f 0x36c0e080b9150a 0x604571871683af) (w 0x2c0c048418182f6 0x7542bc83c304d2 0xb0602a822704c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,869296444452053131),(6,121510666362994),(7,1581239),(12,14362787926),(15,9187473961886441472114),(16,986406525491798130),(17,14765613227),(18,1121508469750571122),(19,58829979648070),(20,972895728287670422),(21,2312442301262406305528384630046738),(23,12766128769493857951774),(24,104584702257691367991140371),(26,544986688108634168),(27,12282019961),(28,1121499123901980838),(29,14362878139),(30,136351724028038),(33,156548001685547136136507382776407676731426),(36,19193389078),(37,66498963696978244131782802),(38,8043753299772299427996),(39,986406528108871734),(40,111833681617250121631350834),(41,16617155269953007911884985071055224838),(42,67),(44,13355960682153648021546),(46,2398342472750273388566),(47,990858444313993241),(48,7674624745370176069768),(50,106115422896243),(51,35737282355225),(54,102816418201768),(55,16711565426),(57,12550840434),(60,12618090917005437362198),(63,1414190210337841178),(65,4126125166018348733987820322666955129999425570),(66,100955858448327420332466193),(67,50032745373715),(68,11585073224685896048666),(70,30226503095057157787475997),(72,14315123812294747291714),(74,8338914727845095194738),(75,2332724718724998253256490438705158),(80,282281462117727562099715203094),(82,134700644655253),(83,1017933926738837618),(84,47832447049754),(85,1441218405574606903),(86,120409073836179),(89,1116998272919207993),(90,16711516190),(91,14630346782),(92,432),(93,1116971880478400527),(94,136345348079646),(96,30790016876566),(97,1117012562409029646),(99,15089589791725851959306),(104,117659959230487),(110,15052993573043837698114),(112,824242854582894622),(116,14698258487),(117,1121510668841124013),(119,869281049879920779),(120,1417271),(122,3154370586),(124,3506368),(125,136355281010803),(126,981848498159411250),(128,8120623129),(129,47834259308566),(130,136349643120670),(131,106114750734351),(132,986406526230020210),(134,16711041117),(135,11584848044704326213661),(137,3408064),(140,120410953375858),(141,864754907847475230),(142,990894184818172050),(148,9150449853955188408377),(149,3948067134974747598862),(150,837768498751094899),(151,1825580289944514897476308764278790),(152,1585403418477559838),(153,46),(154,1288059733152096281),(155,1117027411990839411),(159,842271545871089778),(160,819754100241612915),(161,7822338331537795268742),(162,2029367053930492846102),(164,1116998272918454302),(165,1558304301117038618),(166,842274297670066290),(167,7896026174758721044494),(168,23623073880),(169,16644415603),(170,517946396431958042),(171,2040001),(172,10552519497145680912398),(173,16712114290),(175,1693419988130136120),(176,1837523629655998489),(177,1017931725836279922),(182,1693419988130267192),(185,120410684416114),(188,11437499272096353927190),(192,24025686051),(193,1116958686003912803),(194,118211661160562),(195,106114214789273),(196,8120926288),(198,14905419600110310195234),(199,134704335839346),(200,1121526063077630097),(202,23623073869),(203,120410080764061),(205,3991996743188942522144407684479892077878231074),(206,102816619585650),(207,108816532174561988472799270),(210,753681),(216,102816350888050),(217,10847144907794660253702),(218,10847144912192706764806),(219,824256599686324359),(220,157232243326993),(224,2080555022),(228,2351296),(229,864754907847589938),(230,12765561280206010277919),(231,986372986695770134),(232,14228750536),(234,753752),(235,282276625491981290012196331551),(236,14832853192),(238,14362820694),(241,136903762043084),(244,13355924648406880313355),(245,10994520702001000833034),(246,10994736874783114616842),(247,14905446625006609326090),(248,1121516717900103794),(249,120410617757896),(250,11544125578),(251,8120926233),(257,5821299172063615601848455277027354),(259,30790016974870),(260,193522167414871),(261,124259244089458),(262,136900808777873),(263,413),(264,66528238829624),(269,420),(270,416),(275,428),(278,986406526230118514),(279,247603725700719154157431570448),(281,424),(282,98968060436625),(284,2080587798),(285,120410953105522),(287,14228791441),(289,118210050842771),(292,98967926169768),(293,106114348982425),(296,11289668611578937106450),(297,869296444452053127),(298,282270278373146871828672757766),(300,14228717725),(301,819690869530943519),(302,6863013045421294633075),(303,1116998272918429726),(304,720976),(305,463901001343385614),(306,6863013036624933150835),(307,136903829151858),(308,157236269932555),(309,121510196109427),(314,8782530966338704686193726175043598),(315,105563317559360),(316,120410953392282),(317,4243233067197262110767),(319,517972787932479526),(320,63779392733266),(321,136904365719666),(322,12953428083),(324,16711827570),(326,7084067697090454093866),(328,1116998272986169408),(331,2028471242300489109506482273075206),(332,136354274148382),(333,1998936),(334,1042382087290659613793833115686),(335,819734300173066256),(336,990858444381102136),(341,32946032782360415232712738),(345,11437526291494759424041),(346,1099002568590942322),(349,753744),(351,117570065311063619559219223),(352,30226503194134150566371351),(353,2434136759790973803798492227059736),(354,175926223011888),(355,55315034689386229911437448),(356,986406527370879090),(357,12885426198),(358,32989308665882),(367,124257364779122),(369,4966629390),(370,864791192133902366),(372,7969961829223347151000),(377,481918149437308975),(379,16711909490),(380,136903694680178),(381,1116976274834137118),(382,113652751966364216383176756),(391,6107562013),(394,13318999609771288756258),(395,247606446115881701997610811420),(398,11585037196439035723823),(399,26391433527334),(400,1010265461218737063579445895197),(401,968374537346556018),(402,74961333740315296645193758),(406,414381199336103967),(407,206716307021912),(415,136354006147224),(417,463901001410535438),(418,8080511648040630501465),(419,7896026202250874249246),(422,106114952986654),(425,981886983817388059),(427,68312278770055771986509938),(428,869297543963713689),(430,8043748772530420236403),(431,8043618185727237677083),(436,3154370582),(438,1630361895557537869),(439,32989308600346),(441,1612345298024603689),(442,968391028141899890),(443,14295474290),(444,842273197957398643),(445,75264635300050911911919730),(447,517946946456313882),(451,23623065677),(452,12175328519691929477130),(458,7785422317698141044851),(459,66527433523256),(460,102262299713594),(463,14765629643),(466,100063276458038),(467,24294154275),(468,91277847448039477437923375),(469,1837534625711849512),(470,35737886384145),(471,50031738740758),(475,67797402372312751034125638329052971018),(483,35738154885145),(485,2332742054721878788405403396096014),(488,130872972157190267312922638),(489,30225580753343275612758033),(490,136904365981810),(492,136904768684146),(493,9187523505331438747824),(494,1103481976277581939),(495,12470404365078758055954),(496,1666451723256750181),(499,1441187618846343197),(501,56630755123222),(503,58830449360938),(504,48384350666774),(505,3568255355679117545971117879083974054243409926),(506,102816619380850),(507,981904029939548275),(508,65289927034732198289293326),(509,63779392602162),(513,14765432946),(514,12550594707),(516,481917599077490714),(517,50031738740750),(518,481918149437284378),(519,684577383084515351),(520,517973337956999210),(521,1117012560395837527),(523,837732757307605030),(525,13355960682700450684958),(530,108205723864023092169228335),(532,108205945224951976683896879),(537,120906233092572646318964786),(541,4243233054552609906714),(545,1810649),(552,359),(561,14027169822),(576,15052993575241854238749),(593,136355885244595),(594,227),(597,4021732510230617849890),(603,34759827313132582266462237),(610,11543707678),(612,1621353597059530792),(613,1621361843598065704),(624,120409074057373),(625,200118431744044),(654,52174511276858908223245567086349860904),(656,6174736449),(677,1121523865061097589),(680,123615100291544634567647238),(684,1117022464725639347),(689,14351864145614343323654),(691,14499438098204019736582),(692,14647012050793696149510),(693,14315123789751604543522),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,3481903),(700,3514655),(701,3547451),(706,66524816007216),(709,3383583),(717,14794739135668052885538),(723,3186987),(728,213312571277356),(730,3547439),(732,23623311433),(734,3186995),(743,3547447),(746,3416379),(747,13430860047556110811178),(748,247606446115877198397983440924),(754,3547457),(755,118761685926023),(757,6288294709540321106910483858055195),(759,14942313105852063088706),(761,15052993570294320398402),(764,123323642009937538569273382),(767,13355929156955920621615),(768,3481935),(769,3514703),(774,3449175),(776,3514711),(781,3514715),(784,247616118703174372530829410332),(789,3514721),(794,3481959),(819,80273610948714),(822,3449191),(831,2454431560583041301546289728946210),(833,117269494144196338226946082),(834,11806461178466844139537),(836,12550815916),(850,120410617389210),(859,810742502202212376),(915,1540287703315832914),(922,200118431785004),(940,963872582959571002),(992,183623408033806),(996,1288079525166702614),(997,10552654622728702066710),(1000,12766128789284396204058),(1010,35737819283481),(1016,3547423),(1018,11142297321521979711530),(1028,11437526296992653131814),(1029,118211527385238),(1032,16375963786),(1033,1121514517064655001),(1034,869297544836251801),(1043,950361788171845811),(1052,5839052830),(1058,1117010367546597430),(1059,1121530462063755417),(1061,14315123807345938333762),(1063,63228831621150),(1065,3416411),(1072,12953428128),(1073,3247018808625449869326),(1080,102265051201563),(1087,3449203),(1088,120410617364618),(1089,981884780365078567),(1090,963872585039691799),(1091,102816753819802),(1093,29922832695026112912244742),(1094,2170465435547780508135207559380998),(1095,13208332681418425950255),(1096,3416435),(1097,11142315338119445266446),(1100,183624683593798),(1101,824194469158314015),(1103,1666452816124330034),(1106,14765433011),(1109,3481963),(1110,11585073225236054728730),(1112,3416427),(1121,118211594215559),(1124,134704738697353),(1127,105560834596928),(1131,1914056233065988110),(1135,9150454355355659141272),(1142,118211594494102),(1143,819738705199775883),(1149,120960977617100),(1150,2066283061724846407694),(1153,106115221397657),(1155,1288061931101593622),(1169,100616656593031),(1172,53199119357155448965939336),(1175,12953518249),(1178,101167352135848),(1180,1999021),(1181,1288077325875011610),(1192,11437373169657520209951),(1195,157232243359761),(1198,1012721393541574235948121702410),(1201,98967590600806),(1202,12953452601),(1213,120960977158219),(1222,1933405),(1224,110025605509579661912916011),(1225,15906463915),(1226,1802445),(1231,12618090908207934595091),(1233,8117382631936224346265),(1247,1121523865061171353),(1254,13208413748962376736809),(1256,1288077325875011598),(1257,492746647754446132791208009302057658155042),(1265,1666452822567051362),(1268,12618090910408166268998),(1271,136903694680245),(1276,1630433370859986986),(1279,122105197422654854925770786),(1282,120409073991837),(1284,106115020095641),(1288,12550750355),(1298,118211594076294),(1305,2089335797133173826439968242941962),(1308,1116992771199459367),(1310,1504242962169978911),(1311,11437499272096421175334),(1318,9664061455),(1319,1504258906229702670),(1321,105557411618831),(1322,12322888959833321889823),(1323,837768498281513018),(1324,98967590600734),(1327,864790096045736000),(1329,995415378779332754),(1330,14295589002),(1337,1504261105521393678),(1339,1999025),(1344,7969961829223346929810),(1346,4362534960),(1347,98967925956638),(1359,175926223011896),(1360,35738087718941),(1361,1504258906229432337),(1363,13208386729564038815782),(1368,8120885328),(1371,1630361895557619754),(1372,968375087236792473),(1374,1802413),(1378,123615100178952994481725446),(1383,968367938397724810),(1386,98967590600810),(1390,157233317142550),(1392,122406174417886809864421391),(1398,10552519497144876220463),(1405,117570471193471488694116358),(1407,4362567736),(1409,117570471175457090184601610),(1412,4362567728),(1413,112443752355270242096021554),(1417,1288059732078215175),(1422,9150404801458388541468),(1424,1825580289944514910987658006249487),(1430,100059182391311),(1431,1288077325338140697),(1432,136903694655641),(1436,15839486109),(1449,91276150149420264703877134),(1451,8043744286519219970071),(1459,16376242333),(1462,1794253),(1464,136903627448473),(1465,118477903405421912725274630),(1467,65288783476248604570755222),(1474,12765628834200420605963),(1476,12765984654305714978847),(1478,108203104088588605979025455),(1481,1288061931101593614),(1484,869297544232272025),(1487,1117010367815032890),(1490,102258474082319),(1491,12953264273),(1493,12953395353),(1503,1117014218320576540),(1509,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12440488363004d 0x11843e0402780aa 0xb3e1138603034a 0xb1454f81c30a39) (w 0x9820e1c5e50af6 0xaea169c3f10766 0x6cc1e083511132 0x15bc2b885a501ba)) (q (w 0x704091807d05a6 0x89c30183690472 0x264455b41b380aa 0x15444642d98706) (w 0xbc602a856885cf 0x15ba000c0550001 0x1542b842f580aa 0xcae02a895c860f))) (q (q (w 0x17ba198c0550c41 0x154425433380aa 0xcde02a85f2866b 0x159a19cc0550ac5) (w 0x1542a8433d80aa 0xd2602a8a328683 0x2b121a7c0550cfd 0x1541db435b80aa)) (q (w 0xdae02a8ae086c7 0x2bea1b8c0551605 0x154240438d80aa 0x4be02a812e8737) (w 0x2c8212ac05504a9 0x15413a439d80aa 0x37602a80dc84eb 0xc82046c0550119)))) (q (q (q (w 0x154101432180aa 0xe8602a83d28407 0x5821d1c0550795 0x1541f9416180aa) (w 0x10e02a80428767 0x14a048c0550121 0x154050405380aa 0x28617082f880ab)) (q (w 0x237a077c00901dd 0x2d4c16242f9801e 0x17942da8169058b 0xed607c80b90af2) (w 0xa521b7c11706dd 0x46423743b7849e 0xf2e2288aa68793 0x1e41a8899f0739))) (q (q (w 0x7a61c281e8873b 0x104426c84b905f9 0xc6c2b982ab0cca 0xaae11988ab0612) (w 0x5b425c84e30bfd 0x192c19a82b90a32 0x103404f83390692 0x27e11988ab05e6)) (q (w 0xa2e166828b0471 0x1042166c3390ad5 0x10e443142fd8086 0x58406f438586a2) (w 0xf3e1a882e281bf 0xa6608282990541 0xc1a080c1010d41 0x70411c807d0242))))) (q (q (q (q (w 0x1bf43a48161018e 0x31e113857904d2 0xf041dc83910575 0x2a7a150c2270c06) (w 0xade12882b704e2 0xe463b681270ea9 0xc1a1dcc3390121 0xcf45b943d3808e)) (q (w 0xb0421e833487c7 0x89c2bc826906e2 0xc2c0de822e87cb 0x2ac2c288090612) (w 0xfb607a813287d3 0x50a1f9c0cd06d1 0x2c12980631016 0x3dc494808b0126))) (q (q (w 0xc9c02580bf01fe 0x12e2278b308017 0xb0a031c8ed03a1 0x15cc19b408b837e) (w 0x30615780c081ef 0x92207fc44f0141 0x27bc194837903a6 0x113c4df82e1001e)) (q (w 0x3bc36a414381fe 0x31407189070cce 0xfec1e6842b0bce 0x15e40a18763049a) (w 0x211c28980ff044e 0x3c3a7844f05c2 0x3bc33340ff8de6 0x38e21585e701c6)))) (q (q (q (w 0x15ac2d482b303d9 0x104188837105ea 0x34c0aa837f0112 0x241c5c9811701ae) (w 0x218456a4041849a 0x5c448182dd05ae 0x1c6c3b180410daa 0x1bcc007874f0f4a)) (q (w 0x2e42bd85cf0fe2 0xc0a020c0ff0f72 0x144c2aa824b04d6 0xbfa077c3cd07f6) (w 0x38c07782410496 0xb5c08540e38082 0x29409b842d003a 0x20445328acf0cce))) (q (q (w 0xc0402680570276 0x10407f824105fe 0xf341fd401d81c6 0x204456785130856) (w 0x13617f830100ae 0x128c1ee84050855 0x3c453b8b9880af 0x74007804d00ae)) (q (w 0x3fc007874f0082 0xbc42fb8388803b 0xf145d386988083 0x74218804d84c2) (w 0x100c5d58ad4803b 0x1d3c07881d508ee 0x2a02bc01d001e 0x73436a806b08ee)))))) (q (q (q (q (q (w 0xf340c2808d0816 0xd5c3cd8175047a 0x1c6c3b1809515da 0x4cc379800f0f4a) (w 0x24bc036400b803a 0x186c00582df102a 0x1d3c07882270af2 0x10c4252801d001e)) (q (w 0xe1c1f2400b80ae 0x761078627075e 0x1d8a02bc00b0075 0x1e3c06d8057075e) (w 0x1bcc007874f0016 0x2843dc40578f36 0x2a43c7406d886e 0x3c3a786f30016))) (q (q (w 0x2fc0ab8136811b 0x5c44d1815d0aaa 0x23408881170daa 0x22a046c7630de6) (w 0x22414a82090622 0x17542ba8627115a 0x12dc2c6858f0b16 0x122436a8117120e)) (q (w 0x1e9438d808d08ee 0x1e3c06d80f30632 0x93402b86f30016 0xec007874f0ec6) (w 0x4440e740578016 0x2c036878e8117 0x2e026843100ae 0x1bca026c07d0681)))) (q (q (q (w 0x1d3c1138579026a 0x4cc00586bb001e 0x5400b827e8017 0x11402383ee802b) (w 0x1c3c02a8798802f 0xd601a81d480af 0xfc2036c2d30381 0xce2036c06d1072)) (q (w 0x11c1e7408d970a 0x1c9c04b807702d2 0x183430088990786 0x75413080d90fe2) (w 0xfac05c821b0466 0xb6c5bb40a186a2 0x2a606d8178814b 0x1d643ae87010141))) (q (q (w 0x2fe0ee86e30ece 0x282071c0d9060d 0x36c3a480db0dfa 0x35406c808c81df) (w 0x1c8c1eb832d0122 0x104c3e586f70f72 0x77421a8437173e 0x246077806c811b)) (q (w 0x882077c3390c71 0x1a72079c17d02f6 0x2ac42bc86f70372 0x2ec1dd40ff844e) (w 0x2ac4301841d0dee 0x2ee11380ff04c2 0x1eb207fc4370069 0xec4233410b865e))))) (q (q (q (q (w 0x16e41f241358576 0x1d743b3873f026f 0x4ee113862b070e 0x1ee41608371004d) (w 0x15e413487ad0ea6 0xb643d24027844e 0x2120a1c64b094e 0x10f419b40858862)) (q (w 0xe0c043833882bb 0x9a43a4874f066a 0x50a0bcc2270af2 0x16e40bc801d06e2) (w 0xe1c09a802708f2 0x8e413483a70c56 0x89c2bc816900fa 0x50e1b8856a804f))) (q (q (w 0xebc00e84410581 0x1fc43018084803b 0x21605c822704c2 0x1d4c36c824d021d) (w 0xf14042410f8ece 0x5e615e822e810b 0x2e4c483807706e1 0xf9a0c2c331066a)) (q (w 0x177408b830d0516 0x8b40ee41b9841e 0x22e0458238839b 0x1360e0804d0471) (w 0xb14079838d0d05 0x2e243ad41cf82d2 0x4419c864a83a3 0x9a401b82d9010e)))) (q (q (q (w 0x1cfc1cc83870706 0x1d6c38087670ec6 0x89c2bc820f0c4e 0xf4058835c83a7) (w 0x10b41ca842a807b 0xf601e8a248163 0x141fb88c304b9 0x12406280b1007a)) (q (w 0x104a01ec2270af2 0x89c2bc806d0f92 0xd845e583b880db 0x102c4f483d700ea) (w 0x86c43f82270c22 0x1e62058c26103aa 0x4cc058870f0142 0x89c30d8579011a))) (q (q (w 0x36410d887f07c2 0xf40ee806d01aa 0x1d1c1af8026807b 0x186c45881d3007a) (w 0xdba01ec2270226 0x11dc0fb406d861a 0x5c04c847107c6 0x4cc1b480f50222)) (q (w 0xc00884190716 0x1d841cc8037017e 0x1c043b387630e7e 0xaac0d6809e811b) (w 0x8a40f288930b72 0x1b5436c86d1044a 0x48c15080f3076a 0x3d40408871022e))))))) (q (q (q (q (q (q (w 0x16d410786690c4e 0x234099809f8172 0x1a0a058c03d16da 0xce43d687b904f6) (w 0x28f4001801b006e 0xed4238837d0716 0x2040888123023e 0x89c301836901ea)) (q (w 0xf3410d887f1796 0x2c4244813311f6 0x2c601e8b6d011a 0x1b40fd895702f1) (w 0x2a8408b83e70112 0x83c2ee86c7013e 0x2e42bd82270af2 0x1b637e87530e92))) (q (q (w 0x1b424489e311f5 0x21fc04680b1074a 0xf601e8b6d0436 0x5f436786d10039) (w 0x74408781550372 0x89c30d828706a6 0x176200ec0b90af6 0x1644e6820703f6)) (q (w 0xe6409d85850156 0x1d9c3b181290ec2 0xa1c3ad875d0e02 0x86c336820f0bba) (w 0x740a381131162 0x186c0938026803b 0xa840c24027844e 0x16e428a8071034a)))) (q (q (q (w 0x1e7c3cc805107d2 0xa1c013870f0f2a 0x15e410786270bba 0x86c43f8575044e) (w 0x2040954059849a 0x9c02c87990f36 0x44c458801d050e 0xccc1cd8194803b)) (q (w 0x9e189818d0ae6 0xc5c28b827109fd 0x2734100843d004e 0x161405585b9006a) (w 0x1d9c09487610732 0x1774143875d0e02 0x21fc336820f0c4e 0x34c16640278436))) (q (q (w 0xc2c0d381af03d2 0x2024250805d0612 0x1b0c3688b1d0156 0xa1c08786d30daa) (w 0x86c2ba820f0bba 0x6e412680b90af6 0x23ec1e6889e80b3 0x162036c21b10fe)) (q (w 0x9c126806d0912 0x44c458801d16da 0x2efc238401d807a 0x138a013c111022e) (w 0xe341da864b044a 0x175a01ec0f50102 0x19443328b0b05da 0x21fc184830b0ae6))))) (q (q (q (q (w 0x81426c40598436 0x6f41e5406d83c2 0x2bfc5428059038a 0x7944e940718942) (w 0x1b4c36186d10942 0x17fc09940898daa 0x4444bd8390811b 0x2343aa409f851a)) (q (w 0x1dd446781131162 0x7fc04f807e811b 0xccc327409f8eaa 0xdb41b38735087a) (w 0x2c64c682bb03aa 0xe4408b84890d95 0x2c43aa807f013e 0x1de43b7808d09be))) (q (q (w 0x44c45880b90af6 0x7600e8775119e 0x2b7452a858301bd 0x44099833d060e) (w 0x180c2bc8287006e 0x4ec024407f844e 0x1c043ae838300fe 0x48409287610ece)) (q (w 0x1d8c11385790eb6 0x62c18481c28093 0x4cc0f28081039e 0x16d414380370022) (w 0x10f4150833480ff 0x17401a816506e2 0x16e403f835f0562 0x2e43ca870f0246)))) (q (q (q (w 0x15e410786270bba 0x1e7c093879b044e 0x12600e8049024e 0xf241be8a5503b9) (w 0x4cc0a8847708e2 0x189c3b08037068a 0x1fe1138603041e 0xd42528095173d)) (q (w 0x1d9c00e807f0252 0x180c52a87b480ff 0xf240ee8133044e 0x9c36c837d0912) (w 0x772013c1170222 0xf240b283cd0842 0xae423b81cf08de 0xd1401a81510216))) (q (q (w 0x44401b81330022 0x83c33486270bba 0x16d411386110af2 0x5940a7408d8172) (w 0x122402e82ef0792 0x1d3443882b10156 0x17610785dd0222 0x1c9a04fc4a50129)) (q (w 0x82423b846f079a 0x17404f81dd086e 0x83c3138111011a 0x9c00e82270c22) (w 0x74024811100fe 0x1260768036804f 0x17606280db0399 0x102013c02707d9)))))) (q (q (q (q (q (w 0x293c1de838f008e 0x1fe10181688083 0x102c113861b0269 0x16e404e83b8811b) (w 0x1c143e8808d00ee 0xebc20580130ede 0x186c10786270eda 0x1d541c88779044e)) (q (w 0x10dc3934013804e 0x1a941e483cd03ba 0x44408b86cb0912 0x89c30887730eaa) (w 0x74009877907da 0xe0c1e74013804e 0x16d40798274803b 0x236086832c804f))) (q (q (w 0x2c4a04fc26703ba 0xd5451e407d80fa 0x169c19c81eb0163 0x135c16c81ff0c96) (w 0xfbc458838704d2 0x21c31385790c06 0x83c11383830226 0x1c043b083990ec6)) (q (w 0x2fc09383ec817f 0xf3c1c18762817f 0x7740468761174a 0x4c05f813304ce) (w 0x91c15084aa811b 0x15ec040831d0bfe 0x2c2403681330172 0x1284038837300b2)))) (q (q (q (w 0x1c3c3ad852f0f36 0x1e6410d866d0f2a 0x23400981131162 0xb545b3802480db) (w 0x204359857902b2 0x15c09980cf044e 0x1b40ad826703ba 0x15a046c013011a)) (q (w 0x374211405796ae 0x99c0ee835101b6 0xe1c134807d060e 0x189c2bc8611010e) (w 0x1d8c10782270706 0x1d7438087610e7e 0x77204fc09f010f 0x1b404f826700ae))) (q (q (w 0xf6a02bc08d0026 0x1b60ec844b099a 0x140c26b82730955 0x11c41e6837d09fa) (w 0x1d8c1cc806d08de 0x21fc3808279047e 0xf4c06e408d8436 0x7740508a5501b2)) (q (w 0x88c1148225011a 0xa8408880990d1e 0x3d41b483a104ea 0x1c043ae8133174a) (w 0x1d8411386030172 0x27e00981131162 0x1c5c369887100fd 0xc24044407f8f42))))) (q (q (q (q (w 0xf9c4588229044a 0x177408983b515fe 0x13342a682a7041e 0x4cc24481d90896) (w 0xcec24140898026 0x10c431183b30a42 0x6c216830707c6 0x11c41be8a3d0696)) (q (w 0x314114822501e6 0x44408b8123023e 0xa842ee86030b6a 0x2e407a8369076a) (w 0x1064044820f044e 0x20404f828708b6 0x1b4406e40898266 0x2fe23b848903aa))) (q (q (w 0xf3c3d881b51125 0x168c05f847106fa 0x8a40c0832b067a 0x45c091811f01b2) (w 0x15e433685b50222 0x3d41b483b50542 0x774113821b0172 0xa1c09980810112)) (q (w 0x3740504089813e 0x2864bd83ce813f 0x1fa044c08900ad 0xa2203fc4770912) (w 0x121c01240cf8232 0x221408882d508e2 0xf3c02a80f506fa 0x1c043b080cf03ba)))) (q (q (q (w 0x1552012c08108b6 0x28202ac15b00fe 0xd041508055017e 0x44408b80d90302) (w 0x86c07a83690cda 0x20401280cf03ba 0x15c04480130266 0x12c4098a56804b)) (q (w 0x1f9454286ab054e 0xa84088808c8097 0x2e9407a8229044a 0x1a3c02582230266) (w 0x12e39f808501d2 0x15614f88930d31 0xd2c216899503c5 0x1b4238837d147a))) (q (q (w 0x31413c8055047e 0xda404082230222 0x180c042825b01ea 0x4cc05c85b5044e) (w 0xf04190404b8096 0x1dc1ce8307012e 0x1f421a899f0206 0xd4406d89d11276)) (q (w 0x1c043b0873f0122 0x15e410786270eba 0x2c2a02ac2270c22 0xaa433281b3094e) (w 0x2544026811f037e 0x93406d893b0152 0x21fc2ba82270af2 0x36401e404d8436)))))))) (q (q (q (q (q (q (q (w 0xe941b482a10bfe 0x1340998b2d0e9e 0x12c0ee80550302 0x22c410d866d0a5e) (w 0x4c02b80250226 0x1b1c15383e6807b 0x7e2448487003e 0xf5414181730239)) (q (w 0x1774027873f003e 0x22a00fc4a5041e 0x27e4238404b886e 0xf7a026c4891672) (w 0x15628184ff0802 0x220c0d5804d10e1 0x93408881270bd6 0x15d40f2800f0876))) (q (q (w 0x22c405c85b50436 0x98c3cc406d843a 0xda4088816500ba 0x3d40f2806d024e) (w 0x134363405d8266 0x794088811706be 0x3d4007821d1162 0x136005805d0266)) (q (w 0xb9a02ec3ff03a9 0xa5403d824f048a 0x1b610d85750382 0x1d403bc26f04a9) (w 0x70414a829300f6 0x21c09d40758472 0x77404a875b0e02 0x3c252873f01b6)))) (q (q (q (w 0x1d840d58075009a 0x13410d85750e7e 0x1dc1494075801e 0x1d603a813280ef) (w 0xb041d1849114e5 0x1d8c380875d174a 0x1d8439f82270c06 0x1f60268075001e)) (q (w 0x16dc118839b0349 0xafc0e2812f060e 0x98c1a1801703be 0xd9403e8ba501ea) (w 0xc640d58425082e 0x1d8c3b087010eba 0x1d41cc821b0cda 0x13439f80d301ae))) (q (q (w 0x4ca03ac133001e 0x13403a81c1174a 0x1ec03b8294809b 0x7ba01fc03f0356) (w 0xd0c02281fb05ea 0x34c06b816504c6 0x59c01f816a808b 0x223a01fc7f10b9e)) (q (w 0x12840d580438086 0x86c33686f10836 0x1b6c376821d1162 0x134370407583ca) (w 0x10e02185fe80ef 0x1b8c03dc0750265 0x296203ec00b009a 0x1bc41a381871412))))) (q (q (q (q (w 0x55c026800f0dee 0x3c4007809500ff 0x100c1a64085894a 0x214026807f001a) (w 0x3c03b807d01e2 0xa0c41383d480ef 0x1bac03d809480fb 0xf1405d830f03ba)) (q (w 0x5d40b886870d82 0x12940058077001e 0x40402681570dc6 0x1b8402680f1098a) (w 0x11c2005c04d001e 0x129c27f404d8222 0x130c2a54077895a 0xd2c1e684bf07f6))) (q (q (w 0xa54062842d0856 0x86c33680b90b9e 0xa4a03dc019089e 0x93c219407f8136) (w 0x28fa042c2e70b36 0xbcc0d583a90636 0x101c1a74087849a 0x2c00986e48113)) (q (w 0x1bcc03a86e28117 0x1d6099800b0026 0x98c0b7806b0125 0x8fc37881050066) (w 0x1d41bb803504b2 0x2a1434386c10446 0x97c045868507ce 0x1b8c0f286f7050e)))) (q (q (q (w 0x4cc379820f0bba 0xc5a019c00b0026 0xc54265406b848a 0x804114806a80eb) (w 0x173c57f8a85051e 0x8943fa406b8172 0xc4c0cd408b83be 0x20c57f8a8500d6)) (q (w 0x1d74380852f0732 0x86c43f866d0356 0xcc05c85b50116 0x1d8c00587550ec2) (w 0xdec22188a480d7 0x1f60ad828300fa 0xcc14384a500d6 0x22e067826680d7))) (q (q (w 0x10a035c06b0265 0x1dcc46781e50356 0x22c433687050eea 0x21fc1268077043a) (w 0x73c05a40438436 0x2a140d48309042e 0x17740788a3f15fe 0x173c3f885b5041e)) (q (w 0x21fc12680770172 0x1ac09980430436 0x1aea046c00b0066 0x6ac04380a900f6) (w 0x2e42e785b5050e 0x222c02c407b849a 0x17ac18581a90e2e 0x1024179811f0246)))))) (q (q (q (q (q (w 0x14bc03d87b103ca 0x22c405c85cf0b6a 0x21fc1268077043a 0xabc15680b50436) (w 0x10c04682a70552 0xcc03580f10016 0xa1c252807d0266 0x298c17b40338066)) (q (w 0x1c13289288087 0x140968a87036e 0x1b8401680e5058e 0xcc37080370066) (w 0x1600580130dee 0x8fc558837503b9 0x248c52c4007877e 0xb1c002800700c2))) (q (q (w 0x1bdc01b802d01ca 0xcc00580130dc2 0xc241e08088800b 0x7541088397044a) (w 0x1bdc5428aff017a 0x414003c1330db6 0x1417d86e30de2 0x1600580130dca)) (q (w 0xbec37180070de1 0x2c00981050dca 0x3da002c00502de 0xaf41858441087a) (w 0xa8458480bd0572 0x1bb436d86f7075a 0x1a1c52683c50456 0x2c00986e50dc6)))) (q (q (q (w 0x572002c0050266 0xe6c0c481d50782 0xaf411285730b72 0x2bfc584862b0572) (w 0x1bb436d86f701f2 0x4c37186e5061a 0x4cc00286c10016 0x7a002c00b0026)) (q (w 0x2c0128057007a 0xa415140078066 0x4e16a844f1026 0x37419b805d0e4d) (w 0x774527832b0786 0x180430881230026 0x3d415080c50fe2 0xda405c8233044e))) (q (q (w 0x1dbc3a08a530ee6 0x2c00387550e0a 0x7e00281330066 0xa5c20388cf09f9) (w 0x9840ea84830786 0x2244029822d0c3e 0x48c08b8391071a 0xa8406280cb0222)) (q (w 0xb2c07a82770226 0x294c3b787050eaa 0x1c00f800b0d5a 0x772012c0050266) (w 0x1ab43b98025070a 0x14005800714a6 0x12aa003c133003e 0x1641c082f304de))))) (q (q (q (q (w 0x794038837309ba 0x7e4379884f0836 0x1b6c371852f016a 0x22c437886e50dda) (w 0x8cc31a800b0226 0x1c099808b003f 0x7c0994025800a 0xba00fc007000a)) (q (w 0x83423b819103b2 0x1405a82f709ce 0x2a8c343801f0dc6 0x214c0ee86f10266) (w 0x8cc300800b0226 0x27fa002c007004a 0xbac00240078666 0x1a944c985588017))) (q (q (w 0x4e40cb84e10912 0xc0c002401f800a 0xa612b8004804b 0x12016c13f0009) (w 0xbfc002402f827a 0xf618280048067 0x94202bc3010009 0x67400240598016)) (q (w 0x1860d8800480bb 0x12035ca110009 0x221c0024071940a 0x1f616f800480f7) (w 0x12043c00b062d 0x2b400240898486 0x2461ac8004811b 0x12049c6890009)))) (q (q (q (w 0xe4002407380e6 0x2561fa80048073 0x1204bc1630009 0x194002403b8076) (w 0x2860a6800480cb 0x75a002c1970009 0x2c15b40a98016 0x1160058044815b)) (q (w 0xfa015c00b0055 0x1224011400b8016 0xe942814005800a 0x8e069809b013a) (w 0x18c0ec839f03e5 0x60c3da403f91da 0x1b842c286e48137 0x2ee06680c6813b))) (q (q (w 0xf5403082670085 0xfdc21740438506 0x27a024c049085a 0x1e3c03c803101c6) (w 0x52a018c2690f62 0x14038406188fa 0x50413e8328800b 0x2f60ed802480f3)) (q (w 0x15d4147840f040d 0x1140b440bf8436 0x90401e40458382 0x914154828e818f) (w 0x50400481f4819f 0x260128057050a 0xb9c12285170395 0xbf4036802301ae))))))) (q (q (q (q (q (q (w 0x10a40d584c704fe 0x1d04382876f0eea 0x18d437287730ef2 0x35610d887f0466) (w 0x18e428b84c902d9 0xd41b8888b0882 0x8c26c84db008e 0x3ec0e0816909be)) (q (w 0x1ec411282170426 0x6a40d182b10b0a 0x15e40bd8a390356 0x22ac1078669044e) (w 0x4cc10d887f0466 0x11e0408262806b 0x8a41e584a905cd 0xd0c022802301ae))) (q (q (w 0x21fc11385790382 0x5f410d8575019e 0x1eb404d808281bb 0x2a14584858503fa) (w 0x11c0be80dd042a 0x86c43f82330c6a 0xb9c1b582208107 0xa4c12789ff01ae)) (q (w 0xac440485850376 0x1e843da87b112c6 0xd406780830e2e 0x15d4119857701e2) (w 0x3ea01ac1330436 0x9a04dc41109be 0x13fa013c2190426 0xf8c28b85bf015a)))) (q (q (q (w 0x6c1a882e70002 0x177410a81c10046 0x1bf410d887f041e 0x131c260874f03ce) (w 0x2e43a48027097a 0x1d341198635074a 0x1d4c3a7809b04b6 0x9e09980350e9a)) (q (w 0x26c14781db018d 0x1bdc37982e50356 0x35401386f10dc2 0x4cc004821b0aea) (w 0x67c1b88638804f 0xbf40dd806d03ce 0x6ac078888f14be 0x1c143b78775119e))) (q (q (w 0x18d437287730e82 0x20406e40358466 0x62023c1ab008e 0xfcc06d86b916e2) (w 0x3c4023896306d2 0xe4c19c85b0808f 0x88420883ef035a 0x3ba036c2330aee)) (q (w 0x84c13f819f06aa 0x5c114822500da 0xda4040825b0132 0x1d341d2874f01ea) (w 0x18d429780470dfa 0x3c426240478466 0x14bc01a80470dc2 0x260998009004e))))) (q (q (q (q (w 0x89c2bc80f30089 0x17e2013c2330aee 0x35c0e281e7060e 0x7041a182630046) (w 0x6ac25e821b10fe 0x9c25082330c6a 0x9e119857701e6 0x98c0e281df00e9)) (q (w 0xc1c1d540358686 0x87c00d8365038a 0xc7a022c27f0796 0x235c11940478356) (w 0x2b606983b680eb 0x50a03dc07b0651 0x7040ef81e70346 0x8cc2bb8075043e))) (q (q (w 0x1b4c0b780a4818f 0x6435c8115089e 0x5a406280cd06e2 0x89c2bc81c113a2) (w 0x2b41b540a58e2e 0x20406340ad842e 0x31e3d0871704da 0x1ed408a80870155)) (q (w 0x7040b480a506e2 0x8a41128697015a 0x1dcc1d089ff0d06 0x1ec4063822300f6) (w 0x9b438b87a10de2 0x177411385790012 0x4cc10d8575041e 0x11e05e8046810f)))) (q (q (q (w 0x14bc05a8081004d 0xb9a013c1990266 0xa4c17e824f0036 0x131412f827f1012) (w 0x20c36d86ed0de6 0x1ec01380d50452 0x21c0d580470446 0x15d4004826d0332)) (q (w 0xd22013c1330436 0x7040f381df0046 0x8cc2bb8075043e 0x9b4596821b10fe) (w 0x1d3c370874d0e92 0xd2400d84c0808f 0x5a4011801705ea 0x18d411385790382))) (q (q (w 0x8e10d887f0466 0x85c10a82fd0981 0x1d0411289ff0046 0x1d3c023822300f6) (w 0x1d243a686e1074a 0x8cc31a80270dfa 0x26004826d0266 0xca011c11107d9)) (q (w 0x88411181db00f2 0x76c0354027843e 0x9e0d58263004e 0x194057810700f1) (w 0x11e17e827e8067 0x161454281c70109 0x2e3443f8015042a 0x11c0ef821b0cda)))))) (q (q (q (q (q (w 0x2e42e781ab019e 0x93c00d82f4802b 0xd415888090526 0x33c00a821f13fe) (w 0x79c05c85cf0b6a 0x19b45c68365008e 0x560d5827f0436 0x543728033004d)) (q (w 0x1b6c37686f3109e 0x16d400480230de2 0x1b8200ac1330172 0x444099801501ea) (w 0x10c41fc40098012 0x6e00f8070802b 0x494183816107c5 0xc4c54f401f8132))) (q (q (w 0x9dc02a40238572 0xb541208609013e 0xe41528001060e 0x5c02281a1035a) (w 0x16d443f80c50132 0x86c1b480f50542 0x1dd43b988cf0172 0x3c52987050ede)) (q (w 0x11fc0ea40018a5e 0x4541ad805306c6 0x7c3cd80050daa 0x1aec3d882a10196) (w 0x9e11386030f4a 0x9840ea83c30735 0x1b4c08a835b00a6 0x32c00f8799000a)))) (q (q (q (w 0x112002c6b90542 0x128400b806d0426 0x2e42da80f30132 0xcc3d080048067) (w 0xa1c20c8013004e 0xda406280f50a5e 0x20405c85b501e6 0x3640188040800b)) (q (w 0x1e3c3d882a106a2 0x186c30886030af2 0x882009c099044e 0xb5401c81a1017a) (w 0xcc3c68b2f0d72 0x15e41b4852f0026 0x3cc07a8111044e 0x4e04080b90b6a))) (q (q (w 0x4c3d080330f49 0xda407a8225000a 0x4040852f1136 0x72a000c1330012) (w 0xce412083350a2a 0xa842dc801100ae 0x1de43b787050522 0x26400782270c56)) (q (w 0xda407a80170222 0x3c0998775119e 0x4cc004800f14a6 0x145400340058002) (w 0x89401940078a2e 0x1eb43dc87b504ea 0x20407980f506d2 0x226a009c0b90b6a))))) (q (q (q (q (w 0xf3403b83fb000e 0xc02b88810482 0x18ac01b82a10b72 0x3cc10d887f044e) (w 0x44405c85b50102 0x1e62001c01301ea 0x1c07e801f00a2 0x15c120807704ea)) (q (w 0xdc15085b90022 0x21fc113862b050e 0x20407983690436 0x3d408880b90b6a) (w 0xe09980130006 0x4610a8217008d 0x1400080030011 0x24d411b80ea8003))) (q (q (w 0x46c1e282410d0e 0x24e423b85130576 0x2d40c98463157a 0x16c01e4003801e) (w 0x22002c88108ea 0xf42001c0010006 0x16f4098868301c2 0x23ec02c802f08ee)) (q (w 0x9041e680a3000a 0x1b6c143811b0502 0x89c315884f0dda 0x6c36080230de2) (w 0x1b9437b80b90bca 0xa840034005801e 0x1b9437686db0b72 0x89c31586f7001e)))) (q (q (q (w 0x40018b6d000a 0xa6a003c1330012 0x144c0038a850a6a 0x3c3728b6d000a) (w 0xc37b81330012 0x22402440058002 0xb8c1e7834b0dd2 0x1bdc0048005016e)) (q (w 0x1600086f10006 0x26c2998219154d 0x24c12080290236 0x140088a8502a6) (w 0x3c37286ed0db6 0x1bcc00186f70012 0x1bc4099821b0cda 0x1843a740018002))) (q (q (w 0x282001c6c70e8e 0x44404a4005854e 0x4cc040800102d2 0x261b48132800f) (w 0x1ab43a086e5019a 0x4e000808a8023 0x23ba00bc0d10011 0x8e1168109011a)) (q (w 0x98c05f827105cd 0x1aec35b81bb15fe 0x33406b86b50d72 0x1f4078800901a6) (w 0x4cc0408001094a 0x9e00880130166 0x13c3a380bb0381 0x404080270d52))))))))) (q (q (q (q (q (w 0x2c05c40278266 0x5e01380168053 0xaa013c0c10d41 0xf1c3f280bf044a) (w 0x6ac01380c900ce 0x1b6c09980010de2 0x4437082af0dda 0x1bda008c0170d42)) (q (w 0x17400983250532 0x15e400386e50002 0x1312009c011044e 0x148423b8abd00be) (w 0x1a8400986e90872 0x89c2bc80070dca 0x31403140118022 0x1394120818f040e))) (q (q (w 0x82c2ab85550126 0x23a009c00101e2 0xcfc46480690042 0x3c411a802d047e) (w 0x29c01781771502 0x6c08c804f056a 0x82c04b800f0046 0x1cc0ab82f90076)) (q (w 0x1d4a00bc0010022 0xa9c21880bf02be 0xca4120818f05d2 0x19a427885130126) (w 0x83c2ab8555157a 0x12940ab8017001a 0x401d800f0266 0xa8409b40118022)))) (q (q (q (w 0x40148132802f 0x4c27889648037 0x5fc01540218aae 0x6ac14e88090952) (w 0x9e1588a388047 0x7c422984cd07b1 0x1294008800107aa 0x129400080428053)) (q (w 0x76596801c8057 0xb2a014c0290055 0x1dbc3828a53002e 0xfa00bc20f0c4e) (w 0x4cc0a2802b818a 0x6ac12080010232 0x23f2018c1330ee6 0x4cc0408145004e))) (q (q (w 0x129400080a70482 0x410581190056 0x82c0538031094a 0x9e01484a50002) (w 0x36c025801b0f69 0x6e01480270032 0x3d423b837d0099 0x4cc59681d5079e)) (q (w 0x13c42280190e9a 0x6e014801b0002 0x1db2013c2b10f69 0xa40998779002e) (w 0x124400a40178036 0x20406183830582 0x1eb439187b90f3e 0xac40094015818a))))) (q (q (q (q (w 0x40068133002a 0x9a004c4a50012 0x6406d80a90016 0x400b80b90012) (w 0x2600d80290266 0x7041c180b1003d 0x1d2437e8b2d02d2 0x1d3c20c82330c02)) (q (w 0x2e099874d0e8e 0x15e4005801d0031 0x1d3c3a3874d01f2 0x2600d81330012) (w 0x15d400080230265 0x2c03f88088017 0x8a42ba86f10356 0x2740a4821b044a))) (q (q (w 0x1b94370825f0dee 0x2609980290012 0x2e000805d00dd 0x1e00481c9000d) (w 0x4e000805d0475 0x1ba407f8005006d 0x1bdc0008013000b 0xb4455e8a588027)) (q (w 0x441918ab9001a 0x4002800100ba 0x1b9400580130dee 0x92002c009000e) (w 0xec000802f0592 0x39c0164007800a 0x46400380a7007e 0xec000820b0022)))) (q (q (w 0xb3c0014007800a 0x214c34687470122 0x3410e8021157a 0x4cc52684a5000e) (w 0xec0088ba7001e 0x50002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h94 h95 h97 h112 h119 h120 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1087 18),(R u34 Z2125 34),Z3684⟩,⟨(R u39 Z320 39),(R u82 Z1323 82),(R u48 Z2344 48),Z3885⟩,⟨Z606,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1855 39),Z3422,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1155 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3745⟩,⟨(R u1 Z424 1),(R Z1391 u123 123),Z2499,(R Z3919 u79 79)⟩,⟨Z631,(R (R Z1630 u16 16) u31 31),Z2995,Z4012⟩,⟨Z917,(R u98 Z1938 98),Z3496,(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R u48 Z2240 48),Z3803⟩,⟨(R Z509 u66 66),Z1418,(R (R Z2620 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R Z667 u79 79),(R u98 Z1736 98),Z3112,Z4035⟩,⟨(R u18 Z974 18),(R u48 (R u39 Z2013 39) 48),Z3560,(R u18 Z974 18)⟩⟩,⟨⟨Z287,Z1274,Z2285,Z3847⟩,⟨Z541,Z1439,Z2763,(R Z3964 u79 79)⟩,⟨(R Z722 u94 94),(R u34 Z1800 34),(R u63 (R u48 Z3274 48) 63),(R Z4059 u115 115)⟩,⟨Z1032,Z2088,Z3616,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),(R u98 Z2145 98),Z3703⟩,⟨Z383,Z1343,(R u126 Z2365 126),Z3899⟩,⟨Z614,Z1501,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z3456,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R (R Z2217 u111 111) u123 123),Z3760⟩,⟨(R u65 Z443 65),Z1395,(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z637,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u126 Z3004 126),(R Z4018 u87 87)⟩,⟨Z934,(R u98 Z1949 98),Z3524,Z4147⟩⟩,⟨⟨(R u65 Z221 65),Z1245,Z2253,Z3809⟩,⟨Z515,Z1424,(R Z2670 u56 56),Z3945⟩,⟨(R Z694 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨(R u82 Z997 82),(R u120 Z2056 120),Z3575,(R u82 Z997 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1285,(R (R Z2302 u47 47) u61 61),Z3858⟩,⟨Z548,Z1446,(R u120 Z2795 120),(R Z3970 u79 79)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1811 34),Z3321,Z4065⟩,⟨Z1043,Z2096,Z3632,Z1043⟩⟩⟩,⟨⟨⟨Z88,(R Z1126 u94 94),(R u98 Z2154 98),Z3722⟩,⟨Z403,(R (R Z1364 u31 31) u59 59),(R u48 Z2446 48),Z3903⟩,⟨Z618,Z1508,(R (R Z2964 u123 123) u125 125),Z3998⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z3464,Z4121⟩⟩,⟨⟨Z184,(R Z1208 u56 56),Z2223,Z3765⟩,⟨(R u65 Z450 65),Z1401,(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨Z650,(R (R Z1658 u94 94) u128 128),Z3085,(R Z4024 u87 87)⟩,⟨Z938,(R u39 Z1962 39),Z3540,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1256,Z2265,Z3817⟩,⟨Z522,Z1428,(R u120 Z2692 120),Z3953⟩,⟨Z702,(R u39 Z1763 39),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4047⟩,⟨(R u82 Z1008 82),Z2067,Z3582,(R u82 Z1008 82)⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3866⟩,⟨(R Z564 u79 79),Z1455,(R u120 (R u119 Z2889 119) 120),(R (R Z3975 u79 79) u115 115)⟩,⟨Z815,(R u98 Z1829 98),Z3327,Z4072⟩,⟨Z1057,Z2109,Z3639,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1141,Z2170,Z3738⟩,⟨(R u1 Z417 1),Z1381,(R u48 (R (R Z2458 u16 16) u47 47) 48),(R Z3913 u117 117)⟩,⟨Z622,Z1606,Z2981,(R Z4006 u115 115)⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3489,(R Z4127 u115 115)⟩⟩,⟨⟨(R Z189 u66 66),(R u120 Z1226 120),(R u48 Z2230 48),Z3793⟩,⟨Z478,Z1407,Z2598,(R Z3934 u115 115)⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),(R Z3093 u59 59),(R (R Z4029 u87 87) u117 117)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3546,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R Z2275 u112 112),Z3837⟩,⟨Z530,Z1433,(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨(R Z718 u94 94),Z1770,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4054⟩,⟨Z1021,Z2077,Z3602,Z1021⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1303 18),(R u48 Z2330 48),Z3881⟩,⟨Z595,(R (R Z1471 u31 31) u61 61),(R (R u120 Z2911 120) u128 128),(R Z3981 u87 87)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1840 98),Z3337,Z4077⟩,⟨Z1076,(R Z2115 u97 97),Z3670,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1088 18),(R u34 Z2131 34),Z3686⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u82 Z1329 82),(R Z2354 u62 62),Z3886⟩,⟨Z607,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1866 39),Z3424,Z4097⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R (R Z2195 u47 47) u59 59),Z3749⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),Z2513,Z3920⟩,⟨Z632,(R (R Z1631 u16 16) u31 31),(R u126 Z2997 126),Z4013⟩,⟨Z922,(R u98 Z1942 98),Z3500,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),Z1236,(R u48 Z2241 48),Z3805⟩,⟨(R Z510 u66 66),Z1420,Z2647,Z3941⟩,⟨(R Z668 u79 79),(R u98 Z1737 98),Z3113,Z4036⟩,⟨(R u18 Z981 18),(R u48 (R u39 Z2016 39) 48),Z3561,(R u18 Z981 18)⟩⟩,⟨⟨Z288,Z1277,(R (R Z2297 u47 47) u61 61),Z3848⟩,⟨Z542,Z1440,(R (R Z2779 u56 56) u62 62),(R Z3965 u79 79)⟩,⟨(R Z723 u94 94),(R u34 Z1801 34),Z3317,(R Z4060 u117 117)⟩,⟨Z1037,Z2089,Z3618,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),(R u98 Z2148 98),Z3706⟩,⟨Z400,Z1344,(R u126 Z2374 126),(R Z3900 u87 87)⟩,⟨Z615,Z1502,(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u18 Z894 18),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3460,Z4117⟩⟩,⟨⟨Z139,Z1190,(R (R Z2219 u111 111) u123 123),Z3762⟩,⟨(R u65 Z446 65),Z1398,(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z638,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u126 Z3010 126),(R Z4019 u87 87)⟩,⟨Z935,(R u98 Z1950 98),Z3536,Z4148⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2257,Z3810⟩,⟨Z517,Z1425,(R Z2673 u56 56),Z3946⟩,⟨(R Z695 u16 16),Z1746,(R Z3121 u123 123),Z4043⟩,⟨(R u82 Z998 82),(R (R Z2059 u103 103) u112 112),Z3577,(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1286,Z2309,Z3860⟩,⟨Z554,Z1447,(R u126 Z2799 126),(R Z3971 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1826 98),Z3323,Z4068⟩,⟨Z1044,Z2102,Z3633,Z1044⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1130,(R u98 Z2157 98),Z3724⟩,⟨Z404,(R (R Z1366 u31 31) u59 59),(R u48 Z2449 48),Z3907⟩,⟨Z619,Z1512,Z2965,Z4003⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3465,Z4122⟩⟩,⟨⟨Z185,Z1222,(R u48 Z2224 48),Z3787⟩,⟨(R u65 Z452 65),Z1403,(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),Z3086,(R Z4026 u87 87)⟩,⟨Z940,(R u39 Z1965 39),Z3542,(R Z4155 u115 115)⟩⟩,⟨⟨(R u65 Z232 65),Z1259,Z2269,Z3823⟩,⟨Z524,Z1429,(R Z2697 u115 115),(R Z3955 u115 115)⟩,⟨Z704,(R u39 Z1764 39),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4048⟩,⟨(R u82 Z1009 82),Z2070,Z3589,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1297 18),(R Z2327 u125 125),Z3868⟩,⟨Z565,Z1464,(R u120 (R u119 Z2892 119) 120),(R (R Z3976 u79 79) u117 117)⟩,⟨Z817,(R u98 Z1836 98),Z3328,(R Z4073 u115 115)⟩,⟨(R (R Z1071 u87 87) u117 117),(R Z2111 u97 97),Z3641,(R (R Z1071 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),Z2174,Z3739⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3915⟩,⟨Z625,Z1617,(R Z2990 u62 62),(R Z4007 u117 117)⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3491,(R Z4128 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1227 120),Z2233,Z3794⟩,⟨Z486,Z1411,(R (R Z2615 u55 55) u59 59),(R Z3935 u117 117)⟩,⟨Z663,(R u34 Z1726 34),(R Z3094 u59 59),(R Z4031 u87 87)⟩,⟨Z970,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3547,Z4165⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2276,Z3839⟩,⟨Z531,Z1436,(R (R Z2724 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨Z719,Z1781,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4055⟩,⟨Z1023,Z2080,Z3613,Z1023⟩⟩,⟨⟨Z317,(R u18 Z1306 18),(R u48 Z2331 48),Z3882⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2912,(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z3339,Z4081⟩,⟨(R u18 Z1077 18),Z2117,Z3680,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),(R u34 Z2132 34),Z3688⟩,⟨Z353,(R u82 Z1334 82),(R u126 Z2361 126),Z3895⟩,⟨Z612,(R (R Z1498 u94 94) u125 125),Z2948,Z3987⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1868 39),Z3445,Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3921⟩,⟨Z633,Z1649,(R u126 Z2998 126),Z4014⟩,⟨Z924,(R u98 Z1943 98),Z3505,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1239,(R u48 Z2242 48),Z3806⟩,⟨Z512,Z1421,Z2655,(R Z3943 u87 87)⟩,⟨(R Z670 u79 79),(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),Z4039⟩,⟨(R u18 Z983 18),(R u48 (R u39 Z2020 39) 48),Z3572,(R u18 Z983 18)⟩⟩,⟨⟨Z293,Z1280,(R (R Z2299 u47 47) u61 61),Z3849⟩,⟨Z546,Z1442,(R u126 (R u120 Z2793 120) 126),(R Z3966 u79 79)⟩,⟨Z735,(R u34 Z1802 34),Z3318,Z4062⟩,⟨Z1038,Z2091,Z3619,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1114 82),(R u98 Z2151 98),Z3719⟩,⟨Z401,Z1349,(R u126 Z2375 126),Z3901⟩,⟨Z616,Z1503,(R Z2962 u123 123),Z3996⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3462,(R Z4118 u115 115)⟩⟩,⟨⟨Z172,Z1199,(R (R Z2221 u111 111) u123 123),Z3763⟩,⟨(R u65 Z447 65),Z1399,(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z639,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3015,(R Z4020 u87 87)⟩,⟨Z936,Z1955,Z3538,Z4149⟩⟩,⟨⟨(R u65 Z226 65),Z1248,Z2258,Z3813⟩,⟨Z518,Z1426,(R u120 Z2690 120),Z3950⟩,⟨(R Z697 u16 16),(R u39 Z1752 39),(R (R Z3122 u123 123) u128 128),(R Z4044 u115 115)⟩,⟨(R u82 Z999 82),Z2064,Z3578,(R u82 Z999 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1288,(R (R Z2323 u111 111) u125 125),Z3861⟩,⟨Z558,Z1452,(R u120 (R u119 Z2886 119) 120),(R Z3973 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),Z3324,Z4069⟩,⟨Z1046,Z2103,Z3635,Z1046⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1132,(R u98 Z2160 98),Z3733⟩,⟨Z405,(R (R Z1367 u31 31) u59 59),(R u48 (R Z2456 u47 47) 48),Z3908⟩,⟨Z620,Z1514,Z2968,Z4004⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3467,Z4125⟩⟩,⟨⟨Z186,(R u120 Z1223 120),(R u48 Z2228 48),Z3789⟩,⟨Z460,Z1404,(R u98 (R u82 Z2587 82) 98),Z3932⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z3087,(R Z4027 u87 87)⟩,⟨Z941,(R u39 Z1971 39),Z3543,(R Z4156 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1260,(R Z2270 u112 112),Z3830⟩,⟨Z525,Z1430,Z2719,(R Z3956 u117 117)⟩,⟨Z706,(R u39 Z1765 39),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4050⟩,⟨(R u82 Z1010 82),Z2074,Z3591,(R u82 Z1010 82)⟩⟩,⟨⟨Z314,(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3875⟩,⟨Z593,(R (R Z1469 u31 31) u61 61),(R u120 Z2897 120),(R Z3978 u79 79)⟩,⟨Z820,(R u98 Z1837 98),Z3333,(R Z4074 u117 117)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z2112 u97 97),Z3644,(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1153 u31 31) u55 55),Z2179,Z3741⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3916⟩,⟨Z628,(R Z1628 u31 31),(R Z2991 u62 62),(R Z4008 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3493,Z4130⟩⟩,⟨⟨Z194,(R u120 Z1228 120),(R u48 Z2235 48),Z3799⟩,⟨Z497,Z1412,(R (R Z2616 u55 55) u59 59),Z3937⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R Z3096 u59 59),(R Z4032 u87 87)⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3553,(R u18 Z971 18)⟩⟩,⟨⟨(R Z270 u2 2),Z1268,Z2281,Z3840⟩,⟨Z534,Z1437,(R (R Z2726 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R Z720 u94 94),(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 (R u48 Z3270 48) 63),Z4057⟩,⟨Z1025,Z2083,Z3614,Z1025⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1316 82),(R u48 Z2333 48),Z3883⟩,⟨Z600,Z1490,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z3341,Z4083⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),Z3682,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1094 18),(R u34 Z2134 34),Z3697⟩,⟨Z380,Z1341,(R u126 Z2363 126),(R Z3897 u79 79)⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z3452,Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1185,Z2211,Z3758⟩,⟨(R u65 Z440 65),Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3922 u87 87)⟩,⟨Z634,(R (R Z1653 u94 94) u95 95),(R u126 Z3003 126),(R Z4017 u87 87)⟩,⟨Z926,(R u98 Z1948 98),Z3517,(R Z4144 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1242,Z2252,Z3808⟩,⟨Z513,Z1423,Z2656,Z3944⟩,⟨Z671,(R u98 Z1742 98),(R (R Z3119 u123 123) u128 128),Z4040⟩,⟨(R u18 Z985 18),(R u120 Z2053 120),Z3574,(R u18 Z985 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1282,(R (R Z2300 u47 47) u61 61),Z3854⟩,⟨Z547,Z1444,(R u126 (R u120 Z2794 120) 126),(R Z3967 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1810 34),Z3319,Z4063⟩,⟨Z1039,Z2093,Z3620,Z1039⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1115 82),(R u98 Z2152 98),Z3721⟩,⟨Z402,(R (R Z1363 u31 31) u59 59),(R Z2377 u112 112),Z3902⟩,⟨Z617,Z1506,(R Z2963 u125 125),Z3997⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),Z3463,(R Z4119 u117 117)⟩⟩,⟨⟨Z175,(R Z1205 u56 56),(R (R Z2222 u111 111) u123 123),Z3764⟩,⟨(R u65 Z449 65),Z1400,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z643,(R (R Z1657 u95 95) u128 128),Z3071,(R Z4023 u87 87)⟩,⟨Z937,(R u39 Z1959 39),Z3539,Z4150⟩⟩,⟨⟨(R u65 Z227 65),Z1251,Z2259,Z3816⟩,⟨Z519,Z1427,(R u120 Z2691 120),Z3951⟩,⟨Z701,Z1754,(R u126 Z3220 126),(R Z4045 u117 117)⟩,⟨(R u82 Z1007 82),Z2065,Z3579,(R u82 Z1007 82)⟩⟩,⟨⟨Z308,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3864⟩,⟨(R Z559 u79 79),Z1453,(R u120 (R u119 Z2888 119) 120),(R Z3974 u79 79)⟩,⟨Z814,(R u98 Z1828 98),Z3325,Z4071⟩,⟨Z1048,Z2106,Z3637,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R u98 Z2163 98),Z3735⟩,⟨Z406,Z1370,(R u48 (R (R Z2457 u16 16) u47 47) 48),(R Z3912 u115 115)⟩,⟨Z621,(R Z1525 u62 62),Z2969,(R Z4005 u115 115)⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3488,Z4126⟩⟩,⟨⟨Z187,(R u120 Z1224 120),(R u48 Z2229 48),Z3792⟩,⟨Z472,Z1406,Z2597,Z3933⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R Z3092 u59 59),(R (R Z4028 u87 87) u115 115)⟩,⟨Z951,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3545,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1262,(R Z2271 u112 112),Z3835⟩,⟨Z529,Z1432,(R (R Z2721 u55 55) u61 61),Z3958⟩,⟨Z712,Z1766,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4051⟩,⟨(R u82 Z1011 82),Z2076,Z3596,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1302 18),Z2329,Z3880⟩,⟨Z594,(R (R Z1470 u31 31) u61 61),(R u120 Z2901 120),(R Z3979 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1839 98),Z3335,Z4076⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z2114 u97 97),Z3665,(R (R Z1075 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1154 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3742⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2488,Z3918⟩,⟨Z630,(R (R Z1629 u16 16) u31 31),(R u126 Z2992 126),Z4011⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3495,Z4131⟩⟩,⟨⟨(R u1 Z205 1),(R Z1229 u87 87),(R u48 Z2236 48),Z3800⟩,⟨Z498,Z1413,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨(R Z666 u79 79),(R u98 Z1735 98),Z3111,Z4034⟩,⟨(R u18 Z972 18),Z2011,Z3559,(R u18 Z972 18)⟩⟩,⟨⟨Z275,Z1273,Z2283,Z3841⟩,⟨Z536,Z1438,Z2753,(R (R Z3963 u79 79) u87 87)⟩,⟨(R Z721 u94 94),Z1799,(R u63 Z3271 63),Z4058⟩,⟨Z1027,Z2086,Z3615,Z1027⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1322 82),(R u48 Z2342 48),Z3884⟩,⟨Z605,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1854 39),Z3372,(R Z4091 u115 115)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3683,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
