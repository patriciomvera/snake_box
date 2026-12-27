import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695688721) (lf 1117012018828214424) (lf 3359035)) (node (lf 6493974569610265067656) (lf 66524279136309) (lf 131407277777123) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 130307900154029) (lf 119859250413626)) (node (lf 12416524455) (lf 63228026216531) (lf 2039929) (lf 12416524455))) (node (node (lf 891803995215036551) (lf 32439284424723) (lf 122610245066955) (lf 3342661)) (node (lf 945853788618653843) (lf 1531963) (lf 62129454243881) (lf 3449251)) (node (lf 14899478682) (lf 58829979623499) (lf 13577380161132188991568) (lf 136353804124246)) (node (lf 96218878664843) (lf 1089990970819895442) (lf 15906611389) (lf 96218878664843))) (node (node (lf 11476787339) (lf 1482805) (lf 14832853149) (lf 3473755)) (node (lf 119309428072601) (lf 33539064438813) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 160532187676712) (lf 14027432139) (lf 1085498367650955440) (lf 160532187676712)) (node (lf 7315365933) (lf 48934106587207) (lf 3293443) (lf 7315365933))) (node (node (lf 3154239495) (lf 1499191) (lf 1585337443484827680) (lf 3424615)) (node (lf 12550643867) (lf 5839069255) (lf 1071986469458690250) (lf 1277980)) (node (lf 100616656707719) (lf 1712209) (lf 1099011914909499570) (lf 100616656707719)) (node (lf 1360112928808026126) (lf 5973401673) (lf 3260709) (lf 1360112928808026126)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 51133398212635) (lf 3506491)) (node (lf 7674638256168252833928) (lf 66524279119897) (lf 131407277777063) (lf 3539313)) (node (lf 121506572230805) (lf 15638012103) (lf 15906480301) (lf 136351925076026)) (node (lf 11879653513) (lf 12470512453668838203410) (lf 13872528070709319761976) (lf 11879653513))) (node (node (lf 92919001391241) (lf 100617462112403) (lf 999920078253867162) (lf 3457359)) (node (lf 99516071190675) (lf 1414163272302936090) (lf 13282160193960348811304) (lf 3359103)) (node (lf 1318945) (lf 129207314784459) (lf 132507192107241) (lf 133055537627226)) (node (lf 129204227498123) (lf 7852499029) (lf 15839494332) (lf 129204227498123))) (node (node (lf 13624500363) (lf 7852236853) (lf 14967070935) (lf 3375457)) (node (lf 972878685320454292) (lf 103916399599773) (lf 59930565173323) (lf 131951059927056)) (node (lf 12081004712) (lf 14832771277) (lf 63228563054643) (lf 12081004712)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3482023) (lf 15906218155))) (node (node (lf 96216999387271) (lf 1396146674501828646) (lf 194621209395299) (lf 3309929)) (node (lf 120409073885339) (lf 6912794631) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 127005338427527) (lf 663569) (lf 66528306159669) (lf 127005338427527)) (node (lf 97318524477583) (lf 8120901717) (lf 3359023) (lf 97318524477583)))) (node (node (node (lf 4764852231) (lf 797232803100295312) (lf 1558296054712582170) (lf 3326269)) (node (lf 5570256915) (lf 101717107875993) (lf 1071984270166999238) (lf 3506547)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 16175194287) (lf 1917034)) (node (lf 15637749897) (lf 133604958691475) (lf 136904835801273) (lf 15637749897))) (node (node (lf 1138699) (lf 102816619585683) (lf 6241869909) (lf 3408215)) (node (lf 954862087519248530) (lf 103916399583387) (lf 132506789404873) (lf 3473791)) (node (lf 2214797329) (lf 119860459298954) (lf 132507192074417) (lf 133056342933606)) (node (lf 129205167022219) (lf 14295916693) (lf 1958111) (lf 129205167022219))) (node (node (lf 95118293049483) (lf 16443154611) (lf 6241853473) (lf 3514795)) (node (lf 1269787) (lf 12684992669) (lf 1630362445917274154) (lf 1245208)) (node (lf 30239724199943) (lf 14832738445) (lf 1666395090623021106) (lf 30239724199943)) (node (lf 12684992653) (lf 999917878962176198) (lf 3162391) (lf 12684992653))) (node (node (lf 783705509597364358) (lf 101717107957927) (lf 16242262243) (lf 3441003)) (node (lf 14698111115) (lf 127008023044231) (lf 62129722712109) (lf 1425454)) (node (lf 1035927981128999046) (lf 7583965201) (lf 136905641320661) (lf 1035927981128999046)) (node (lf 792729753094504590) (lf 119311441764505) (lf 3506479) (lf 792729753094504590)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 122610379350171) (lf 3195205)) (node (lf 14161191059) (lf 136901614182553) (lf 1071984270166769830) (lf 3342709)) (node (lf 14966595727) (lf 8560262142083443769480) (lf 1080995317913796782) (lf 119861129461846)) (node (lf 32438747488267) (lf 133605361344659) (lf 136904768684216) (lf 32438747488267))) (node (node (lf 5033385995) (lf 837769598330101906) (lf 12839352759550854397980) (lf 3539287)) (node (lf 10256632912558071889926) (lf 103366643761306) (lf 128108608430249) (lf 85771570872336)) (node (lf 10805780625) (lf 7315497035) (lf 1085498367919587536) (lf 10805780625)) (node (lf 1053944579064422538) (lf 16443482325) (lf 1056881) (lf 1053944579064422538))) (node (node (lf 918828892453707914) (lf 12685058197) (lf 1585337443753328720) (lf 3309923)) (node (lf 50031738707987) (lf 1745097) (lf 130307900334251) (lf 131951596797976)) (node (lf 10846928735012546469894) (lf 183623811153990) (lf 133605898215603) (lf 10846928735012546469894)) (node (lf 26941189349391) (lf 122060287959238) (lf 3244321) (lf 26941189349391))) (node (node (lf 97317584773263) (lf 12349530278) (lf 1612345848116297798) (lf 3178861)) (node (lf 8043618171440365453450) (lf 1646665) (lf 132507057873101) (lf 126456051843126)) (node (lf 3825606697) (lf 1728595) (lf 16712114389) (lf 3825606697)) (node (lf 1071952929991475342) (lf 136903762026649) (lf 3424567) (lf 1071952929991475342))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 1794139) (lf 3391803)) (node (lf 7674638247921714299016) (lf 31339772715033) (lf 128108608643271) (lf 3457393)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 16175177933) (lf 126456320278586)) (node (lf 11342766217) (lf 50033618214931) (lf 13872528070710125199448) (lf 11342766217))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 122610245066907) (lf 3359055)) (node (lf 15944596496403) (lf 33539064487979) (lf 66527500755017) (lf 3187075)) (node (lf 122056529363086) (lf 7181393995) (lf 13577380161132188991536) (lf 126458467762266)) (node (lf 129204361732267) (lf 1744981) (lf 16376496348) (lf 129204361732267))) (node (node (lf 13624270987) (lf 4094074931) (lf 14832803997) (lf 3490139)) (node (lf 119309428007049) (lf 1423171020843745308) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 1417385) (lf 14832738507) (lf 1085497268139327664) (lf 1417385)) (node (lf 11879686315) (lf 48934106587159) (lf 3326211) (lf 11879686315))) (node (node (lf 9731956875) (lf 31339772796967) (lf 1859683) (lf 3457383)) (node (lf 14698127515) (lf 6912811079) (lf 1071986469458690218) (lf 117658213859356)) (node (lf 127005875314855) (lf 663629) (lf 133605831098546) (lf 127005875314855)) (node (lf 97318524510375) (lf 8120901719) (lf 3309861) (lf 97318524510375)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 50033349713947) (lf 3522875)) (node (lf 1812127763) (lf 66524279021593) (lf 128108608413863) (lf 3391859)) (node (lf 121508719730837) (lf 13490512009) (lf 1080994218401956012) (lf 1753174)) (node (lf 15637815465) (lf 133605092925651) (lf 136905641238745) (lf 15637815465))) (node (node (lf 110511187435657) (lf 133602945179827) (lf 999920078253801626) (lf 3490127)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 13282196222757367775272) (lf 3383707)) (node (lf 18143888220177) (lf 120410282221707) (lf 132507192107217) (lf 136354072559706)) (node (lf 102816082649227) (lf 14564368595) (lf 134156258083004) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 1827035) (lf 3440993)) (node (lf 972878684850651272) (lf 12685107373) (lf 59930564976683) (lf 136349106503696)) (node (lf 1368103) (lf 15906513101) (lf 1666395641519816786) (lf 1368103)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3514795) (lf 12685025453))) (node (node (lf 11745239183) (lf 1396146674501828630) (lf 133606435250403) (lf 3342697)) (node (lf 12550627475) (lf 56630687883271) (lf 1071985919098699946) (lf 131951865233436)) (node (lf 127005875298439) (lf 7583965201) (lf 1675403390463148084) (lf 127005875298439)) (node (lf 96218744414351) (lf 8120901705) (lf 3408175) (lf 96218744414351)))) (node (node (node (lf 2617434119) (lf 1080961229026328744) (lf 1558295504352788506) (lf 3350935)) (node (lf 5570453523) (lf 136901614297257) (lf 1071984270166999206) (lf 3539315)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 16040943847) (lf 1966192)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 136905574121688) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 133603213631667) (lf 6241869901) (lf 3424599)) (node (lf 47832447000599) (lf 102816351084699) (lf 132506789404841) (lf 3506559)) (node (lf 1297054836503805968) (lf 128656552321162) (lf 132507191877809) (lf 136354877866086)) (node (lf 837765199746654346) (lf 14832836821) (lf 1949918) (lf 837765199746654346))) (node (node (lf 95118293082253) (lf 12685090997) (lf 6241787937) (lf 3539297)) (node (lf 32437539397651) (lf 851282596235411612) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 56628540203047) (lf 15906480269) (lf 134706483716307) (lf 56628540203047)) (node (lf 15906349229) (lf 999917878962176198) (lf 3211543) (lf 15906349229))) (node (node (lf 26940249612303) (lf 101167352135846) (lf 1892455) (lf 3457387)) (node (lf 14698373275) (lf 126458200129735) (lf 1639370194860736556) (lf 136351119769646)) (node (lf 1384489) (lf 132505178579089) (lf 136905641320629) (lf 1384489)) (node (lf 1071953480082866342) (lf 136903762043081) (lf 3522863) (lf 1071953480082866342)))) (node (node (node (lf 11208351879) (lf 63225610018867) (lf 121510733439179) (lf 3227973)) (node (lf 12013756563) (lf 833265998702641304) (lf 1071983720075411622) (lf 3252619)) (node (lf 14966546575) (lf 1663051) (lf 1974385) (lf 126458199326806)) (node (lf 58827831894059) (lf 1089990970954121427) (lf 1121530463204868280) (lf 58827831894059))) (node (node (lf 11476770955) (lf 1089973376620331187) (lf 14832853205) (lf 3359067)) (node (lf 1253401) (lf 102816283967642) (lf 136905372803273) (lf 100065222246416)) (node (lf 88521156264080) (lf 6241787981) (lf 1085498367919587504) (lf 88521156264080)) (node (lf 1417261) (lf 14832803989) (lf 3162371) (lf 1417261))) (node (node (lf 1171471) (lf 16443220149) (lf 1585317652275527712) (lf 3342691)) (node (lf 50031738707979) (lf 1745101) (lf 130307900137643) (lf 136349643374616)) (node (lf 100617059377319) (lf 183623811153934) (lf 134156727894226) (lf 100617059377319)) (node (lf 1360113478899417126) (lf 122060220809414) (lf 3326241) (lf 1360113478899417126))) (node (node (lf 114909770817679) (lf 12282380454) (lf 1612345848116297766) (lf 3244397)) (node (lf 1286173) (lf 5436416071) (lf 132507057873069) (lf 128655075131446)) (node (lf 7046832169) (lf 50033618231379) (lf 16712114357) (lf 7046832169)) (node (lf 1450033) (lf 136903761928345) (lf 3473719) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 51133398278219) (lf 3440955)) (node (lf 7674638256168252850316) (lf 66524279136297) (lf 128108608643239) (lf 3482023)) (node (lf 103914654638235) (lf 14027399367) (lf 16175177901) (lf 128655343566906)) (node (lf 15637749927) (lf 63227757748243) (lf 13872528070710125199416) (lf 15637749927))) (node (node (lf 92918464454791) (lf 63225610002451) (lf 120410684874907) (lf 3408207)) (node (lf 29139004497941) (lf 1414163272303001642) (lf 66528037642313) (lf 3219847)) (node (lf 14899478670) (lf 6107521035) (lf 13577380161132188794928) (lf 128657491050586)) (node (lf 102815948431499) (lf 7852433491) (lf 16376496316) (lf 102815948431499))) (node (node (lf 11476885643) (lf 7852171315) (lf 14832738461) (lf 3244381)) (node (lf 828750302635262088) (lf 103916399665309) (lf 1117024664621220008) (lf 126453501706256)) (node (lf 1482921) (lf 15906480331) (lf 1990771) (lf 1482921)) (node (lf 12684992683) (lf 48934106488855) (lf 3350935) (lf 12684992683))) (node (node (lf 96216999387275) (lf 31339772796951) (lf 63229100089443) (lf 3506535)) (node (lf 102814874558611) (lf 6912925767) (lf 8781713157805590528170) (lf 119857237147676)) (node (lf 100617059360903) (lf 663625) (lf 2007157) (lf 100617059360903)) (node (lf 97318524510351) (lf 5973401625) (lf 3326245) (lf 97318524510351)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 1558296054712647754) (lf 3277117)) (node (lf 5570224147) (lf 101717107974297) (lf 131407143526599) (lf 3424627)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 16175194347) (lf 1785946)) (node (lf 12416524425) (lf 133605361361107) (lf 136905641238713) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 999919527894007962) (lf 3162451)) (node (lf 117110136316053) (lf 103916399648939) (lf 13282196226605859799080) (lf 3408255)) (node (lf 2214830105) (lf 129207314768011) (lf 132507192107185) (lf 128658296356966)) (node (lf 129205167055019) (lf 14832804051) (lf 134156258083004) (lf 129205167055019))) (node (node (lf 15944059559947) (lf 12685058227) (lf 1827031) (lf 3473761)) (node (lf 972878685320454280) (lf 12685107357) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 30239724216359) (lf 14027432077) (lf 1666395641519816754) (lf 30239724216359)) (node (lf 11879686285) (lf 1540278906820018198) (lf 3547567) (lf 11879686285))) (node (node (lf 11745222795) (lf 1396146674501730326) (lf 15705358563) (lf 3359083)) (node (lf 14698111123) (lf 127008023060679) (lf 1941613) (lf 133051376877596)) (node (lf 819750800968704134) (lf 7583965261) (lf 1675405039931916340) (lf 819750800968704134)) (node (lf 131403384971431) (lf 8120901657) (lf 3440943) (lf 131403384971431)))) (node (node (node (lf 9597689991) (lf 1080961228892078224) (lf 122610379350227) (lf 3547567)) (node (lf 10403094675) (lf 136901614297241) (lf 8781695141208057757862) (lf 3277173)) (node (lf 10805797007) (lf 14564270217) (lf 16040943791) (lf 1982578)) (node (lf 1400875) (lf 120410953375891) (lf 136905574121656) (lf 1400875))) (node (node (lf 5033287691) (lf 133602945163411) (lf 6241869853) (lf 3473751)) (node (lf 47832446984211) (lf 103366643826858) (lf 136904835915977) (lf 3539327)) (node (lf 10805813401) (lf 1679437) (lf 132507057856689) (lf 136355146301546)) (node (lf 1053937981860438154) (lf 16443449557) (lf 8658034801) (lf 1053937981860438154))) (node (node (lf 112711552868493) (lf 12416622741) (lf 8657772625) (lf 3162467)) (node (lf 32437539397643) (lf 178126521466952) (lf 131407546245323) (lf 126454038577176)) (node (lf 56628003266567) (lf 5436432399) (lf 134706483716275) (lf 56628003266567)) (node (lf 8707709976289488486540) (lf 122060287959250) (lf 3522845) (lf 8707709976289488486540))) (node (node (lf 44533509398543) (lf 101167352135846) (lf 57731273252903) (lf 3506539)) (node (lf 120409073868947) (lf 117661167575174) (lf 1639371844329504812) (lf 1490998)) (node (lf 3825541159) (lf 132505178546321) (lf 16443662549) (lf 3825541159)) (node (lf 1071953480082866318) (lf 119311441666201) (lf 3359031) (lf 1071953480082866318)))) (node (node (node (lf 13355835527) (lf 63225878454323) (lf 121510733439131) (lf 3260741)) (node (lf 14161240211) (lf 1116994424628740264) (lf 1908841) (lf 3375481)) (node (lf 10738679950) (lf 6107537483) (lf 62129722695729) (lf 128657222615126)) (node (lf 58827026554891) (lf 981902380739747986) (lf 16443613405) (lf 58827026554891))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 14832853197) (lf 3391835)) (node (lf 31338296188951) (lf 1548349) (lf 136905372803241) (lf 102264245534736)) (node (lf 368681) (lf 7315529805) (lf 8892402629997261095088) (lf 368681)) (node (lf 4094042157) (lf 16443416725) (lf 3187075) (lf 4094042157))) (node (node (lf 3154255887) (lf 16443154581) (lf 1585337443753328672) (lf 3359079)) (node (lf 10537361555) (lf 14228750536) (lf 131407411962027) (lf 100066027552796)) (node (lf 96218610196615) (lf 183623811121166) (lf 134156727894194) (lf 96218610196615)) (node (lf 1360113478899417102) (lf 1777753) (lf 3178789) (lf 1360113478899417102))) (node (node (lf 97317584773257) (lf 1515577) (lf 1612345848116068390) (lf 3342701)) (node (lf 33537319477275) (lf 5973286983) (lf 15906726093) (lf 1523770)) (node (lf 7046897705) (lf 63228026200147) (lf 16443416757) (lf 7046897705)) (node (lf 62125695688749) (lf 1117012018962530504) (lf 3506487) (lf 62125695688749))))) (node (node (node (node (lf 1204363) (lf 97318524493969) (lf 51133398278171) (lf 3473723)) (node (lf 7674638256168252850312) (lf 66524279136281) (lf 131407277777095) (lf 3506545)) (node (lf 121506840682651) (lf 14564270279) (lf 132507057627309) (lf 133053390143546)) (node (lf 12416589993) (lf 63228026183699) (lf 13872528070710125068344) (lf 12416589993))) (node (node (lf 92919001325703) (lf 102816619602099) (lf 999920078253867210) (lf 3440975)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 66528037642281) (lf 3416479)) (node (lf 14899429518) (lf 58829979607051) (lf 13577380161131920359472) (lf 131956025983066)) (node (lf 129205167038635) (lf 6241853525) (lf 16376365244) (lf 129205167038635))) (node (node (lf 13624369291) (lf 7852204085) (lf 995415378645057692) (lf 3318163)) (node (lf 972865490711117960) (lf 12685107381) (lf 1925227) (lf 128652524994576)) (node (lf 1482925) (lf 13758980237) (lf 64329148424243) (lf 1482925)) (node (lf 11611234445) (lf 1540279456911474758) (lf 3449251) (lf 11611234445))) (node (node (lf 9731956871) (lf 30239992635415) (lf 194621209362531) (lf 3211625)) (node (lf 102814874558603) (lf 5839052807) (lf 1071986469458493610) (lf 126454307012636)) (node (lf 127005875364007) (lf 925777) (lf 66528306159701) (lf 127005875364007)) (node (lf 131403519221931) (lf 66526426882073) (lf 3326247) (lf 131403519221931)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 1558296054712647706) (lf 3309885)) (node (lf 3422773267) (lf 136901614297269) (lf 131407143297191) (lf 3473779)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 16175194343) (lf 1884262)) (node (lf 15637881001) (lf 120410819158163) (lf 136905641107641) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 1810525) (lf 3359063)) (node (lf 954862087250813074) (lf 103916399648923) (lf 136905372803303) (lf 3441023)) (node (lf 2214830097) (lf 128657491853515) (lf 132507192074449) (lf 131956831289446)) (node (lf 129204361715851) (lf 16443416787) (lf 3129472) (lf 129204361715851))) (node (node (lf 24740957921293) (lf 12148170901) (lf 6241853521) (lf 3490145)) (node (lf 7969822190145161560200) (lf 12685058205) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 56628003282983) (lf 15906611405) (lf 1666395641519685682) (lf 56628003282983)) (node (lf 15906250925) (lf 122610110882003) (lf 3383707) (lf 15906250925))) (node (node (lf 11745222791) (lf 1396146124410372118) (lf 16242229475) (lf 3391851)) (node (lf 12550627467) (lf 118210990497927) (lf 62129722712141) (lf 136349911810076)) (node (lf 1035923583082487942) (lf 7583965257) (lf 16712114419) (lf 1035923583082487942)) (node (lf 131403384971407) (lf 136903762043093) (lf 3457327) (lf 131403384971407)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 122610379350219) (lf 3178821)) (node (lf 12013707411) (lf 136901614280857) (lf 1044962122311188646) (lf 3309941)) (node (lf 14966595739) (lf 15638012041) (lf 16040911023) (lf 2031736)) (node (lf 58827026571307) (lf 133605092909203) (lf 136905573990584) (lf 58827026571307))) (node (node (lf 2885902347) (lf 133603213598867) (lf 6241820701) (lf 3490135)) (node (lf 47832446984199) (lf 103366643826842) (lf 136904835915945) (lf 83572547584016)) (node (lf 10805813393) (lf 6241755211) (lf 132506789224625) (lf 136355548954736)) (node (lf 1053944578930204810) (lf 14564368533) (lf 1056889) (lf 1053944578930204810))) (node (node (lf 112711552966797) (lf 16443187381) (lf 5973352481) (lf 3228003)) (node (lf 50031738724379) (lf 1679561) (lf 131407546245291) (lf 128653061865496)) (node (lf 56628540137479) (lf 5033746447) (lf 134706483585203) (lf 56628540137479)) (node (lf 1433647) (lf 118761685926086) (lf 3178785) (lf 1433647))) (node (node (lf 88520417992841) (lf 12349530290) (lf 56631493189671) (lf 3539307)) (node (lf 120409073868939) (lf 126457260597382) (lf 16175177963) (lf 119858981978166)) (node (lf 7046766631) (lf 114912656949392) (lf 16443662517) (lf 7046766631)) (node (lf 1071953480082833550) (lf 136903762043033) (lf 3408183) (lf 1071953480082833550)))) (node (node (node (lf 13356032135) (lf 63225475784723) (lf 121510733373595) (lf 3293509)) (node (lf 14161436819) (lf 1116994424494424216) (lf 66528037642343) (lf 3424633)) (node (lf 122056529363086) (lf 7181279307) (lf 62129722499121) (lf 131955757547606)) (node (lf 102816082665643) (lf 1089988771796639890) (lf 16443482301) (lf 102816082665643))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 121510733389981) (lf 3440987)) (node (lf 88520954912905) (lf 33539064504349) (lf 136904835670185) (lf 1179664)) (node (lf 434217) (lf 7315628109) (lf 1085498367919390896) (lf 434217)) (node (lf 7315267629) (lf 1761367) (lf 3195139) (lf 7315267629))) (node (node (lf 3154239499) (lf 9002857885867424759956) (lf 1585337443753263136) (lf 3408231)) (node (lf 10537361547) (lf 1630279) (lf 131407411765419) (lf 102265050841116)) (node (lf 127005338443943) (lf 183623408467982) (lf 134156727763122) (lf 127005338443943)) (node (lf 1360113478899384334) (lf 5973401685) (lf 3227941) (lf 1360113478899384334))) (node (node (lf 114909770817673) (lf 31339772813337) (lf 1612345298024710182) (lf 3285391)) (node (lf 51131384569883) (lf 7047028807) (lf 15906726061) (lf 117660227125306)) (node (lf 11879653543) (lf 63227623530515) (lf 1117027414004367540) (lf 11879653543)) (node (lf 62125695688745) (lf 977398781112287384) (lf 3522871) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bc239cc39307a1 0x1cf635f873b8402 0xb7239fc36706b1 0x1aac32e4741861a) (w 0x1d0e350869e8cbb 0xb723a2c46b0921 0x1aac2f443f587ea 0x1a7c350864a8bd3)) (q (w 0x1a7e2c3864b88c2 0x16ba3a3c49f0b05 0x19222e7c5cf0d52 0x1aac35447498d56) (w 0x1d362d786490e97 0x1aac300474f88c2 0x187c32385e28c03 0x198a3a8c2d50282))) (q (q (w 0x1d4e23f86638b92 0x1d5613d818104ed 0x16bc3a5c74b0d39 0x9da3acc7470eaf) (w 0xd043a0475b84fa 0x1d7e35586808ebb 0x1a6c33d47618d52 0x1d8e16a84f30c36)) (q (w 0x76a3b2c1ad03f1 0x59413c476782a6 0x1dae2a984e08ed3 0x1baa3b6c2330569) (w 0x16ba3b7c727086a 0x173435a47718d66 0x66c0ee47738b5e 0x1dde11b80088eeb)))) (q (q (q (w 0x1de6182830d07b1 0x13ec0fa804309cd 0xf623bdc1a3040a 0x8e23bec5b3091e) (w 0x7242d2477f8496 0x13dc29c4781838a 0x1e160b384928f07 0x157a3c3c3f70b31)) (q (w 0xb3437e47898ade 0x1e3625d85928f17 0x18a23c7c6510c9d 0x194431546298d0a) (w 0x17e23c8c5f10c57 0x1aac31d45f98b8e 0x18223c9c6490c77 0x1a9c30147958b96))) (q (q (w 0x1e563ca86428c07 0x3743cbc0df0011 0x1abe35785ae8f33 0xfd23b9c7730bfd) (w 0x59c0f943f187e2 0x1e6e2e485ee87eb 0x17f22fac6ab0be9 0x1a8431945cb8b96)) (q (w 0x18be355862e8bfb 0x18ce29385cd0d11 0x16bc2f786850d61 0x17ca344c1df0bdf) (w 0x17f4313479d8b9a 0x1e860b3827a8f3f 0x19223d1c43d05b9 0xa5413b47a58c5e))))) (q (q (q (q (w 0x1ea630b82d48f4f 0x17160a085c50bc9 0x4822f2c06d0245 0x15bc2cb47ab81d6) (w 0x1ebe02082ba8f5b 0x49a2f4c5e90c91 0xe541ea47b181e6 0x1ed607580088f67)) (q (w 0x6b40f947b781de 0x1eee03681268f73 0x6b427347bd81de 0x1f062b7855c8f7f) (w 0x4823e1c46b09c5 0x1aac31147c581da 0x18f23e4c6490f8f 0x1f2e318863d8d4e))) (q (q (w 0x198423e47cd881e 0x1f462b785928f9f 0x14fa2e3c5c70f9d 0x16dc38b47cf8a06) (w 0x57c25984988fa7 0x59c28b84988fab 0x1f660b381f88faf 0x1cc639883810e45)) (q (w 0x1f6e38683810e29 0x2c23eec49f08f9 0x42604a83bb0212 0x442127c24f0161) (w 0x130a3efc44505a2 0x1f8629f853b061e 0x9da359c6510d65 0xc4c2a047e38462)))) (q (q (q (w 0x172434147e5861a 0x11c27384708b93 0x7140e984e68d07 0x19b6355866c8fcf) (w 0x482355c6a10d19 0x51c14e47e9826a 0xd0c19947eb8286 0x8423f6c429085a)) (q (w 0x94c15b47ef830e 0x1a8c2dd47f18496 0x50400085dd0fe7 0x1fde0cb819d0feb) (w 0x1a2a3fcc3ed0b0d 0x66c0f047fb8d4e 0x1ffe0a5847e8ffb 0x197e34586a70cbd))) (q (q (w 0x2c2400c55108fe 0xc540164803876e 0x16f42dd8000900b 0x16f60e181b68b77) (w 0x1bca403c6a70bd5 0x10a2379c7090336 0x1734305480981e6 0x182e14387f88b9b)) (q (w 0x13aa3fcc15308fd 0xdda405c045008e 0x203629d853f061e 0x203e020804309d5) (w 0x20461b882010a4d 0x188a409c4f709c5 0x15942d146238ebe 0x159415e85a68ebf)))))) (q (q (q (q (q (w 0x205e27b85a2902b 0x109c3d1c43b0f45 0x206e12885a69033 0x1d7a345c8070d15) (w 0x107415c475f89da 0x10bc2b285a6900f 0x19ce3428672903b 0x168a342c4d30c0e)) (q (w 0x7d240fc5a904b6 0x7d2410c1c50396 0x96c2bf482382fe 0xa9a412c5a90b46) (w 0x66c26848278446 0x19be353866e9053 0x13b42d446a78bee 0x1a3435086709057))) (q (q (w 0x20b62a584cd0d1b 0x14e2417c5cd0549 0x3cc15d48318962 0x20d60a982689067) (w 0x18b241bc3b90b51 0x12742c4462d8d46 0x20ee2a087129073 0x198241ec2870e2d)) (q (w 0x7c1ed46618d42 0x20fe1d982dc8d43 0x852420c0ed024d 0x62c2614843828e) (w 0xb4a422c5390a7e 0x85c13d48478396 0x212e0a1829e9093 0x1c42426c19b0df9)))) (q (q (q (w 0x164a427c70f08ca 0x92c14d48518aca 0x165c0c784c090a7 0x19cc26848558b26) (w 0x17ce31985f290af 0x9dc319c18102dd 0x26c42dc27b10b3 0x1fcc30b485d8242)) (q (w 0x11b230bc2d50002 0x1fd23f9c5170a2a 0x48a10cc2190442 0x8cc13d485f80c6) (w 0x218e24e859490c3 0x16a2432c2330575 0xed42d14867857a 0x21ae18382f490d3))) (q (q (w 0x1a1a436c37108c1 0xe4c1ea46878ca2 0x10f4194842a90df 0x21ce1f883d890e3) (w 0x10a443ac3b90ab5 0xfcc2c94877871a 0x63c2cb4879897e 0xd44041487b8b26)) (q (w 0x144c3e1487d8692 0x10b41a184288f87 0x2206119856290ff 0x161a441c22904ed) (w 0x11723a5c5af0e96 0x18f435648858e9a 0x22262d7840d110f 0xc9618e83250c2d))))) (q (q (q (q (w 0x222e18783050931 0xcca446c1d30b45 0x11e2148427008e 0x15fa447c1d30291) (w 0x160a448c2510aae 0x1502449c49d0aca 0x1e942304895895e 0xdec30b47a58796)) (q (w 0x12742a048978706 0x240d081489133 0x22760b4815f1137 0x227e128825b0569) (w 0x127c1f6864b0b11 0x21400a802e8c97 0x208c0fc402f8112 0x103c3c9845c9047))) (q (q (w 0x152c32886908f27 0x13f427048a18c86 0x229609c81249147 0x1572327c6870c9d) (w 0x1dcc13546878466 0x229e09c811c8ee7 0x172c31b48a980c6 0x22ae1b385208b97)) (q (w 0x2192456c4351109 0xd9423048af8362 0x16bc35986369163 0x22ce17283cb0d67) (w 0x6ca356c6ad0b5d 0xa4413c48b58392 0x188631082d4916f 0x48245cc46309d5)))) (q (q (q (w 0x1d2422c48bb8252 0x194431b46a98d52 0x1d260d887768c6f 0xaac45ec5cd0d69) (w 0x18542ff48bf8b5e 0x2cc14387728bff 0x1d863b085ae9183 0x1662461c18704f1)) (q (w 0x12dc24988c58302 0x23260b18492918f 0x232e2b9822b0ab9 0xbd230dc61b05a9) (w 0x23362488493003e 0x164a467c64908b1 0x15bc2ad48d1895e 0x23562b785a291a7))) (q (q (w 0x157a46bc1850981 0xb5246cc5730456 0x6fc3b1461f8c3e 0x11fc0bb84ac8ec7) (w 0x1aa42d7417788f2 0x236e28685b28d53 0xe0c46ec37b0649 0x190e328864291bf)) (q (w 0x16ba328c0f70859 0x143442248bd917a 0x1384024833091c3 0x22f415348e389c6) (w 0x23963a6845e917b 0x221e2d78887081d 0x1cfa473c2e506b1 0xd0c2d448e985ca))))))) (q (q (q (q (q (q (w 0x23b6257853891d7 0x16c4090803f0249 0x23c616f835c91df 0x1d1a127c097049d) (w 0x15c3ef47478b6a 0x182e2db860a80af 0x21b23bdc5110ef5 0x16dc32547df8b72)) (q (w 0x17062e080008c97 0x22e1c5c30001 0x17740a040018b7e 0x17762ef81408b7f) (w 0x5022efc5e10281 0x186416a41418bc6 0xb5630e82d48bc3 0x16ba2f1c6b50b5d))) (q (q (w 0x18542ea45af8d62 0x185635186548bab 0x22e8c6a30ba1 0x1a942f040018d4a) (w 0x186634d86568bc3 0x186a2eec69b0bb9 0x19fc2ef461b8d36 0xb5633f82d48bbf)) (q (w 0x187a2e0c6470b81 0x184c2ed461d8c8e 0x179e30985e68bb7 0x170a308c6130c21) (w 0xebc44845c38c26 0x187e02286828c27 0x9ea323c32311cd 0xd3c29f46558036)))) (q (q (q (w 0x19fe02281b48caf 0x216a319c63304f5 0x7140da4683800a 0x27434dc2bb056e) (w 0x1e7c1af46a3800e 0x1ac628188448d4b 0x158a35ac3ad10e9 0x16ca422c55d075e)) (q (w 0x74c285486d8a1e 0x38415b48758b4e 0x239e31e86ac9123 0xe72479c4630999) (w 0x118c2b148f5813e 0x23e602081b491ef 0x23ee10b83790abd 0x23da47ec00501f1))) (q (q (w 0x104a47bc21706f2 0x8d413b48ff81a2 0x240e17880089203 0xf6a482c5650ab5) (w 0x1aac3134907872e 0x190c33249098a96 0xc8c1728479081a 0x243605983c89217)) (q (w 0x9da487c01b0011 0xb841924911842e 0x1874334491385ce 0x19ae2e1866a922b) (w 0x18d248bc4f711c5 0x11941e384cd0ce6 0x24661c0832305ca 0x10aa48dc0670249))))) (q (q (q (q (w 0x3b4004491d81e6 0x168a490c0f1123f 0x248e2bc887590ea 0xf52492c5790b45) (w 0x13ec29d492786f2 0x1a0e04f86829253 0x18fa495c25b0b51 0x2284206492d8d56)) (q (w 0x24be00e83da9143 0x23ca498c34309c1 0xc8c44448f389da 0x24ce22685b29113) (w 0x12a249ac3670d51 0x5f63a5858302fa 0xde449bc44d07a9 0x110c22282dc9273))) (q (q (w 0x19f249ec5a91277 0x58c45b467d8b8a 0x21a61d98868916f 0x83c49fc20d0291) (w 0x250e22683d89283 0xbb428784b10921 0x251e12882b6928b 0x250a4a4c4630a99)) (q (w 0xc1429c494b85be 0xc3c29d494d8612 0x144c3a2494f8a7e 0xf2c006835e8e8b) (w 0x11ac270495185ce 0x15aa4aac51312a7 0x156a123c589048e 0x58c24c49578716)))) (q (q (q (w 0x255e2ba895692b3 0x1572123c2470b05 0x2576115895b8aee 0xd624afc44b008d) (w 0x170a4b0c33b066e 0xd741ac8035001a 0xf2c0468388801b 0x112c4364389878e)) (q (w 0x25961a2833292c7 0x10e24b3c1cb0a75 0x10aa21cc61b0c8a 0x25a649086458896) (w 0x25ae27c832909c1 0x1d8a3c1c50d0f05 0x127c2908527067e 0xcfc19b84cc8ec7))) (q (q (w 0xcfe224886e866f 0xf62482c3791209 0x25341e9496d85da 0x25be28985b287a7) (w 0x124a4b8c32d0855 0x205a4b9c49b0612 0x1dae28684f70ed6 0x11ac4a9834311c5)) (q (w 0x25d62aa85a492a7 0x8f24bbc2f107b1 0xaec4bcc2b9049a 0xc34189878292f7) (w 0x143427b83d312fb 0x15dc117855c87a7 0x154e2a985a492ff 0x238a073c0e70571)))))) (q (q (q (q (q (w 0x26c13b45538aa6 0x260e17283c69303 0xe7c351c09f0d45 0x261e0d382b8930b) (w 0x10aa4c4c3790a9d 0x1c04e898b8666 0x1d2a4c6c047073e 0x12c4237498f8aca)) (q (w 0x13dc286878311c6 0x264611982748963 0xf624c9c1950549 0x265e004899585de) (w 0x4824ccc9150955 0x7c0b6499b826e 0x267e28185a2933b 0x2676249899d0921))) (q (q (w 0x9ec13c824b047d 0xf624d1c16b1343 0x165a4d2c2ed07e6 0x23c24d3c27d07ba) (w 0x23c609383d900b6 0xb724d4c4bb05b9 0x23324d5c3f307de 0xb724d6c491060e)) (q (w 0x1d024d7c3fb07f2 0x5223a0c3b30692 0x1f9c2d449b184a6 0xa3c2ca49b389fe) (w 0xca445149b58af6 0x13fc16585a89147 0x15ec16385a6936f 0x26ee22485b29373)))) (q (q (q (w 0x26f615c809b0479 0x144c23749bf856a 0x1abc355854a9383 0x271624e84909387) (w 0x11f24e3c23104f5 0x122c1eb49c9893a 0x16642cb8279075e 0xa3c2cb49cb852a)) (q (w 0xb1411382b6939b 0x13fc16885a8939f 0x274e226896e93a3 0x16624eac2930291) (w 0x61c2cc49d78526 0x143425e853b13b3 0xb440a449db89ee 0x14242d449dd859e))) (q (q (w 0x27860b1827893bf 0x34408e49e38526 0xc924f3c05b13cb 0xb9c17089e9816a) (w 0x27b61c0898293d7 0x27b24f7c0d10241 0xd8429f49f18d66 0x27362b989cc93e7)) (q (w 0x158a4fac8c71339 0x1e8c46a49f78732 0x27ee106854293f3 0x74c2d349fd8a0e) (w 0xd3c1a2842693ff 0x280421e88d49403 0x280e1c984491356 0x165a502c34905b9))))) (q (q (q (q (w 0x8cc15b4a07852a 0x15cc117855e9413 0x283607982b89417 0x111a507c0530101) (w 0x15bc46a85a5059a 0x284e28285a49423 0x285616e850311a9 0x157250bc38d0f46)) (q (w 0x130247ac55b11ea 0x15e442a4a198316 0x12bc0b74a1b85b2 0xf944864a1d897a) (w 0x166414a89f4921b 0x248e49182dc93eb 0xb7250fc59d0b25 0xb2492c7a3124a))) (q (q (w 0x193c2924a218312 0x25f443483fc9447 0xb642234a2589ee 0x151e2a3826a944f) (w 0x20fa514c01b02d9 0x190c2084a2b8686 0x4a40924a2d8ee2 0x28c61cb83d4945f)) (q (w 0x16ea519c5710ab5 0x21a416e4a35811e 0xff24bec4f712fa 0xaea51bc2d705b6) (w 0x1d5c2c44a39846e 0x16c425789f48eaf 0x28f630e86969477 0x10a251fc3e308c1)))) (q (q (q (w 0xcc51a438f871e 0x29061d583a0946b 0x290e25b82990b31 0x142a522c4a102b1) (w 0x193c2934a4785b6 0x29261b887df0c9f 0xf1a525c3810791 0x1ddc15b4a4d8702)) (q (w 0x1e563ca82a8949f 0x169a528c57b0b2d 0x1d042c94a538af6 0x15dc2d24a558b46) (w 0x2966315867494af 0x11a52dc5cd0551 0x170434b4a5d8756 0x168c2c5853894bf))) (q (q (w 0x73c2d24a618a06 0xdc451187de94c7 0x299606b840e9447 0xaea533c0dd0011) (w 0x6c415d4a69835a 0x1f3e1b987ce94d7 0x29b615c824d0575 0x1e4a537c0e90571)) (q (w 0xeac2ad4793886a 0xb342d44a71876a 0x29d616682b894e7 0xae253bc06903ed) (w 0x11ac5384a79835a 0x121429b81f694f7 0x29f610281f48a6f 0x16b253fc3ab0739)))))))) (q (q (q (q (q (q (q (w 0xe043e64a818aca 0x16f40fc47cd949a 0xb3c2d345bd83ee 0x2a1610581f69507) (w 0x27b2543c15f0925 0xf1a352c2e50d4a 0xcc23e5c4130f96 0x2a2627584e3068a)) (q (w 0xada123ca3d048d 0x2540894a3d846e 0xc5c0174a8b821e 0x5c2017c0890322) (w 0x15cc2ae4a8d830a 0xc7c2684a8f845e 0x2a4e0af81f29523 0x2a5615c809b0569))) (q (q (w 0x10a254bc1cb0a7d 0x197c2a54a998f46 0x2a6e128823c8cbf 0x1f8254ec3b30851) (w 0x77254fc143040a 0x17cc0ef4aa18f3a 0x2a8e1a083768be7 0x2a6254eca9d05b9)) (q (w 0x2a961ed83d5060e 0x2812553ca4107b1 0x2aa6216842b075a 0x158c2ad82510471) (w 0x2ab614a813a9557 0xf54557c30705ed 0x9442b14ab187b6 0x158a559c3930ab6)))) (q (q (q (w 0x2ace1c98ab30472 0x2a7255ac1ab12f5 0x59c13c4a9d90fe 0x2ae6060813a956f) (w 0x5b255dc1c90a75 0x2af6248849b030a 0x138255fc3b10191 0x126245ac4eb116a)) (q (w 0x3c40914ac18626 0x2b1611f82769587 0x26840b781450302 0x5540a787f4958f) (w 0x16941a78446829f 0x15741578ac98b4e 0x2b36111854e9597 0x2b3e2b283dd0b25))) (q (q (w 0x76a568c7fb0a9d 0x88c1344ad38f3a 0x1a16232868495ab 0x2b5e189830907b1) (w 0x16a240dc24d1035 0x143445a4ad9838a 0xf5400e8aae95b7 0x6c4d04aaf87b6)) (q (w 0x184c2d24add958e 0x184e15c82b709ae 0x2b7e00d801d0935 0xf6c1ea82ed1539) (w 0x2b862c585a2953b 0x2b8e07184410855 0x19441cf83ad0855 0x20ae41584d08ca3))))) (q (q (q (q (w 0x124a572c3ad073d 0xd8444c4ae7895e 0x2ba60a588489133 0x1fd2245c48b02dd) (w 0x1532026c04d009e 0x15bc343404f88ca 0x2bb625d853895d7 0x93427482ad0471)) (q (w 0x13f42d185a50686 0x106c15684e895df 0x201a20dc5a30b4a 0x16c421548078b42) (w 0x10842d94af189d6 0xabc578442189aa 0x169a26ac8070b4e 0x135c15685b3082a))) (q (q (w 0x1dfc20d842109aa 0x26ac18988f50b2a 0x156c04f8aef05ba 0x106e538856f0aba) (w 0x52427f82cb0b49 0x165c43d877f0496 0x15742ad809f0836 0xd14275441b8ade)) (q (w 0xb941ae434589c6 0x13561b585268843 0x165226bc8350de1 0x13ec2714807830e) (w 0xd9c1ad48358a1a 0x22ae2dc88aa95df 0x178a2e3c5c70c4d 0x1bc0924627905e)))) (q (q (q (w 0x2bc63c78690905f 0x7d40f9803f121d 0x2bce21785a8921f 0x243a57ac0ef0571) (w 0x67c57bc2b9152a 0x10741d683a095f3 0x16941dc857e95f7 0x67c0a44afd8b52)) (q (w 0x2c060b2827a95ff 0x7ca581c06f0011 0x3ac0934b058a22 0x2c26191870c960f) (w 0x2c0a585c06d1605 0x2c1428881f70342 0xf8c3854b03840a 0x3040924b0d889a))) (q (q (w 0x2c462268937161f 0xada589c0ef0011 0xbd258ac2bb038a 0x11ac24d4b1792e6) (w 0x2c6e172870a9633 0x11ac2494b1d8e1e 0x2c6e2268b1a963f 0x157a590c2530569)) (q (w 0x6040f94b23813a 0x4e448d4b25830e 0x2ca616f849a964f 0xe72595c2cb137d) (w 0x20dc2bf4b2d875a 0xd3c288850a906f 0x1e042d385a5036a 0x27fe4ff85a2965f)))))) (q (q (q (q (q (w 0x16f2598c09b04f5 0x2a7a599c1f90346 0x138a54fc5050a22 0x14540d18b3589fe) (w 0x67c41082b8966f 0x125c28984709673 0x14542d94b3b8932 0x2c861258b20967b)) (q (w 0x2cfe0c3818103e1 0x7c00d8b0f07b1 0x3ac159800904f6 0x3e25a0c44d008a) (w 0x8fc09a8b110726 0x14580882f00de 0x16ca5a1c44d051a 0x143c3f24b458a2e))) (q (q (w 0x2d26125827a968f 0x2d2e1ea858f0ab5 0xd6a36fc4350dbd 0x145c5584b4d8f8e) (w 0x2d4627b853a969f 0x7cc037818102e1 0xc8c1ac4b5383ea 0x2d5e191835a96ab)) (q (w 0x2ac25acc0dd0241 0x11343d54b5b872e 0x2d7e164814896bb 0x11345b0c06f024d) (w 0x241ca87ec96c7 0x6ac22680f316c6 0x11340934b63835a 0x2d9e28a8a8896cb)))) (q (q (q (w 0xaea5b4c44d0f79 0x19c0044b6b813e 0x153a5b7c06316db 0x8f415b4af195e2) (w 0x2dce038812696e3 0x11b25b8c7f116e1 0xaea5bac50d0a1e 0x15bc2d24b77847a)) (q (w 0x21c1a6805896f3 0x200c06240818102 0x79c590434d819a 0x2dee1a7850a9007) (w 0x21a51bca370191 0x6240624b7d8052 0x2e06075811c96ff 0x2d9a5c1c0e10239))) (q (q (w 0x14543b24b67835a 0x2e162af87148ecb 0x169a51ecb231479 0x95c591c5a516f6) (w 0x107620e8b2c96f7 0x288e1f681311445 0x2e1e56f816903ed 0x81c0ae806903e1)) (q (w 0x28161dc8a049713 0x20d25c5c2cb0569 0xc4c46b48358346 0xdda5c6c5950b2e) (w 0x73c0f94b8f85b6 0x117a5c8c5b10392 0x1040db4b9386ce 0x50c5928b9583ee))))) (q (q (q (q (w 0x29ba5cbc1870302 0x24ac40b4a6f859a 0x143c418492b89ee 0x169450285a89063) (w 0x12bc287853a940b 0x1dc4315835a9733 0x143c2614b9b8646 0x1692261c53f0a86)) (q (w 0x1d3a5cec57b058e 0x13dc2d24b9f87ca 0x2e8e2bd85a29743 0xb725d2c3230821) (w 0x197c23c4ba786ea 0xf6400282f68cbf 0xc4c2624ba98742 0x133a5d5c591031e))) (q (q (w 0xc1c3a244cf8336 0x12dc2494bad8626 0x2a762248a9c975f 0x16b25d8c79103bd) (w 0x16ba2d6c93b05a2 0x28b23a9c4650ea6 0xf9436d4a2d81ae 0xfb436946db87c6)) (q (w 0x2cc659881208da7 0x9442ab809f047d 0x1b6c36987209767 0x1b6e12882748da7) (w 0x7ca390c5170fb1 0xf8c38b47d98082 0x1f663ec81f6976b 0x2ede0c5818503ed)))) (q (q (q (w 0x5225dcc7b7024d 0x10325ddc46d02be 0xb844cc4bbd889e 0x16601e80589333) (w 0x2efe16b82db07fd 0x1ce257dc09d15f5 0x14344b547398892 0x1efe28a87be92d7)) (q (w 0x2b8a476c50f11d9 0xdcc4fe4ae38896 0x1f5628787d493fb 0x1f12420c44b1081) (w 0x145c5494bc1889a 0x1f1622587c49527 0x2d3a5a8c50d16a1 0x16e45c94b4f8b62))) (q (q (w 0x268e00289a29727 0x21ca29bcb750a6d 0xb944cc4873889a 0x1d662da87589333) (w 0x272a49ac5b91269 0x16dc51149cb87de 0x23c622688f09447 0x2ad251ec2371479)) (q (w 0x11345dc4ab5800e 0x254e28989529773 0x2d0a258c2d70961 0x16d43b14b438006) (w 0x142e0e4850a8ec7 0xb941b4805d06b9 0x2f160b289a09787 0xdda5e3c44b0b65))))))) (q (q (q (q (q (q (w 0x2f262a0853b0696 0x11ea5e5c5110b65 0xc47e4bcd88ca 0x1ae25e7c12711fb) (w 0x7240db4bd186d2 0x11f25e9c1f30fb2 0xd041984bd585ca 0x1a9619186a497af)) (q (w 0x5ba5ecc09f1561 0xf625edc23f000a 0x15bc2ca4bdd85ee 0x2e362b78b8c97bf) (w 0x2c2c5f0c23504f5 0x8ac11a889a97c7 0x2f9609686e09137 0x13125f3c045121d))) (q (q (w 0x4824b9c49312e6 0x11408e4be99302 0x23d25f5c06d03ea 0x1240d94bed8d6a) (w 0x2ba5f7c4e309c2 0x145624bf1877a 0x2b1613c817f02de 0x2fce13c81650011)) (q (w 0x9da5fac25b0b29 0x2c5c24d4bf784a2 0x2fe61918412962f 0x9da5fdc32309a5) (w 0x256c38a4bfd8456 0x2ffe2268ab092b7 0x14ea600c4d90a75 0x14142d44c038a0a)))) (q (q (q (w 0x141441b8a12980b 0x125e24e8496980f 0x1612604c2270291 0x2940264585893e) (w 0x13608181010146 0x600085d30171 0x1444051c20b03e9 0xae41648c08814b)) (q (w 0x270427441018576 0x8cc13b410389ce 0x584604827689d3 0x27060a38b7a8ba7) (w 0xf541ed8307107d 0x2bf4523857e96f7 0x6c13c4a479646 0xc3c18685989817))) (q (q (w 0x303e0e784e2981b 0x9dc13c81631811 0x304e0b18b169823 0xada60ac28f13a9) (w 0x18ac1af4c17858e 0x165a60dc7711833 0x1a8c2af4c1d8536 0x30862d88b86983f)) (q (w 0xa44611c15b04f1 0x309e0cf8a94984b 0x1194267868d0a99 0x76a614c2230d1b) (w 0x1bfa345c54d0d16 0x1c1c38187010d4a 0x1a9c13446a58e0a 0x88c2328153099e))))) (q (q (q (q (w 0x1c1e287899c8d4f 0x12b419c83a51229 0x15442a682ff02f6 0x76c23d847f09a6) (w 0x1e6c232819b0d4e 0x1fec2fd86730cc6 0x54c11182690bee 0x17de2868812895b)) (q (w 0x1f622fdc4af0e0d 0x7ca353c00902e2 0x284a383c14b032a 0x16dc47249158b1a) (w 0x4bc09686b69857 0x30be2db874e985b 0xd6a618c1b703e9 0x178a3c8c1dd0f22))) (q (q (w 0x143c2494c3395a6 0x11241c98aa4986b 0xc141868738954b 0x2cd60d38b348e73) (w 0x9e261bc1a70ed9 0x88413745d38ba6 0x30ee2bd87d29873 0x1cb2566c3811599)) (q (w 0xd741ad82e50646 0x30fe39e8712987b 0x157a109c1870425 0x1f8c5f94c418466) (w 0x28e03580a29887 0x1042425c1471095 0x59c5c847958f2a 0x311e037811c988b)))) (q (q (q (w 0x22c2624c0e10241 0x5ac13c48b187d6 0x124c5db89729897 0xa1414085c4989b) (w 0x313e0a9847a8b8b 0x203c628c1af03e9 0x315656f8b1698a7 0x165262bc0df10bd)) (q (w 0x57c5d74c59895e 0x316e28a846b175f 0x47252dca5b0bc5 0x21141ce4c5d81ba) (w 0xda43604c5f8ac6 0x318e5ca8a9298c3 0x24ea632c30505e9 0x319e28285a9129e))) (q (q (w 0xc4618b83110a81 0x32406280171009 0x2a32634c25304b2 0x13f42364a8d8036) (w 0x10d45324c6b935e 0x31be1d2856c98db 0x31c614c84bd0b35 0x140c25e89af0b31)) (q (w 0x15944c44c738532 0x31d62b785a69313 0x16fa45ec2231179 0x2d445cb4c778582) (w 0x161263cc18f0a22 0x10d447245858b6a 0x1f941a782dc98f7 0x5341344c7d8a7e)))))) (q (q (q (q (q (w 0xfac22c4c7f850a 0x320e02d811c9903 0x77a313c19b0c4d 0x31bc2a84c859906) (w 0x11ac20d4c6f8a9a 0x13c627884ce990f 0x8e2644c7a30b4d 0x15d42d34c8b813e)) (q (w 0x148c18084aa991b 0x6f60de81c10a4a 0xb0c06a80d30b81 0x12ae0a085df0c1a) (w 0x148e27b850d0a7d 0x2db22efc3b318f9 0x2c5a306c11d1152 0x73c2734c7d88d6))) (q (q (w 0x141c4d44c8f8386 0x2e9a283c53f0a82 0x2e9e28389a986e6 0x139a648c19b0549) (w 0x324e29f894f1546 0x31e264ac2530b49 0x95c64a4c798412 0x325e2328550992b)) (q (w 0x286264cc94f1409 0x28663d68bdf0626 0x2f7c63a83131275 0xc4c2cb4c9b8f5a) (w 0x32764da857b0982 0x51c2bd824d1645 0x23260c788c8993f 0x20c2650c46b12b9)))) (q (q (q (w 0x19f427a4ca386ea 0x32962bd8b228cfb 0x212606888490555 0x166249ecca31279) (w 0x329e14a84b507f6 0x32a6356866f09a5 0xa4c6114cab88ca 0x32be24e8bde995b)) (q (w 0x20a24fbc23513ed 0x52c13c48298646 0x39e0d580e69963 0xae2659c36908bd) (w 0x139a65ac1d30392 0xb943fc45018a02 0x32e604e8a7e996f 0x2e6265dc5590835))) (q (q (w 0x1b2a65ec1d30396 0x32fe659845d07c6 0x28fe3778bd1147d 0x1b22660c3170059) (w 0x22e2364c36906ce 0x22e623f831b032a 0x1b42661c4b70931 0xc4c1ff4cc587ca)) (q (w 0x331e2cb85950766 0x332625e820f0a81 0x332e0cf820303e9 0x1b0a41ec83d0da1) (w 0x56c0fb4ccd86d2 0x230c0fb4ccf840e 0x1d1438a4cd182b6 0xa5c2cb4cd38e22))))) (q (q (q (q (w 0x15bc47a4cd58af6 0x336643d814899af 0x13f44d74cdb8ade 0x1a260a9868899bb) (w 0x293266fc17f1339 0xf8c4564ce185be 0xa44146814899c7 0x26f2673c27719cb)) (q (w 0x2a524dec1470392 0x15ec11e8007036a 0x1d4a4dec9bd1646 0x14ea674c15305ca) (w 0x33ae2d884bd041e 0x23d24c3c2cb130d 0x2f7c1fc84b718d6 0x8bc0a4829910f6))) (q (q (w 0x335411e4c6b8ade 0x6d42818007135e 0x26f665a82b9137a 0x1afc370836918f5) (w 0x26bc43d4ced8e1a 0x2b4e569865299df 0x112c09a812919d9 0x32642834ced8272)) (q (w 0xae450981c30af2 0x32662d882cb196a 0x13dc0a482c71379 0x26f664c8c6b18e6) (w 0xf741c08af108b5 0x16542cc87150aca 0x52414c84bd17be 0xefc10b89bd173a)))) (q (q (q (w 0x17a422d49bd9932 0x16640fd83dd03ba 0xa6463984bd0a76 0x305c15d8149032a) (w 0x17421a8c99137a 0x1afc370871306d2 0x4e437885b10b72 0x4a43868135022e)) (q (w 0xb2c60245e999da 0x2bc66398cea937b 0x28fa2f4c44b0bd1 0x1d363a68cbf086a) (w 0x1afc1f183690e9d 0x4a409c87d30e2e 0x207444245e98bd2 0x219a51fc74b103b))) (q (q (w 0x136c4b24867885e 0xa542e944db8092 0x30fc569846092cb 0xf741fd8bc90d92) (w 0x16c40bf81850b32 0x32fe0a582950de2 0x1b2461f8ad308bd 0x32d42d4842f1932)) (q (w 0xae40ca8cbf1812 0x1afa569c14b0de2 0x1e740ef8cb580ba 0x30fc2308653197f) (w 0xf741fd8bc90d92 0x5240bf81850b32 0x1bc42d88ad30596 0x2b4e0a58227052a))))))))) (q (q (q (q (q (q (q (q (w 0x28740bf8c730a75 0x1c4c64c89650292 0x2b4c11385b10b72 0x45c09c827704f2) (w 0x17a62f48129052a 0x4e43e9874d0e19 0x112c2f48129026a 0x2541de80b08bd3)) (q (w 0xd9c3278b928e9b 0x251e16289468c9f 0x17a622685e90e15 0x16624b2c44d0e15) (w 0x2442dd47ef8fde 0x17c1aa8411081a 0x3024673409180c2 0x54c5d8842086ab))) (q (q (w 0x1b8463d870c95a7 0x4a41b481350896 0x2b344968c6c9763 0x15942b787150702) (w 0x26bc66a8148925b 0x1694509834f18e6 0x171c5e14bc98b4e 0x1c3c58e849d02a6)) (q (w 0x2f0a2e3c8d10b26 0x3164324870f0f8e 0x171c1ee80c108b6 0x1b843868435125a) (w 0x1c4c1b481350896 0x1afc5d887d30b72 0x1bd438586f10252 0x171e09c85e90dfa)))) (q (q (q (w 0x3012496c19b117d 0x10c43a84bb185a2 0x2b862818ae08ea3 0x31b41ae83c108b5) (w 0x17c431e862b0f1e 0x2a8a602c4350bd6 0x13dc6494c73929e 0x66c3884c938b62)) (q (w 0x6540fd8c9319cf 0x17460281e103be 0x9e435f814b06d2 0x112c09c86e10e1a) (w 0x16e414a8713026a 0x171c37e8ced0fa6 0x17a437881290e16 0x10cc218861c8b8f))) (q (q (w 0x171e22685c68bd3 0x148a602c4af0b31 0x69c4df493f927e 0x3354675cc870292) (w 0xedc1274ced9486 0x305a127c0cd018a 0x522678c1491812 0x33d61638cf38596)) (q (w 0x93a67bc2510291 0x93e13b8279002e 0x24a62d8820d1251 0x26bc16e84bb0b31) (w 0x33ee25e859899f3 0x33267ec0ab0189 0x165c2bc82dd062e 0x33fe14a89af0b32))))) (q (q (q (q (w 0x277e168844513bd 0x1cd2680c18504f1 0xc17b46f38de6 0x30de1658c369a07) (w 0xf5a2f7c5ef03c1 0x2ecc0c280170916 0x9dc2cb8279019a 0x2de2245c2950f0e)) (q (w 0x122a3c3c4ff05a2 0x16c43e7448b87ee 0x341614682768f9f 0x11ac6094d07844e) (w 0x118c5944c138b62 0x63c0c084929653 0x26b451d4d098b62 0x343619186e89a17))) (q (q (w 0x16c42358adf0e91 0x31562d88c549a1f 0xad2544c5b11511 0x106c27f84d918d6) (w 0x337466a4c6b96f2 0x338424c4cdd973a 0xecc0634ce187ba 0x4240a48447004e)) (q (w 0x16942d384ff069e 0x3bc54480090aaa 0xae454a822f01c2 0x13645f64109856a) (w 0x2f0a5f6c5a50b4e 0x335466c4d118c56 0x2de427f84fd135e 0x5ac0044cd98ade)))) (q (q (q (w 0x263c2d34d1388da 0x32024c7c42f08a2 0xa6467d4c8186ca 0xa5c2b9859699f7) (w 0x2f560a98bd49a2b 0x16c45ea88990c8d 0x13dc1878a049a2f 0x32268ccb510a46)) (q (w 0x26bc67c8597077a 0x1e746424cf9852a 0x12dc2ca4c858bc6 0x15bc68ec2991a37) (w 0x348622085a89a3f 0x348e1f083650e9d 0x129c25284330ea1 0xe042a844a7926a))) (q (q (w 0x329c50247518446 0x8343654d2591da 0x138c0e28bee9a4f 0x27c3bf4d298b62) (w 0x1572695c55b0aba 0x111a696c55b1916 0x16a44a783b91276 0x23d2697c5b10b4a)) (q (w 0x165c2ca83f9090a 0x34ce1a282dc9a63 0x138269ac0db0b81 0x34a447188eb91d6) (w 0x12bc2d88d0a9a6f 0x40c15e89929a17 0x1664606875d140a 0x23aa3aeca550af2)))))) (q (q (q (q (q (w 0x522475c5b11a52 0x58c4da8993997a 0xa5413c84af1a4a 0x287449d824e9a4b) (w 0x3212127cbdf11aa 0xad247fc89711fe 0x13340ca84ed12ea 0x25d6231847109a6)) (q (w 0x5241a084b30f05 0x204c4aa88e3034e 0x11ac4bf85b109ee 0xb94232880092ab) (w 0x1cfc68b87129003 0x30cc315866303f6 0x54c19187710b5e 0xe041118800943b))) (q (q (w 0x2f241268d2c990b 0x1c543e9856f0f82 0x28742dc8713190a 0x1bd40a986fd0336) (w 0x1840ec88fe990b 0x191c1af836306ca 0x28743158643033a 0xc8c226870b0ee2)) (q (w 0x7660a9844b0e1a 0x18dc323845513d9 0x119465b86650c56 0x33d416d8cee88ab) (w 0x1c542b78bc911ea 0x1f4c2dc871308aa 0x2c742368c8503b2 0x113438586f50e1e)))) (q (q (q (w 0x766388844b0e1a 0x17c44b89e50825 0x13bc17382e100b6 0x1156191873f15de) (w 0x31fc2b481c10955 0x88c56684130c4e 0x17fc3b886430702 0x12ae35786ab0bc6)) (q (w 0xb0a47fc0d91a69 0xaac12181c1086a 0x184447f8a5b0822 0x12ac23386590cb6) (w 0x342c38b8b0d12a2 0x134c23184550e26 0x190c2e686731052 0x178c2d7862b0c6e))) (q (q (w 0x113438586f50ee2 0x11cc225870d0646 0x2f220e0c6f10336 0x15bc14b82991326) (w 0x12bc23884ab97be 0x1f4c2dc87131a16 0x27144554611889a 0x115639f845505be)) (q (w 0x1bc42d88d0b0e26 0x1c34191844d0e16 0x347c0a449c58896 0x11c45ce89750596) (w 0x271423184cd09da 0x112c38687110646 0x2af456f811c938b 0x293420982df01a2))))) (q (q (q (q (w 0x3324f2c5b10702 0x12cc24989ad0306 0x287622685b11a12 0x115619185b108a9) (w 0x23d42ad8a71157d 0x16242c1827d0aca 0x1c4c50e899d093a 0x16c44f2871508aa)) (q (w 0x18ac191870b0de2 0x1a043b886430c6e 0x112c38685cf0d3a 0x225a22acb0d089a) (w 0x3204444845906c6 0x1b841668974933b 0x134c0ce899d086a 0x2c344a8845508c6))) (q (q (w 0x19cc37e89c50e2e 0x18dc321878f0d02 0x173c2d781c10c56 0xc8c0ec86110ee2) (w 0x1c2c37885c70e22 0x706225870d089a 0x7664f88acf1599 0x76422ac41b0e29)) (q (w 0x32dc23186af0d56 0x16bc3318bd5093a 0x17c1af41d98dea 0x2dc32d85c3064a) (w 0xf2c234837b0706 0x2c3425189ed078e 0x32dc5ea81d90e2e 0x16bc31586370cc6)))) (q (q (q (w 0x131c38586f50ee2 0x1c342268b1d0e1e 0x16c469b41d98896 0xd8c1b288968c23) (w 0xd64206805f00c2 0x10408e497586be 0x139c3f381b3008a 0x18ac32189750636)) (q (w 0x336446a8665085e 0x1844231846f196e 0x1f4c2dc871309ee 0x171c2d886fd03b2) (w 0x704225870d0e16 0x1bd4387844d163a 0x2ef41ac41b38de2 0x2d44bac32503b3))) (q (q (w 0xf341f083df016e 0x18dc315838113e2 0x118c22a87710c86 0x1bd42d78663196e) (w 0x112c386844d0e16 0xd7c02f85c0933b 0x11a425188dd0cb2 0x32dc5ea8383016e)) (q (w 0x18dc33183c70796 0x27c43b885af0c56 0x1bd44ce8717161a 0x131c225870d0e16) (w 0x128e2268b1d0e1e 0xd0c0a48a6119f5 0x138447181a70682 0x13dc22585b11026))))))) (q (q (q (q (q (q (w 0x2f0c57886be8b83 0x1994165862b0292 0x118c2378cb718d6 0x16e466e87130b82) (w 0x1c3c0d984a30fa6 0x1c2c22586f50de2 0x27d20d9c1c1089a 0x13f445589af093a)) (q (w 0x1c4c2d8861109da 0x1d4438a44a39a16 0x18823a8c46308d6 0x129439d81330bb6) (w 0x149421a84310866 0xd9c49a88ab185e 0x184427684f70e26 0x176e38685cf0d02))) (q (q (w 0x1d442518717161a 0x173c35786810d56 0x1c2c37a80bb0dfa 0x128e225870d089a) (w 0x292c4f2843113d5 0x33ca39dc935149a 0x1cec1ee8ced118e 0x16c466e8c870e2a)) (q (w 0x112c386870b0dea 0x128c2268d0b0e26 0x1d463b886430c6e 0x12bc27b8a550f05) (w 0x169c3c586e09027 0x33d246ec42f086a 0x24d41ee8ced1486 0xa84409871311ba)))) (q (q (q (w 0x1c541c089c30aca 0x1c2c3a8846308d6 0x128c225870d089a 0x138418d89e48ea3) (w 0x16c44aa84f70e2a 0x112c386844d0e16 0x42468782b692ab 0x1b8407082cd1706)) (q (w 0x1cec49a8715086a 0x1c2c37a89550e26 0x2c34251844b0e1a 0x7040d987510e2e) (w 0x1dc432186370b8e 0x23742064109889a 0x2d42b28567064a 0x292c4e182e705c2))) (q (q (w 0x11ac38a8381149a 0x1c2c37a810908c6 0x128c150844b0e1a 0x6cc3a88717161a) (w 0x190c31b85c70382 0x2a8a084c44d0ee2 0x52c4948c8f1116 0x9f414c8ad50292)) (q (w 0x321c2d882230eba 0x13dc4768b99095e 0x5241658cea8947 0x33ec0bf8ce08e77) (w 0x18dc25186fd0e76 0x1a4c34885ff0b9a 0x118c2b28c3b0a96 0x13dc4098b990702))))) (q (q (q (q (w 0x1c4c38a8d0b095e 0x4243e985b9190e 0x1c2c38681c10366 0x1bd42d8844d0896) (w 0x6ce2d88b348213 0x14fc0e0c20d0d7d 0x128e2d8836106d2 0x27d239dc1b30c21)) (q (w 0x5223a8c5b1135a 0xfdc51d475d8366 0x12bc25548139a16 0x85c0a588008957) (w 0x1c3413b82790702 0x2006226844b0e16 0xc8c38584490e19 0x42414a88009117))) (q (q (w 0x34449686fc91bb 0x9dc08e82170466 0x306a4aac6f100b6 0x112c58d870d0646) (w 0x237438a8955133b 0x1c3c08485c7052a 0x27c438648dd8e22 0x11342258b0d0e16)) (q (w 0x1d2c48287ca9387 0x1c3408e832301a2 0x2c6c586827d0e16 0x16c4aa844d0896) (w 0x11b44e18715133a 0x237438b85c70212 0x16623e5c70f0e22 0x16bc1ee86631392)))) (q (q (q (w 0x1c3413c89f10296 0x11342258b1b0e16 0x1c543878109052a 0x2416225870c91bb) (w 0x1c5438783e313e2 0x237646e89650e2e 0x16bc3318caf08f9 0xa5458d82790296)) (q (w 0x78445c835e92ab 0x16bc3cd86290cc6 0x16c458d82790296 0x25564aa81089173) (w 0xf2c1e3808d0001 0x2c6c586870b0d66 0x2ec02f8061089a 0x1c4a000c71704c2))) (q (q (w 0x127424f86bf1252 0x1a7431485891786 0x5241f185cf0b5e 0x22e413e8291051a) (w 0x105c2d446b38e2e 0x16c42708d29082f 0x255400086b29173 0x42438787cb11ba)) (q (w 0x1c52000c9650de2 0x1f4c14a870f1002 0x23d2359c0010212 0xfec1fc855b142e) (w 0xa5435987ad0ade 0x16e438981090fa6 0x113423687110002 0x23ac68385c08d67)))))) (q (q (q (q (q (w 0x93c23745c189ee 0x9e467c82d70b82 0x1c4c35984f7052a 0x42400087d30b72) (w 0x1d7c2a740018b8e 0x1a04355842f1156 0x85c2e786af1112 0x1d441c0849d04ee)) (q (w 0x1c3408482950e16 0x440987130e2a 0x1f8c4ef80b0849f 0xb7466a80c91822) (w 0xa544e583f70916 0x11c412740b1994e 0x42400080b10e22 0x15bc698424f8b8e))) (q (q (w 0x171c0588279049e 0x112c08482950002 0x12ac2388812849f 0x412785b90e26) (w 0x184439d8c08849f 0x12ae21a86e08917 0x5243c7845913be 0x16644da869107ba)) (q (w 0x122c23184850aa2 0x13f4692871306ce 0x9dc10b870d19fe 0xe0414a827902c6) (w 0x42400085c70e16 0x122e38a870d049e 0x34c40d485711a65 0x232c58b80090292)))) (q (q (q (w 0x122c2358c131202 0xa546258ca70b62 0x171c08480010162 0x228c67f40b1849e) (w 0xa5413c41a98b62 0x26d44d981488917 0x58c67f84850652 0x16c43d181a90916)) (q (w 0x171c12780b1194e 0x3492058c1090002 0x2c42dc871309ee 0x2c60848001049e) (w 0x1ea20d4c50311d9 0xb8404580b90ba2 0x292c526841312a2 0x18f431484310866))) (q (q (w 0x1ab42d788890bfa 0x1c341c083230d5e 0x1f4c08482610176 0x2c438b870b07c6) (w 0x2e638887150896 0x1e7445f89e703c1 0x52c37e85e30336 0x9dc13c82170466)) (q (w 0x1bc43e981090b8e 0x2e638880b90162 0x16c428289671425 0x10bc446898e849f) (w 0x1c4c1b38935185e 0x15942c4849d049e 0x93e2e7874b0d3a 0x9f4148828d0292))))) (q (q (q (q (w 0x1c2c1f180b90917 0x2c438b87d30212 0x1c4c28284a28173 0x113405c44a386ce) (w 0x176c0d98c108173 0x9dc10b855108c6 0xe0424586af0d56 0x408480bb0e1a)) (q (w 0xf8c38a80b90fa6 0x112c05887170e16 0x22e430840b1889a 0x32840a481b309fe) (w 0x42405888b708d6 0x1542000c0b90002 0x2c61c086ab1222 0x62c05cc1c30291))) (q (q (w 0x122e0a98bcc8213 0x1d2a205c40b0aa1 0x96c2ae45c187c6 0x119426745c7849a) (w 0x51c2bb8b228ba3 0x184666385a68bb7 0x842359c2cf0af6 0x15dc69784b106ea)) (q (w 0x24ac2d284451276 0x1fc2258c14709ee 0x331c63a473b81c2 0xd9c3a747518ade) (w 0xd841b3883a8ebf 0xa3c52847cb8b62 0x1b3409886b89003 0x128c3a746b9985a)))) (q (q (q (w 0x436883e50292 0x1b36226870b03ae 0x1b341478a3f0e2d 0x75c00086d107ca) (w 0x277413e844d0e16 0x204e45686e08d9b 0x436883e50d9a 0x75c225870d0e16)) (q (w 0x15e405746cd889a 0x44e2d381131516 0x44e089842f0d51 0x52414f84a300a6) (w 0x4a4226870b07ca 0x4c435f812d0dc2 0x75c00086d10d9a 0x20a425887109077))) (q (q (w 0x16bc49a86730e26 0x1bf42d384ed085e 0x20ec39d8257192a 0x1c2c1f2844b0e1a) (w 0x1b3409686e1089a 0x27740eb80010da2 0x1b44366812d0dc2 0x1b42258c1d70002)) (q (w 0x1b36226870b173e 0x22142178bf70b4d 0xf9436684a30292 0x1b36226870b0da2) (w 0x50422c82e10bd1 0xa2432486370796 0x173c3b880bd0516 0x112c3868717049e)))))))) (q (q (q (q (q (q (q (w 0x6ec226870b07ca 0x14c08981490946 0x1c2c1f281490946 0x4b43708129089a) (w 0x1b4436681310d7e 0x2f441c84908227 0x2934525846305be 0x1c3c35786370162)) (q (w 0x1c5c4f887710d3a 0x2ff435987150b9e 0x1b3409686e10226 0xf94225870d0b62) (w 0x2c6226870b0da2 0x128c1688c7b0dc1 0x52416788128227 0x277437041138226))) (q (q (w 0x12c40588113025a 0x1b441f2844b0e1a 0x113438581d70002 0x173c4c788ce8163) (w 0x113438583e50e9e 0x50623587148227 0x1c3c25388c90ad2 0x1c4c292849f03fa)) (q (w 0x13b4414871116a2 0x11642c4842f0b46 0x1a0434e86730aca 0x173c2d7874b0c92) (w 0x1d3c09686e10f16 0x63c38b87cb0226 0x16c413e8293030e 0x1b441f2844b0e1a)))) (q (q (q (w 0x113438581d70002 0x34043e541138162 0xda438986bf041e 0x334c58e424f86ce) (w 0xf2c525882905be 0x1dc42d786370ce6 0x8c45f842898e16 0xa2e07082b7021a)) (q (w 0x26643a88a4d0e29 0xa2405e85870e2e 0x13dc38988ab093a 0x18dc33988290e22) (w 0xa2c37e87710b5e 0x169c2d4856509da 0x1a743408173028a 0x10c4219842f0252))) (q (q (w 0x1b84225870d08b2 0x173c3248461025a 0x93c226870b07ca 0x436880b10226) (w 0x127c387428983ae 0x205c13c871302c6 0x168c27688290e22 0x19cc2c485870aca)) (q (w 0x256458e428b8b5e 0xa2c05e83cb05be 0x1dc431b870b0b62 0x1c544f8870e817b) (w 0x2f438b8bdf13c2 0x1b84144878b1a02 0x118422c812d085e 0x93c2e786490d3a))))) (q (q (q (q (w 0x112c38680b10226 0x75c00086d107ca 0x1b52058c44d0e16 0x4b437540bd87ca) (w 0x3844e741138db2 0xa2653888f4849f 0x1eb453884bf07fd 0xea4123428b97be)) (q (w 0x1d641b7833b0e86 0x30bc44286af093e 0x143427b8bee86df 0xf6c00f8ab08947) (w 0xb6c20044a784f2 0x268400f8ac68963 0xda45a644bf8d06 0x298c59145698c92))) (q (q (w 0xf6c18384008b13 0x127c3ab45e987aa 0x1b36128823e8d67 0x1352380c6df0e01) (w 0x204239dc2010ec2 0x2f6c13c4751893e 0x29c062475984ee 0x20461008a488f97)) (q (w 0xc60580f9024d 0x129c13c839302de 0xf9438f416f9202 0x302c00446d98db2) (w 0x48409280df1027 0x18c56148399202 0x223662580089077 0x1c2451c0f11549)))) (q (q (q (w 0x22b60908125007e 0x30fa3a6c25d0e99 0x145c3c248b783ae 0x28e28880a28f0b) (w 0x317245cc2531381 0x16c466848cf826a 0x23ae09b8c5691bb 0x31a241dc44b1075)) (q (w 0x16d43a84911828a 0x24a60a38c068ea3 0x1a7a11bc237183d 0x4f40de469f8b6e) (w 0x6f609c860c827b 0x132306c1430d4d 0x16dc458404d8256 0x193e2dc864e8257))) (q (q (w 0x319a353c20d174d 0xda41ad48b185a2 0x25661b4842092ab 0x2e3a4b3c0430ca1) (w 0xb6c4c5498f85b2 0x262e3f6839f075a 0x2666497801d154d 0x1e4a4cec1c90291)) (q (w 0x239c636479381ae 0x2abc5e78ab0936b 0x270e06b86e89383 0x49401f8be91025) (w 0x1c4b348138242 0x271624e854292cf 0x188c21049c986c2 0x2fa444649cb8a4e)))))) (q (q (q (q (q (w 0x27761728722939f 0x10824f0c3cb1496 0x14543dc49e586d6 0x8c400447b982b6) (w 0x1bfe1f186fe93cf 0x138a188c3110059 0xabc21544e38a2a 0xa9c47d8a64855f)) (q (w 0x249a153c6010c76 0x2e540f948fb87ba 0x1cdc1f1871e924f 0x27ae21a872a8e3f) (w 0x27d616f814b0fb9 0xb7c2a88ae908fd 0x284e1ea83d906f2 0x1f6250ec05d0ee9))) (q (q (w 0xd9c2104a3b82b6 0x292609886be947f 0x2166119885910c1 0x492530c23110b5) (w 0x1eaa531c1291616 0x1eac5314aa78272 0x1ac4524abd8252 0x9ec04f89a0914b)) (q (w 0x317c2cf842a957f 0xaec23680490d0e 0x33c2457c8af056e 0x2bfa561c2b90596) (w 0x4ea567c2bb182e 0x8cc4574ae980d6 0x1edc0318126915f 0x127c40886bf0012)))) (q (q (q (w 0x1bc436883ed0e1e 0x1edc0904af194c2 0x2bc45a6c129161b 0x1f1c478870a95e3) (w 0x204434083dd07c6 0x4e435f83710ea2 0x1c3c24f87b70242 0x2b0c0d28cf086e3)) (q (w 0x2d341b886f0834b 0x1c457437195e2 0x10453a813a8f8f 0x2046093812100c6) (w 0x22457c9e7056d 0xdc43894a6194c2 0x1afc24f873a86e3 0x49c03186f10e1e))) (q (q (w 0x29d652486d08e77 0x4e436883ed0ebd 0x22ec090812700e2 0x13243b1473b8e76) (w 0x104c207844f0a42 0x14861f583e9093e 0x14843868393158d 0xf5416f837908f2)) (q (w 0xf741f1870b07b2 0x1a0432186610ebe 0x127c2e787710d5e 0x148606880070e1e) (w 0xf8c561c3d50e15 0x2743af8af187ba 0x28ba290c5210012 0x2d362908a2f807e))))) (q (q (q (q (w 0x1d5c13e81291025 0x2d34004809d15e2 0x1cec387849f0a42 0x10c093437186e2) (w 0x1c4a39dc42b0a43 0x2d363dd837186e2 0x1bf437089b50e19 0x3c43af8af106f2)) (q (w 0x26d65a680ef01be 0x8c4567815b138d 0x27d455f4acf8012 0x1c2c5188af107b2) (w 0x243af83dd07c6 0x27d638786af0cc2 0x2b3e4da8371159e 0x1c325a6c2310575))) (q (q (w 0x26d43da44ab8956 0x26d64da89f5159e 0x22ba4fac4410851 0x22ec4da4acf859a) (w 0x1c445fc870c9707 0x298e5318370971f 0x201606488050189 0x4940ad806b0d72)) (q (w 0x26c04a8b5904e6 0xf8c359827d14c6 0xdc44da8b830252 0x2745ac89c094c7) (w 0x247e3858009123e 0x2af448f8a630e1d 0x26d45c18a2f0252 0x2d921b8c71306e2)))) (q (q (q (w 0x23ec207491f80da 0x26d63b88643110a 0x31821b8c3710e2d 0x22141f186d3037a) (w 0x27c20dec0071856 0x1b9c37186ed07c6 0x4e440846ed886a 0x30bc1b486c30242)) (q (w 0x6f4376871907c6 0xef408841bd8f8e 0xadc128857f0076 0x10bc16685a70572) (w 0x6f43f486d3110a 0xeac5ee41bd8f8e 0x2abc128c3a105b2 0x1c5b2891f10b2))) (q (q (w 0x338c37041bd837a 0x8c434d43bd8e16 0x1f1e1c08c968aff 0x1c420dec1bd14c1) (w 0x247e38787150ea6 0x6f61b88bcb0379 0x29860de8007158d 0xdc2128c2511561)) (q (w 0x1fa436b4a6391b6 0x1eee3dd8a60957b 0x49c0318bc30d7d 0x1bc438587710c56) (w 0x254406c861694c3 0x85c45f8d230646 0x1c0c396819b18be 0x11b4018800714c2))))))) (q (q (q (q (q (q (w 0x10c43b886370c56 0x1c2c1f188850866 0x102441540318de2 0x66c31388bf057a) (w 0x85c388882b885e 0x19bc44286fd10b6 0x29860de86f10d5a 0x1c14444844f16a9)) (q (w 0x1ba2382c7710c56 0x31b44448abd957a 0x2af25c1c7710c86 0x1c146368b831056) (w 0xf641bc821705be 0xf741f68af110b6 0x1dc432187bb0062 0x6f437886ad0cde))) (q (q (w 0x1ac416e403194c2 0xdc45e58030837b 0x205c44987828063 0x30bc3a1842f06c2) (w 0xc2358c6af110a 0x82451d403194c6 0x1eee3418ab08e0b 0x49c038899b0779)) (q (w 0x1eec00443bd8062 0x158a018c031077a 0x241dec2350d06 0x17dc0e289289057) (w 0x2f2c1b848938946 0x1c42018c70d0062 0x7142514a3b91b6 0x1c3284a618bee)))) (q (q (q (w 0x22be50688af0092 0x284a3ffc7ff04f1 0x284e23286610d56 0x22439c2df10e5) (w 0x10a421586a30a42 0x1ac40188885085e 0x284c357452186e2 0x1c3c38a870b1476)) (q (w 0x1045b246b187ba 0x14841f186b09427 0x14861b88bcb06e2 0x2b1a358c09f04ed) (w 0x221421784290d06 0x2b1a55ec5210062 0xf8c38583dd0f66 0x2f2c0188521157a))) (q (q (w 0x1cec004452186e2 0xc429084290732 0xf8c437870a8e77 0x1cec217888507ba) (w 0x1c32018c0310a42 0x1e5c44282510dda 0x94438545218062 0x2602290c52107c6)) (q (w 0x18ce04d85110c66 0x26c2d9851110b5 0x148601883710a42 0xc4376c0f10011) (w 0x148401880ed0a42 0x1bf42e887148a43 0xb4a2e8c7110e1e 0x274589473b84a6))))) (q (q (q (q (w 0x11b429080311102 0x1c0449686e890df 0x317c380c21701be 0x10d4068846d0012) (w 0xf8c378870d110a 0x1d6c2e049818e16 0x26c04e85610aca 0x2f2c385846d1302)) (q (w 0x21bc290803106e2 0x20ac380885a8ac3 0x10d4378846d01a2 0x158401880d1136a) (w 0x2f2c43785210e1a 0x10bc213452186e2 0x2742b1456186f2 0x248429045c18136))) (q (q (w 0x22ec018ca630062 0x6f456b87828a43 0x217400447018a1a 0xc42908129145e) (w 0x14862328bfa8063 0x1d6e38a870d0e22 0xc61b88bcb0061 0x20ae370812f0d7d)) (q (w 0x2832437c0310e2d 0x53a457c8af1426 0x144d0414f843a 0x260600f83d8843b) (w 0x158a4ccc0051331 0xa7a4dac235072e 0x3dc3284a13967e 0x66c1544651800e)))) (q (q (q (w 0xe3e076838e945f 0xe54531c0430011 0x2ac4093842b072b 0x3dc2154abd9242) (w 0x241c004432b8656 0x3bc3d7490788e2 0x25c23d7cbb90466 0x214c2ae497181e2)) (q (w 0x26b2429c59710f6 0x20f437a4af1895e 0xcbe1a1832e9627 0xbdc59fc01d07b1) (w 0x1d5a17bcb6507b2 0x2c4c38b86d107da 0x2e560688ba49707 0x324426988f70819))) (q (q (w 0x18ec30083230336 0x2cfc03846018cda 0x117e2b4845e8cdb 0x23422b4c36900ba) (w 0x54c2f748f78ae6 0x195e1a486568bdf 0x23861a4834f11c1 0x195e1a18c8f0cad)) (q (w 0x224ebc4bd13ad 0x11344bb4b9f80c6 0x2d94083812492ef 0x2ee61b38726974f) (w 0x18f44448a650dd1 0x211c2d246e98d5a 0x190c6364bbd8a86 0x2f2615483790c12)))))) (q (q (q (q (q (w 0xbdc07c8d0307b1 0x1c34444871085ef 0xf541bc87d3085e 0x2f6e05380c6979f) (w 0x253a5e7c44d179d 0x111a5eec4f70a1a 0x254c235834f12ae 0x289e16b8a2692a7)) (q (w 0x289c1508a3105ed 0x1c4a5f7cbcf12a6 0x23941b083670e02 0x25bc22187d3085e) (w 0x1c0459f837097e3 0x1c062218ba70ef2 0x11345f78bf1179d 0x83c0678a74974f))) (q (q (w 0xb440a481870312 0x2f742a982cf0216 0x13dc28682dd07a6 0x33e22184450252) (w 0x54c5c1887308f9 0x1c5c38986f5093e 0x111459e86f10e1e 0x1f4c38086af0cc2)) (q (w 0x2fbc067893b12de 0x33e2268bcf174e 0x164c2d9848707b1 0x289c51882f70ade) (w 0x24ea085c0cf0542 0x15bc2c9810b15ae 0x16e438940cf819e 0x33e22680ce8217)))) (q (q (q (w 0x15dc2c18d270291 0x12cc241855b0aca 0x177c0de8539093a 0x6263a083b307ba) (w 0xf6c0c4850f1381 0x1164374836906f2 0x1dc42e7878f0d3a 0x111c1a787d307ba)) (q (w 0xa841d98a27085e 0x254c4704189819e 0x62438641bd944e 0x33c1d98447037a) (w 0x22241bc8b7a8313 0x1f4c17bc42f0e22 0x25f43868189088a 0x6260678189088a))) (q (q (w 0x10bc1e9c9350e25 0x1134067818907ba 0x12f45e5816e8313 0xe5c5de82390b22) (w 0x11b43e0855b049a 0x15bc56482a111da 0xecc223834f0692 0x19220b7c0cf0312)) (q (w 0xd9c38944878c02 0x177e08584590aa7 0x1032243c4870e21 0x156c1bc8a651a1a) (w 0x121c3788b4508da 0x5bc2ef86490c76 0xecc56482bd07ba 0x10bc06781890ade))))) (q (q (q (q (w 0x35c153416f889a 0x24ec0b7870c854f 0x5be067818907e6 0x9342af83cf11b5) (w 0x143425e87e70292 0x1b821e7c56f0f06 0xf3c2ef8649054e 0x1c3415e856f07ba)) (q (w 0x2b2422383490686 0x10bc0b7856f0766 0xfcc49d80cf0312 0x2162067c0cf0312) (w 0x220b7c8611302 0x54c35d41898f5e 0xc8c2b443cf8d8a 0x15a61178afe890f))) (q (q (w 0xada300c0e7149d 0x29da2b4c2b90ad2 0x121c35f46bb82d2 0xf7449c44878e22) (w 0x1c060b588608dd3 0x384439c44d0fd1 0x145c0af8cc29273 0xbc40b4849a9303)) (q (w 0x39400449c18a2e 0x2eba072c0e70c02 0x58c13a40e78a2e 0x49a300c233182a) (w 0x3845b04a3181c2 0x29963bb82ba949f 0x1efa53bc1ab0011 0xf523dfc34f0686)))) (q (q (q (w 0x31025c1c3ad0766 0x30725d3c3ad0772 0xeb41dc8a0b10f6 0x195e2868656975f) (w 0x2e925dec0cf0df9 0x10bc356863d13de 0x222447d888493df 0x27bc38848fb8e22)) (q (w 0x1f4c22688fa93df 0x1f4c4f748fb8e1a 0x23ec386844d0252 0x1742f948fb885e) (w 0x1c4c35f88b706d6 0x13cc30c867a8be7 0x172423d88ab08d2 0x192432681fd0cba))) (q (q (w 0x1c4c24f8b930c9e 0x1bc419a81bd02a6 0x10bc5c18b3d088e 0x1c5c38784c70a8a) (w 0x2c9c58641bd889a 0x4bc22686d10d7e 0x1bd40de8129025a 0x23ec4a98bbd0dc2)) (q (w 0x184c4978a30837b 0xae415b85b30e92 0x111417b82cd01c2 0x6f438687d3177a) (w 0x113452741bd889a 0x484574812685ef 0x17260c38a1889e7 0x2b2c42a83f709e5)))))))))) (q (q (q (q (q (w 0x2f2c5a2846d12ae 0x6f4513856f177a 0x24033813a89e7 0x2b2c09388110242) (w 0x16cc2b78b751706 0x2eba309c1bd177a 0x2dbc04146198766 0x5245ef8213031a)) (q (w 0x20445b640838902 0x4ec0418acb024e 0x15bc56482cb058e 0x1ae4243870c8427) (w 0x146437880830216 0x20c56581208107 0x8dc30985190426 0xb1c279842f0b66))) (q (q (w 0xd242b78ac90596 0x2ef430c844706a2 0x33cc5644083837a 0x6f42b78bbd1706) (w 0xfdc3d6887b052e 0x11340de856f0106 0x1ae432787128107 0x19c5324213916e)) (q (w 0x22443e8063022a 0x12740c88213022b 0x84e1a88349085e 0x1b4435f85d50099) (w 0x2c2ef86530dc2 0xaec06880ef0012 0x4ec5ae83dd02e6 0x1c3c2ff84d68017)))) (q (q (q (w 0x85c2ef86530dea 0x4541ee82bd0016 0x84c5ef827d031a 0x236c2d985c909ba) (w 0xd2459e86f1085e 0x21ec1fb844706a2 0x2b2416382cb0292 0x106c5de89531706)) (q (w 0x2e0de856f0106 0x13628684bd0a71 0x2005c44d0015 0x214c56b85b115ee) (w 0x12ec2c4850b08da 0xb344d58593096a 0x2c840a440838ade 0x20c20d84ff09b2))) (q (q (w 0x15bc2228c9b10f2 0x110c50882cd1276 0x2ef40de800b088a 0x13a45a0884a8017) (w 0x28243b68045036a 0x2f2c5ba86870b3e 0x1143b640838b66 0x1c040c441159412)) (q (w 0x220c4c00b177a 0x1a1c580859f022a 0x8cc0c4846d0a32 0x2c5de80830b66) (w 0x241c2468ab08107 0x140038397136a 0x113400585b30106 0x6c58784008107))))) (q (q (q (w 0x218442c816f04ee 0x254c22387bf0466 0x2ef40418ba7144e 0x38450440838016) (w 0x2c5de8083059a 0x18040a44083889a 0x2408a82c70596 0x15bc62083970e02)) (q (w 0x30dc60a827682df 0x2bac119816f08da 0x2e0058083177a 0x5246048b2104ed) (w 0x1740fa86f08107 0x1e3450a416f80b6 0x35c3ca41898ade 0x84e00d8170837b))) (q (q (w 0xe5e1918c3d0e39 0x1e42200c57911a1 0x2e6220dc3230336 0x59c45644878a06) (w 0x1302246c0051662 0x144453e44dd95ae 0x3a6074810089e7 0x3162080c1871845)) (w 0x76a285c28f0db6 0x143c44a417582ea 0xb13 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(5,133605495619799),(6,15090940898555117887506),(23,70427603630808318149271692),(24,74961887318280646809354361),(35,8634076146574324023500),(38,9187564045975697359017),(39,13651113095330943262770),(43,923333041904107668),(44,918845935957803149),(64,435806883542358030672054009992),(65,842273747176341672),(72,117580801518802893183246351),(81,132502896590993),(82,1085463728873414798),(88,122607828467759),(92,98967926169768),(94,1035911484024758359),(103,1094496220117393467),(114,8965964399368870273158),(115,1121523315976298665),(116,8080516178031825715357),(128,100617193644201),(129,1090000867967975594),(132,128105185681579),(133,1966209),(137,1080949682677350433),(138,1094478076094898315),(149,193522167259168),(158,911232676960712175905661231149),(160,129208120270962),(167,2332732137901572505995236178280458),(183,1071953479746068495),(186,11142090152090762821673),(187,891425031574052344718489616454),(190,7627077366491404415415201427030088),(196,9187573055922724602068),(210,842273746907775115),(212,1121528813870252237),(217,1058470172212813997),(222,27808651491857247890653213),(224,132503030833168),(236,104584406231583161454248006),(265,1035927981128999055),(268,17833685210871661313736710),(270,1089973376687325319),(283,9003105611335123452051),(291,7626502960197297506168624367894600),(295,102816619602077),(296,73148498588877949936746630),(324,9003105606939157668054),(325,75264598406561664846864536),(339,1022612225890252600466699935773),(343,67103500542403733152555187),(362,220457719136328),(379,968376735967191175),(392,72846562074686396581355654),(402,3357685765020355543046),(405,8191345281055344517259),(407,128657693294795),(411,1630361895557636173),(415,133605361385687),(418,1071985919098724522),(422,55617229250801190030164104),(426,842273747176325273),(439,38690090853206458142228512),(440,74962256289212361784475776),(452,846853145309220565352855535686),(455,999920078253891731),(458,8080642294216769265798),(459,827014676889547573699134709774),(478,8966153571994233585811),(487,8486322008206566809616),(489,16106881112),(504,119311441690777),(506,8781690611216795689130),(512,1121528813870317781),(517,111829881506892948152139803),(523,1062972122304438460),(525,32342123342433154566053902),(526,995413179554291858),(528,1504258906229702670),(540,3431499767861029175324),(554,1121525514999611506),(559,38689020788906350415585294),(579,1121528813870227632),(581,108203104088588605979025455),(582,8523395661787141660816),(587,1040455772025438313),(593,8892389113697733558444),(595,8486502191235264348343),(597,14631010397),(598,2434173912501107104681488659439663),(600,1117012018358452376),(607,73148498539327906729353390),(609,74962293209714411527602344),(615,13355929156955920621615),(618,13577380161131920097297),(619,11437765008663691845682),(621,15906463915),(622,8855486620552499224744),(625,1062978719843737770),(628,133603213639863),(632,109411956121223638827786285),(633,1085463729074946190),(640,8781708637711677890730),(643,75264524673627467636146349),(645,9187564043223428407462),(656,13355960682153648021546),(657,132506923434160),(667,72846377854976078946623630),(675,93696068076206599713513494),(681,1966161),(688,999919527356244051),(692,8965964399368870363290),(703,70729060353993773749002378),(706,13872496542763753201720),(708,1121528813870252208),(726,1099008064873668765),(727,3473536),(733,213856219643910),(734,71939720181062681064751242),(735,213308745809960),(736,133605830647955),(737,224851335921670),(738,1842038771873669164),(739,133605830926517),(740,9187573055373639557289),(741,2810167),(742,3547451),(743,3383424),(744,109416715953224384858914863),(745,842274297670369415),(749,1094506666551378101),(750,218256548134952),(752,216059672625224),(753,3539072),(754,999895335282360459),(755,3350823),(756,9150584977888942637208),(759,4722830383870988599310),(761,8855085744102650011686),(762,3383607),(763,132506923581610),(764,3449143),(765,75264524642109965081100456),(766,3449175),(767,3547447),(769,3416379),(773,1693419988129865753),(774,589328978649876424613101191302),(776,9187577544676797251736),(778,3187043),(779,3099395317538511470598),(781,218258695880776),(782,222656742391880),(783,8929296118144344219787),(784,224306009833544),(785,3023183),(787,4722848401019082522671),(788,3481935),(789,3514703),(790,3187027),(791,3383639),(793,72846599211377170953953414),(795,3514711),(797,3383643),(798,3416411),(801,3514715),(802,120960977551514),(803,12322906983029065572432),(805,36574175471417936736157721),(808,73148203427459771806474379),(810,100617260490887),(811,1085496717645291693),(815,35063091988392191936053318),(816,3449191),(817,3481959),(821,198463056855046),(822,67103352950421348783612042),(823,3416427),(825,3481963),(830,4132561606655254822952),(831,1053937981860438171),(833,1035943925054292115),(834,11621966739224950030378),(835,1099011914909311159),(836,4722830383871055749134),(837,287236849347309189185243791398),(838,287236849716500806075570077743),(845,8633918497494601515146),(847,4464634531778367258656),(848,999917328870465671),(849,1053958323832209555),(850,4908922549543368172693783256186894),(851,9187564047073665196177),(852,70374918914128),(853,3449203),(854,3408000),(855,3440768),(856,116010826260627),(857,4722911480553876947000),(858,133605831188693),(861,8781690607368437637255),(868,16107307089),(870,1103514962096447634),(873,136353804386393),(876,1080981568514555993),(879,837755298839748666),(884,14429134931),(886,120406926311558),(889,9150639005139001606187),(895,963872582959571002),(898,8892402600856377434251),(899,1071953480081825831),(911,1117024663345430617),(912,1040432130981970062),(920,8929260079443331440723),(924,1094495120404390089),(925,851282596570955932),(926,95667176218673),(927,183626025746502),(928,14832836817),(929,3449209),(930,1094503917638443206),(931,13872496542763753201752),(933,576527280542253112),(934,134700644655253),(935,70374650413088),(936,13577348635934461386769),(937,4722884455657577693222),(938,12282380457),(939,576527279736946744),(940,599232499111769452597506064552),(941,13356532709133030055978),(942,8670987650767372320936),(943,70376328200224),(944,3022976),(945,7464226349789387355817909219360840),(946,1058448728514674830),(947,11142297321521979711530),(948,101167352111239),(949,8966203116540420317386),(950,1094478076094898346),(951,1080983767806247005),(952,3506304),(953,576491542320398358),(954,11142315338119512449038),(955,1094477525801844870),(956,122060220801225),(957,1085496714558021771),(958,1040453574210543783),(959,837771247731761298),(960,16375980203),(961,132506923630800),(962,1044962122311065775),(963,1121529913650028701),(964,136905506832562),(965,12684861498),(967,3514721),(968,2951812344557387202574),(969,38688983931451399874019357),(971,86322065850502),(972,10537361542),(973,3481903),(974,3547439),(975,2810191),(976,127005875388591),(977,14832853192),(978,38688873246482259215908886),(979,136901480038553),(980,213310893555784),(981,122058341351571),(982,136905506881720),(983,8966085996559346000006),(984,122060489056398),(985,999919528296767635),(986,102814740201606),(987,12550627462),(988,8670811988390934077609),(989,69521425950584441463267462),(990,122058341474443),(992,136905506963634),(993,1094504467595583658),(994,14698152083),(995,111829881547431942942285874),(996,2892111),(997,6789122481387425915016),(998,34760011924706101771681818),(999,1085490119501545617),(1000,136905507012824),(1001,2031745),(1002,1085494517078286505),(1003,1044962120432017583),(1004,1071953480082833547),(1005,133055537406035),(1006,13208413754460270542886),(1007,1585329197147226129),(1008,74962293218737005958398120),(1009,102816686727315),(1010,1085498366644265136),(1011,1071985917487980717),(1012,122056328036505),(1013,136351858475181),(1014,8634076146023963771018),(1015,75264192533135705326846096),(1016,102816753819802),(1017,16040878255),(1018,1918659564040838266886),(1019,32340684347767820887670790),(1020,13208332681418425950255),(1021,3416435),(1022,11142315338119445266446),(1023,13208697519719702085702),(1024,136903694672053),(1025,8818385942080457679023),(1026,55616786528941771397922950),(1027,1121530463204548777),(1028,999920078253867195),(1029,1071985919098314891),(1030,8892402629995381784720),(1031,1071985919098216587),(1033,122058140213408),(1034,14764908605),(1035,134156593750236),(1036,999919527894008008),(1037,14765433011),(1038,846747106542288928),(1039,15839494325),(1040,1071960626908471438),(1041,1071952929991499918),(1042,1117025764334338260),(1043,11585073225236054728730),(1044,13355929156955450859567),(1045,10470162465),(1046,35063092006408789468790858),(1047,122057536045191),(1048,1085497268072218825),(1049,120409074057386),(1050,1085496717980590253),(1051,9150688575525389566132),(1052,8966117520107470323869),(1053,120407261847691),(1054,136349642858551),(1055,121510599164104),(1056,14698045582),(1057,1080963428250878096),(1058,133605831123122),(1059,851282596235452572),(1060,11585379528291274678314),(1061,136351858401432),(1062,102261762416683),(1063,128658296430691),(1064,136904768684149),(1067,1914089222441615402),(1069,1035928531555958918),(1070,69521425806464304645562502),(1071,999887088542425227),(1072,133603213631654),(1073,136905573728361),(1074,1094477526070542490),(1075,15838453821),(1076,15839469781),(1077,119311374540934),(1078,16175128798),(1079,9150621010532305518720),(1080,1058467972921270426),(1081,118208037339289),(1082,1099010266179010764),(1083,8966135555399117086874),(1084,1121530462063894697),(1085,136905573990569),(1087,999919527894032538),(1088,1094498968359362743),(1089,101167352160403),(1090,70374918914080),(1091,576511335945879578),(1092,576519582350270546),(1093,122602727850059),(1094,1040432681274458250),(1095,130304812941480),(1096,103366643826845),(1097,74962330125735402235445422),(1099,27506272503542194532073478),(1100,1085498363892015185),(1101,73448995856160252103032966),(1102,8523206506205483950226),(1103,134702725243050),(1104,35063091961364546388115530),(1105,133605361377419),(1106,122057535987857),(1107,84672664182926),(1108,84672664182923),(1109,202317723697256),(1111,4908892835656772393383698097070214),(1112,1085498363892572317),(1113,576517383058546710),(1114,71939757254709658328088714),(1115,131951059410991),(1116,131957100322997),(1117,14899429409),(1118,4722884429816101527578),(1119,576493191252230170),(1120,4722911466257004249113),(1121,100617193595046),(1122,1121523865060974759),(1123,9187550532427432263849),(1124,8781690634856899731625),(1125,1121529913046130869),(1126,8781695141208057888968),(1127,86321931640974),(1129,136905506963666),(1130,136905507045596),(1131,1080992019110232231),(1132,1121529911972389045),(1133,16175161566),(1134,1004403333962997902),(1135,3357699280217485934598),(1136,74962293205222907937661128),(1137,8781713157805590659276),(1138,70374918848544),(1139,2842752),(1140,1504264404861640778),(1141,122056327962763),(1142,1121528814205984976),(1143,16040329355),(1144,1504321037227212880),(1145,1630433372470599754),(1146,9003105606939157643476),(1147,9187573055923462799541),(1148,1053937981860438159),(1150,981886983818403975),(1151,1824007880823758854),(1152,133603012305043),(1153,1040449724778430602),(1154,1826906),(1156,1508769654561849426),(1157,264950604278852041718247383122),(1158,1540278906819895321),(1159,8781442908838840983698),(1160,6973684503214724161680),(1161,3357699280767241740306),(1162,9187564044323275612333),(1163,8892402629447102709964),(1164,34760602292582301121052759),(1165,122056529289351),(1166,999920078253801659),(1167,8929278100440655380518),(1168,14698111110),(1169,9187559541275551695048),(1170,1121526064285843656),(1171,71939720181063231424790694),(1172,1117025764669620397),(1173,132506923532469),(1174,4722848400468722704410),(1175,999917328870269063),(1176,8781713157805590683853),(1177,1949911),(1178,7584055384),(1179,14497276114),(1180,118210050629785),(1181,14832697501),(1182,8892393620046274076817),(1183,8892389103801726206097),(1184,132503232192657),(1185,14497276102),(1186,1085494518957662409),(1187,1103484725190959258),(1188,1666456664482406450),(1189,14497275975),(1190,1085498367919333575),(1191,1085498367919333552),(1192,12619077197077225750535),(1194,183623408033806),(1196,1504258906229186574),(1197,124256962101362),(1198,133605830877365),(1199,1053963273782313164),(1200,183624683593798),(1201,16175128795),(1202,1826902),(1203,599230082477750442390086344843),(1204,120960977551494),(1205,1085496717980950733),(1206,1040453574210543817),(1207,15772475614),(1208,1058467972988493963),(1209,74962256325246109491724454),(1210,57495885367837220009859228409597673478),(1211,127008090284167),(1212,73146911988722182323912850),(1213,8929066404872709161106),(1214,132506923507916),(1215,133605830910133),(1216,1121523314097250473),(1217,1540287703315832914),(1218,73148646126798443791212718),(1219,129205167038618),(1220,1666466566462398514),(1221,599233709365912283561411625098),(1222,599233709365916789913845137612),(1223,14295900304),(1224,1094477526137757862),(1225,9187564043223831052456),(1226,999917878962102407),(1227,8191327264457543008394),(1228,8929224050653896237191),(1229,122056328036497),(1230,130304208887976),(1231,134156593627341),(1232,1089973376687325330),(1233,1089998115900416135),(1234,1121523315708190921),(1235,136905572950073),(1236,132505379938449),(1237,136903762043084),(1238,8781695141208057913558),(1239,136903761952921),(1240,103916265373864),(1241,1071985918696046765),(1243,129207381745837),(1244,136903963140277),(1245,15973703895),(1246,132505916629165),(1247,8929070911221921120426),(1248,1040455773166362759),(1249,8633778846318163615771),(1250,1085497266528452713),(1251,102816619479187),(1252,1085497264380387409),(1253,316946806048848149575692058638),(1254,1121529912375042229),(1255,8523395662338441085066),(1256,129207381631133),(1257,15772475607),(1258,1121498024323219628),(1259,1121528812863414441),(1260,1121523865061040297),(1261,1121528814138753193),(1262,1035947767103152199),(1263,13758734493),(1264,103371644061172647422779414),(1265,136904701305001),(1266,12322934004626560786446),(1267,842273747645841542),(1268,225331384385906642157557702662),(1269,1117012562409136157),(1270,12618090917005437370455),(1272,4722884453457749278807),(1273,1085498367919128657),(1274,999919527893639322),(1275,1094498968963309715),(1276,1121529913717514440),(1277,8892393620597372199057),(1278,1085495067303846033),(1279,16376365229),(1280,1067475172176052429),(1281,1121529912576647383),(1282,129756399468732),(1283,1121530462130856089),(1284,1094478076094898330),(1285,1121529911972421813),(1286,120409141239978),(1287,53199119357155448965939336),(1289,74960226922158432969752718),(1290,9187573055922724569288),(1291,9187573055922657452232),(1293,1121528264047395029),(1294,11142315338119512449041),(1295,1121526614914212056),(1296,900817241917956230),(1297,4464621031972453687313),(1298,1117025214511390934),(1299,121510666248348),(1300,819750800968704143),(1301,121510599155912),(1302,4722780864068108902429),(1303,11585037196439035699226),(1305,1121529913046376658),(1306,1751928294405693446),(1307,74961296945909645939253396),(1308,1094477525197996179),(1309,16175054954),(1310,1099011912359174291),(1311,1504264404861640718),(1312,1089990971155439762),(1313,1121523315305160857),(1314,727942899128487870845396770822),(1315,74962330121231250302075052),(1316,9663946777),(1317,12618090910408166268950),(1318,12618090910408166268998),(1320,136903694680245),(1321,136903963148469),(1322,1121530463473434833),(1323,133606502006965),(1324,2974031),(1325,576493741612023834),(1326,70730351792736862870347980),(1327,205060126621702),(1328,8892389113697934983342),(1329,111610229284998),(1331,86322065784966),(1332,1058448728716075162),(1333,1058448728715903115),(1334,102816485294234),(1335,120409073991837),(1336,133605831155925),(1337,129757137559709),(1338,10201727009),(1339,842269349062525062),(1340,1058449279075868826),(1341,1094503917571219669),(1343,981904030141407378),(1344,129757137567861),(1345,134155184021661),(1346,8892402596457726746766),(1347,8781695141208057569449),(1348,8670987650769452613770),(1349,8117414157133615882380),(1350,1049465169229701263),(1351,1121529913046163637),(1352,1630362445917298730),(1353,1040428282691272873),(1354,103366643761299),(1355,8892402629995650326701),(1356,999919527893991578),(1357,1103514961828012178),(1358,1040451924875952282),(1359,1117025214175502509),(1360,1950085030084952078),(1361,114912589840528),(1362,133605361377434),(1363,999901931882307729),(1364,8191340771957957787802),(1365,8966135548799832473746),(1366,9187311815254539993232),(1367,1035949974516023439),(1369,73450582456316567458594962),(1370,8929066404873044705419),(1371,127005942538415),(1372,977382834770772112),(1373,8892402627794479456427),(1374,8486502193984647651462),(1375,1089987120784138406),(1376,8781690629910171271334),(1377,122060287918166),(1378,599232499111769452597506089134),(1379,73148498426729119146459270),(1380,1098998170074448028),(1381,604188189753717385469403299995),(1382,111829918476942290041921591),(1383,6899906528621179781254),(1384,1878064824006098994),(1385,31133049948863736691679246),(1386,11437499272096421175334),(1387,128108004565193),(1388,129757137445035),(1389,72846451619420630209118346),(1390,73148498426729119146459279),(1391,1071983720074961031),(1392,9187564044325423358157),(1393,14698496157),(1394,1089992620221554834),(1395,9187564047074940698790),(1397,1121529913046163639),(1398,9187564047075276095689),(1399,183626025746446),(1400,75264524673637914204905686),(1401,15839232093),(1402,103366643761291),(1404,8781496958631842013357),(1405,133055739748507),(1406,1117025764334076084),(1407,842272098110234792),(1408,100617260753031),(1409,1085463729074913426),(1410,1085464278964977830),(1411,122058341245070),(1412,14630608971),(1413,11745247375),(1414,122058341351558),(1416,968389381021966478),(1417,136351656902713),(1418,102816283992218),(1419,8781690634858845749382),(1420,8966189605742276296870),(1421,14966120519),(1422,15436791879),(1423,8966189605742343676070),(1424,102816753819818),(1425,1099010266178748588),(1426,1071958427885191337),(1427,122056059527303),(1428,1071983716048068679),(1429,8929066404873380405418),(1430,995415378779332754),(1431,9003087596936681054346),(1432,999899733731573907),(1433,71937949244090909535092874),(1434,1071985919098577069),(1435,129207784300717),(1436,8781492448434943377550),(1437,1089998668676251814),(1438,15772401839),(1439,999917878961627271),(1441,532370438769445160685260710023),(1442,15503966383),(1443,1085494518353567920),(1444,101717107974310),(1445,75264598406566064974086329),(1446,842273747041992851),(1447,1076478522535829638),(1448,132506923630768),(1449,71939572602610340723024042),(1450,1504261105521393734),(1451,1504261105521393678),(1452,122056529387667),(1453,8966153569797357592710),(1454,118210050654355),(1455,851283145991192733),(1456,122057535996039),(1457,986406528444915883),(1458,14429667470),(1459,8670987648018593210506),(1460,118210050777227),(1461,950362337122140307),(1463,9799082127),(1464,73146948904731627220058258),(1465,8191138079734263529606),(1466,16175194339),(1467,73146911988722732079726738),(1468,136905507045564),(1469,999920627741245644),(1470,62870636635070971071570062),(1471,6789199049178630791316),(1472,102815075819662),(1474,134154512908402),(1475,8781690634856295686279),(1476,788223404620783751),(1477,102816283992234),(1478,9187573055373639614631),(1479,1558374128561045530),(1480,1067475718978773158),(1481,193521630543904),(1482,1558330690402746459),(1483,8781704123665549222057),(1484,1121528814205984944),(1485,576519582283071502),(1486,136905036882101),(1487,80274080784518),(1488,134156593750204),(1489,136905037152437),(1490,1558304301117038618),(1492,4908912643605202259445476209877192),(1493,131957033476281),(1494,1094503917571219657),(1496,132505916514461),(1497,134704335896755),(1498,16643727447),(1499,1071984816164249742),(1500,131956025802833),(1501,8634098642579275219111),(1503,119311374590104),(1504,120410952958099),(1505,1504258906229432337),(1506,8929061901823173083271),(1507,1949915),(1508,63774194562341520158203930),(1509,16175055023),(1510,13208386729564038815782),(1512,85771571306524),(1513,71939831077705953421156518),(1514,13208337187767973240879),(1515,119860794843274),(1516,8486502191233183670406),(1517,7969714102104837218440),(1518,132506923376816),(1519,136905507012792),(1520,133602945056915),(1521,1094475326510383247),(1522,10469253145),(1523,8781442908837834277003),(1524,999900284628238483),(1525,1071953480082784395),(1526,73753441172577976061493419),(1529,828762948495360138),(1530,1121523863249158325),(1533,1630361895557619754),(1535,126458267320454),(1536,72846562340433964538658987),(1537,1085498367650693293),(1538,1121528813870317752),(1540,842273747646120104),(1541,101167351849095),(1542,136903225057464),(1543,8781708649254872260778),(1544,1040434330609311916),(1546,136901614297260),(1547,102816485359770),(1548,235850210787342),(1549,70373710807054),(1552,8523413698176957669511),(1553,101167352111273),(1554,100617059377305),(1555,846779546028318867),(1556,287236849716500806075570118703),(1557,66526628151328),(1559,66526359715872),(1560,589330187723269991831885168778),(1561,576487143736950822),(1562,1085495069049110694),(1563,1094503914618151085),(1564,11437247068317056942099),(1565,16443154561),(1569,842274297670393994),(1570,8744797145060078903469),(1571,96218006110343),(1572,122058341351581),(1573,127005942538375),(1574,614090803816416128956676489358),(1575,13208337187768711438383),(1576,8781708621766947094667),(1577,8781708649254805168267),(1578,8523413698179507732623),(1580,1121530463808970936),(1581,9187573052624927580329),(1583,8966135553199758000274),(1585,4827792911429812183138106617438374),(1586,117661771554950),(1590,1558295504352665629),(1591,112443752355270242096021554),(1592,9187577559522083152025),(1593,72846562344924918171697296),(1594,136905506914492),(1595,14314948153214964662301),(1596,1085469777194246313),(1597,576510785451458589),(1598,73451025250240728497700998),(1599,11437526291494759424041),(1601,10738679823),(1603,1121529913650503862),(1604,134155117068476),(1605,950361788171845811),(1606,133605428469948),(1607,1071985917487882413),(1608,11585037196439035723823),(1609,8892389112047794995344),(1610,15839207605),(1612,9187564038825650266266),(1614,75264487744095128357609640),(1615,1121528264315543731),(1616,1094503917570941109),(1617,1085497268072161425),(1618,9187559541273404022956),(1620,576519582752784426),(1621,4722884455657577725994),(1622,136901480013993),(1624,12349530151),(1625,1585337443752869905),(1626,9664061455),(1627,13208332681419566800943),(1628,981904030141407387),(1629,9187573052623585460403),(1630,1121528813870096557),(1631,1950137806710235174),(1632,1049431081818857606),(1634,10201276503),(1635,9187577548526832779416),(1636,9187564047073396727953),(1637,8781492448434943303822),(1638,119856431841361),(1639,8781474434036165386382),(1643,9187573047676253159636),(1645,1121529912375017644),(1647,589329584920792334981152489639),(1650,101717107900569),(1651,128646820257835),(1652,38689869460746877603864623),(1657,103916399657128),(1658,12685107368),(1659,134702188298408),(1661,1121528812863299737),(1662,6789217058629136621704),(1666,100617462104217),(1668,1040455773703315625),(1672,1932100870829629457),(1673,8634098644228005576842),(1674,1121529912375025817),(1676,132506923270320),(1677,1121530463137497257),(1678,1121530463137374361),(1680,129757070459037),(1685,9003105606937009922230),(1686,9003105606937009897652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16222eac505152d 0x1eea2efc8ed039e 0x3844cd4601800a 0xc2446b82788c27) (w 0xfdc14a83d90b32 0x299c09043098002 0x16dc1f186a88c33 0x193e03684f28c9b)) (q (w 0x2f9a32ec0ef14d5 0x1f241ae46a9800e 0x105a35cc36708c2 0x16c427f8c8f0396) (w 0x195632a885a882f 0x1c4a36dc4650e1d 0x522380c6bf0416 0x6ae0d58b391046))) (q (q (w 0x27b222fc36908bd 0x126a3a4c4210f3e 0xe04443478d82ce 0x42c62c87d28f2b) (w 0x52410287588f3f 0x23b429c84bd0b1a 0x1eee2bd85b10a7e 0x8143788cb50ee9)) (q (w 0x253c4eb81fb0292 0x1eec4d48a050e82 0x15ec2d4810b0b62 0x1bf43e985a50af2) (w 0xa6c10280008f7f 0x253c60681870292 0x16942bd85b1140a 0x9fc141867c9023)))) (q (q (q (w 0x12b42e8827f8da2 0x81438886f10002 0x52419a86570376 0x2bb438784bd05ba) (w 0x204429f88ed0a72 0x1c542c085b10dea 0x15ec2d4810b0b72 0x1bf43e985a50af2)) (q (w 0x214e5e1870a8507 0x17c43ad862b0892 0x12443df819b0e1e 0xc1437e84710e22) (w 0x15e418789a90d7e 0x275c0a482050de2 0x253c2bd85a90e82 0x169414187bb140a))) (q (q (w 0xc3e2d8810b0fa6 0xde41c083d70e15 0x118c386831b1142 0xc3c2fb8417191e) (w 0x253c4eb81490386 0x1eec50283050e82 0x42c38a85b10506 0x1f4c2d2857b0aca)) (q (w 0xd6a141c5a9085e 0x323c378831b196a 0x1efc0a48711040a 0x1e74315894f13ae) (w 0xd844d48a050e82 0xa0c3dd86770cea 0x16a45bc810b0b62 0x1f4c2d285790af6))))) (q (q (q (q (w 0x323c30f83308507 0x5244c381b3082e 0xd243a0894f13ae 0x16a45bc85b1140a) (w 0x1d72187c5a50af6 0xc3c476804d08de 0xc3e2d2857b16f2 0x1a4420bc6431749)) (q (w 0xad406882170a9a 0x52438681c31932 0x1c3c25e87a308ca 0x14fc476853915da) (w 0x15945bc87150b62 0x16a421785a50af6 0x42c141830f0e22 0x384513430f8fa6))) (q (q (w 0x275c0a48c990832 0xa0c1878a050e82 0x16942bd85a90216 0x9fc61442838fa6) (w 0x438886fd095a 0x81432b89bf0de2 0x52419a81bb0386 0x2bb438784bd05ba)) (q (w 0x204429f88ed0a72 0x15ec2bc82830dea 0x16942d487150aca 0x1f4c2c085b116f2) (w 0x297a13fc10b0b72 0x31bc0ab8387064e 0x1aac23d8c6d0822 0x182430286630c86)))) (q (q (q (w 0x88c41384650c0e 0x1c4423685c70e2a 0x1c3c15e87d30b02 0xb3c37080d70482) (w 0x6545e4855e82af 0x55c27084e708de 0x1e8c515870d01ae 0x207c2cb86e1085e)) (q (w 0x96c12982cf049a 0x175424e84bd0292 0x16c4476853915da 0x9fc15e810b0fa6) (w 0x207c3a0859682af 0xffa141c25b04a6 0x42cc8c0d089a 0x295410481870af2))) (q (q (w 0x1f4c2d884bd0a76 0x2c6c1ae430f8216 0x11942a6868f0c52 0x324c111816f0e22) (w 0x15bc4d487150d7e 0x1f4c2d885650af2 0x7ca193c3610216 0xa6c00084f3151a)) (q (w 0xc9c2d187410b2e 0x7140a1828304c2 0x1bf42d881cb0a76 0x42c65e870f0596) (w 0x1922193c27f0fa6 0x1f3422d8715054e 0x113458d870b07ca 0xa54368812d01ae)))))) (q (q (q (q (q (w 0x1e8c3a0870d0b2e 0xd8415e85a3085e 0x1bf42d881cb129e 0x42c65e870f0596) (w 0x9fc16886e10fa6 0xd6a096c3270dea 0x199431584211116 0x5bc388846508f6)) (q (w 0x9e435f8c930296 0x15bc2c689a90e2a 0xc9c37a812d0af2 0x32f429d870f093a) (w 0x42c2d881c50396 0x4b63e9827f06c2 0xa0c096830f0291 0x1bd2096c27f0fa6))) (q (q (w 0x1bf40ab816f84ee 0x5241638253049a 0x4b429c85d5097a 0x1f4c2d8810b04fe) (w 0xdd41b98924825b 0x12f4403854082af 0x118c4ad427f8b62 0x19cc2fe84cd1496)) (q (w 0x2e12141c6410c7e 0xa0c20683790702 0x1c341f280b30646 0x10bc226844b0e16) (w 0xa3c36885a70dea 0x1f4c14b82530496 0x42c27b871109da 0x2412141cc3b025a)))) (q (q (q (w 0xb7453887151232 0x12ec387846d0e16 0x16543cf83dd1356 0x1f4c61d82830b2e) (w 0x13dc388850309da 0x2c72141c12d0216 0xa9e2d882df0922 0xb7c13585cb0795)) (q (w 0x11b42af8499042e 0x2cc16e8a710756 0xa4c43d86f50fca 0x15bc13e81870302) (w 0x13dc28185b117be 0x14141418149097a 0xf943e9810b025a 0x1c441b08b54861f))) (q (q (w 0x18a4096810b09ee 0xc3c38a8a4d0c6a 0x30d436d432787ca 0x15042b2817f0a96) (w 0x18c43fd832704fe 0x12f438885b1149a 0x1f4c28282830292 0x42c27b847107ca)) (q (w 0xc3c38a8381025a 0x1c341878471054e 0x52425e84f70896 0x42c09685050506) (w 0x33ea153c70b0fa6 0x1134153430f935e 0xa0c0a4830f0da2 0x4b408585050a06))))) (q (q (q (q (w 0xe04209412d8fa6 0xa9e12985a68507 0xc3e0e581d10111 0xcc2193c4651215) (w 0x77c37843878686 0x81455d84f28833 0x163609685b288b7 0x1c4438a84ad0de9)) (q (w 0x33cc2d244ad8e1e 0x17c625e85cb973a 0x181614c82970291 0x26c20dec1bd0dc1) (w 0x17540a446078baa 0x287a304c5a9103e 0x4b4436461f8976 0x18d660a84ac8c63))) (q (q (w 0x18fe3928c911385 0x1d6c06b84170ce9 0x26ac06784450dc2 0x66c217870d0fa6) (w 0xe1433540cf8e22 0xf1c0bb805f001e 0x17f4330877503b6 0x174433b86710f3a)) (q (w 0x146c3e985810336 0x1c5423282a10216 0xe1638782e50e22 0xa2638a856f0511) (w 0x1f4c1ee870d1232 0x12432844178e16 0x2632320c1b50ba3 0x1dfa328c56f0b3a)))) (q (q (q (w 0x92c04f81490526 0x19963e987c10ab6 0x16042ca827d0c6a 0x1434287851b0fa6) (w 0x42c28886f116ea 0x174459746358dfa 0x2c844ea89be8ba3 0x14144c685a10ba2)) (q (w 0x1f4c085850d0ca2 0x135c37a45d1825a 0xde41e386390bfe 0x1f042ad8687042e) (w 0x165431a827d0ba2 0xf7409685050ca2 0x14445ba850d0fa6 0x143c387870b05ca))) (q (q (w 0x201c2e544d78216 0x190450645cb8fa6 0x42c288850d0286 0x70c50645d1825a) (w 0x26342cf85d10292 0x4b45ce85cb0ade 0x135c085850d0fa6 0x19060e586348ba3)) (q (w 0x1bf41c2856f16f2 0x135c2a181fb0ba2 0xc4c1f9870b082e 0xf7416b82d905f2) (w 0x143c3878b750fa6 0x1444378850d0e22 0x18d217cc10b0b1a 0x1e8c2d189ff0a52))))))) (q (q (q (q (q (q (w 0x33c4cf43858216 0x1f4c1c284171356 0x1c44287870f16ea 0x42c28886f10a1a) (w 0x85c0b740cf8dfa 0x163c38a8c290d1a 0x1bf406785650ade 0x1c44287870f0fa6)) (q (w 0x163428886f10a1a 0x185a067c2f90216 0x11fc0ce806105c6 0x1e7433081db03be) (w 0x20b433b867106fa 0x5be2328323099a 0x1e8c19580f30d35 0x1c3c096816f0e1a))) (q (q (w 0x1bc428687110a1e 0x7ec08583350a22 0x143c3878153044a 0x5be08585110de2) (w 0x77c23f83570999 0x1a3c3ce86630ce6 0x54c0b7854d0d26 0x144437882770dea)) (q (w 0x1c44287870f08ca 0x5be0fd810b0a1a 0x1c343d182af0b51 0x19cc266831b0646) (w 0x5bc10b854d0d1e 0x1c5428184650a86 0x15bc2c5858f05ba 0x1f4c09685650af2)))) (q (q (q (w 0x1434388850f0e1e 0x33c17c810b0b1a 0x14c429685ca82df 0x17c42a1419d8216) (w 0x2972112c10b0fa6 0x26ac16e84170766 0x5bc0ce82250a06 0x1f4c09682f9019e)) (q (w 0x1c44287870f16ea 0x33e085858d0a1a 0x1c340cd83230379 0x10bc222843d0dfa) (w 0x168c11282dd057a 0x150c2c583130b4a 0x1bc428687110fa6 0x13b4434810b0a22))) (q (q (w 0x16920b7c58d019e 0x42c298819d0c82 0x54c111868a833b 0x6f456286f4837b) (w 0x7ec37886fd0336 0x6f6387871508ca 0x1a4c3ce8cb503b9 0x42c10b89410a9a)) (q (w 0xfcc40c422583f6 0xc6c38683790e16 0x134c5fd854b196e 0x17b433787fb0cc2) (w 0x1bd40a981db0bd6 0x1bc4096822504ee 0x15ec2b281fb0a22 0x15bc38a84650b1e))))) (q (q (q (q (w 0x33c276816f033a 0x1c44287870f0fa6 0x896085858d0a1a 0x1844d58ad30e15) (w 0x19f43fb8335067a 0x152c2a680930436 0x1c5423281fb0a36 0x1bd437881970e1e)) (q (w 0x654595814902e6 0x15bc2c781bd044a 0x144428687110aca 0x6742bd810b0a1e) (w 0x163406784ed02de 0x32fc34940938fa6 0x54c0a4820f0126 0x1bc438786f51656))) (q (q (w 0x15bc2c781bd03f6 0x6742b287d30af6 0x1c440b780cf09da 0x42c28785110a1a) (w 0x24e11281950b1a 0x1e7465a8cb103bd 0x85c4a0854d0d26 0x1c54232809304ee)) (q (w 0x15942bd856f0b1e 0x13b40b781fb033a 0x1c3c38886f1019e 0x1634287850d0a22) (w 0x1632049c10b0fa6 0x33e049810b0a66 0x1c3c38a87490e19 0x1f4c5cc88d502ae)))) (q (q (q (w 0x1c3a0b7c3610216 0x118c20b819d95e2 0xd6c312866f099a 0x1c441b0870d0646) (w 0x14ac276837312fa 0x26a41f7870b02de 0xf743a080cf0fa6 0x25f402380930216)) (q (w 0x4b44d483730756 0x5be04987410216 0x173448e8a2f0df9 0x1594232854b0d26) (w 0x1c441bc80d1057a 0x109c5548a050b46 0xd2c551812d12d6 0x263c50a871506ee))) (q (q (w 0xaa20dec7d30216 0x42c15e8a6119ce 0x134a112c6fd03ae 0xc8c0cd835b14b2) (w 0x1bf4530871108ca 0x1bd2154c1d70216 0x65c33e821b1026 0x1fec26984cd0a9a)) (q (w 0xc8c1ad86250cde 0x5cc5a8871108ca 0x4ec2b2858b0b1e 0xb2c16685a30292) (w 0xfdc2d482a9058e 0x6f438687490e16 0x1c545cc870f08de 0xddc50a83350696)))))) (q (q (q (q (q (w 0x4b4067816f131e 0x42c28d87d307ba 0x24c186874106c2 0x14ac48c819c819f) (w 0xfbc38583dd09da 0x25f4023870d0e22 0x1c54096874106e6 0x26a41d583b50ab6)) (q (w 0x21a43e9810b0126 0x5be08580931352 0x25f40b7863108d9 0x33c65a816f86e6) (w 0x24a067c0930216 0x5220b7c10b02de 0x1f4c10282091746 0x2b8429d41738216))) (q (q (w 0x5bc1bb834b02e6 0xc3406786f10a22 0x1f4c08580930e82 0x1b4405986f48127) (w 0x191c2328908819f 0x4b41ea416f8702 0xe0456141978126 0x6761bc8093025a)) (q (w 0x16ca10dc0070661 0x1c542b7855b16ea 0x6743e982a9825a 0x8920cec3790216) (w 0x6242d487150d0a 0x1c3c16d85030336 0x143c5ba80470e22 0xc6c04985b311b6)))) (q (q (q (w 0x4b421480d1084e 0x1a9c63941898dfa 0x15e416985d50396 0xabe2d1881f0b52) (w 0x11e28184f7008d 0xabc28881890de1 0x10a440480e3008e 0x2ab2023c12d084e)) (q (w 0x10c0ea8123041a 0x107c1998049007a 0xc641ba813a807b 0x2b7400f8017024a) (w 0x3b40788009043a 0xa540a4803d085a 0x167c13e84ad13ae 0x164c2cc86f10af6))) (q (q (w 0x4b4287850d0a22 0x110421e85810a36 0x11c3d184bb0fa2 0x166a01ec6fd0126) (w 0x3c60498c3b192a 0x42c25d809313b1 0x62601e85b28247 0x6743e9870d025a)) (q (w 0x1fb2157c10b06f2 0xb2c5068049034e 0x2dda171c0f3085a 0x2f7217cc0070092) (w 0x275c17c87ed0246 0x3cc21682e30292 0x1f4409680f1055e 0x1c3402387a30976))))) (q (q (q (q (w 0xde40ce87d30126 0x1e8c25d8a1f0216 0x6743e9870d008e 0x48e085809306f2) (w 0x6243e980930c3d 0x42c02387a3025a 0x4b421680f30fa6 0x42c09688da8313)) (q (w 0x7ec65a8790833b 0x2bb44a7836106ea 0x1e8c37e803d0336 0xc6c08587d3008e) (w 0xabe0ce87110312 0xb8c17c89d70291 0x1e8c25d87d1025a 0x1f4c023841f0126))) (q (q (w 0x814104814885c7 0xabc4a786f1061b 0x12ec07882e3007a 0x10f40ce83330f46) (w 0x62408587d3008e 0x11c3d184bb143e 0xf63e9810b0126 0x1c3c2b284651059)) (q (w 0xb641cf89450b26 0x11c438a871109da 0xc6c3e980930fa2 0x13dc2818333000e) (w 0xb742bc8592808f 0x1f4c0498503008e 0x169c39d859a808f 0xb743d18579123a)))) (q (q (q (w 0x2b8c3e98093025a 0x1f4c04985928313 0x1bd461486f0833b 0x275c37e8bcb0e1e) (w 0x19440a4891d128a 0x6742b2857b0b3a 0x11c4023818905b2 0x24c09687d10e2a)) (q (w 0x140c28284ed0fa6 0x16ca023c4f70e22 0x42c09680470a52 0x53a023c03d0246) (w 0x11ec269808f0072 0x198c3398225054a 0x66c349868f0b9a 0x6ec37e86f10a96))) (q (q (w 0xaf41658bcb08ca 0x1c542b287110292 0x267c4b5881f0b52 0x1e8c50b846f0e1e) (w 0x12ec25e84af124a 0xe63e9812d093a 0x14ec28881bd0de1 0x72c237870f0a86)) (q (w 0x10f44fe85a9197a 0x1f4c04987d105ae 0xc141ec898c811f 0x16a40e5854317ba) (w 0xb6404987d1025a 0x53e3e9808f124a 0x2d920c4c59f0b25 0x12b4341839f0caa)))))))) (q (q (q (q (q (q (q (w 0x14442cc86f104fa 0x160428d850f0a1a 0x6763e980930fa2 0x6242d28bb30b66) (w 0x249416c814f15f6 0x24c3e8812d011e 0x253a047c6fd0fa6 0x10ec57d819d13b2)) (q (w 0x275c11d86fd0f46 0x24c3e8808f0292 0x1bc20c4c7d301e2 0x26a40b9835b196a) (w 0x18a429c853b06c2 0x38c347831b033a 0x15e4169854f15c6 0x6242d185a90aca))) (q (q (w 0x275c37a823b0446 0x3c437e808f0292 0x11c01c87d10e2a 0x24c0858123007a) (w 0x2a6c34d408f8fa6 0x163428685110d46 0x24740a489d705f2 0x1f4409685a3029e)) (q (w 0xf401c80f10126 0x1f4c023810b0246 0x265a078c08f01e6 0x167c5b889d7034a) (w 0x164c2cc86a3130a 0x16cc3e8850d0a22 0x3cc07887a30876 0xf40238039011e)))) (q (q (q (w 0x48c0858093025a 0x253450240398fa6 0x1a6c37e403d8a72 0x2f2c01e850d033a) (w 0x27c2c983d90b3e 0x2bec1cd83a1000e 0x24c3e8812d075a 0x67437e403d8fa6)) (q (w 0xe8404f809d0d46 0x143428885a30af2 0xf43e980930fa2 0x72c4d487ee808f) (w 0x24c2d185a90af2 0x11c29c853b02e6 0xe43e9810b007a 0x11e5d4839a807b))) (q (q (w 0x23542d1808f8af2 0x12ec01c8093025a 0x1f4c085803d095e 0x335c5ba860681e3) (w 0x11c3d6800b16f2 0x3c41d682dd0692 0xf425d84bd095e 0x1f4c0858093025a)) (q (w 0x19943d6403d8072 0x23fa023c7d30126 0x1a5c23c841305d2 0x19d42b686610c86) (w 0x1194266882d0ce2 0x26e437e80470e2a 0xe8c2bc83ad0482 0xb740a4870f08da))))) (q (q (q (q (w 0x127425d84bd095e 0xc8c3e985810216 0x214441640478e22 0x1f4438a832308ca) (w 0xe6a078c7d30126 0x143c24882dd05da 0x11c4078870f0802 0x13dc38880470fa2)) (q (w 0xf427685050a06 0x1f4c091810b0126 0x42a01ec0390e1a 0x13430440478c62) (w 0x138448b83410686 0x197a026c7d30a1a 0x52417281cb138a 0x168c40f870b0aca))) (q (q (w 0x119409181970b52 0x1514237804d0e22 0xf415480470e1e 0x53e08580390fa6) (w 0x168c385856502dd 0x53c1b0816f832e 0x134388870f0e1a 0xaa42a2804708de)) (q (w 0x42c01c87d3007a 0x1c3c0b7870c829f 0x11c237804d0e22 0x1f4c01e82a90a8a) (w 0x150a0b7c10b0072 0x12f40b7836113b2 0x42c3e98093029e 0xc9c24e8592829f)))) (q (q (q (w 0x65c450870b0aca 0xc8c232814f085e 0x48c049804d0e22 0x11c237870f0e1a) (w 0x1f4c01e82a90a8a 0x2b0a026c10b0072 0x19c4330847905ca 0x119407884cd093a)) (q (w 0x13b427b87110646 0xaa4023870f009a 0x1f4c01c870d007a 0x48c0858093025a) (w 0xf650f85428073 0x143c46389db08e1 0x49a023c4bd0fa2 0x14038885b0136))) (q (q (w 0x3bc0d2404d800e 0xb743d1838e8127 0x42e27b8a0481e3 0x48e270834111c5) (w 0x14142fb865715b1 0x153435586ae825b 0x5be5908596829f 0x5ce46683050921)) (q (w 0x124a0c4c1a30291 0x16c44b98c55176e 0x67646b8598832f 0xd6a0ddc6370799) (w 0x2b4435641bd872e 0x96c126855e844b 0x90616f8b3a8477 0x96e0348023010d)))))) (q (q (q (q (q (w 0x472154c8570b5d 0xc8c4aa42af80d6 0x12cc287854085c7 0xbb61298bf485d3) (w 0xffa17cc01d05e9 0x26bc66343198002 0x108c1ce43278f5a 0xadc2b18845013a)) (q (w 0x7ca15bc22f0b8e 0x8f2109c1f50426 0xd9c2304333813e 0xcf601c85ce866b) (w 0x124a1a0c1471949 0xc1417c43438a6a 0x57c17481f7092a 0x1dc217cc5110966))) (q (q (w 0x13dc33f434b8c56 0xdde64a8b210fe2 0x8bc2b4841d0abd 0xaa21beca3d028a) (w 0xb140a442a98646 0x2e3a1c7c2c9070b 0xf8431043978fb6 0xd2c32343a387be)) (q (w 0xfce2dc86b887df 0x10060fc882302e1 0x556234815508fd 0x85220bc8b9148d) (w 0x1963ec81f900ca 0x107632e81b112f1 0x1f8220fc5451251 0x22fa211c1430a0a)))) (q (q (q (w 0x82454944278446 0x3d435187ec892b 0x62c3c144ad800e 0xb3469044d38a46) (w 0x7d40bf876489af 0xae2295c1ad0a2a 0x20fa296c2cd01c2 0x14c606280c9062a)) (q (w 0x1de06580770191 0x2242299c04317ad 0x6c457a453b859a 0x1d340568ac88a97) (w 0x15b61b3864a815b 0x53a2c6c2050291 0xd1c02c414f88ca 0xd1e2878ae680b3))) (q (q (w 0x13e394804f0e49 0x18dc2cec0390ee1 0x153c1c0804e8b97 0x153e1d783a0809f) (w 0x138a058c0390161 0x26ec00544e3835a 0x105447a45d18b62 0x341220ac6b50ab6)) (q (w 0xdac1ae455b8456 0x6043f881488bd7 0xed43f283fe8bdb 0x17c62878c59180a) (w 0x249a303c0b30795 0x2182304c14902b6 0x6c4304617803e 0x21940e285ec8c3f))))) (q (q (q (q (w 0x8cc13b827b1412 0x18c63e3870c8c4b 0x1c44387870b0e2a 0x1c3c0a787148c6b) (w 0x2caa0a7c0390e22 0xf8c3a34641828e 0x3d607a857e8c8f 0x192e16c85791911)) (q (w 0x3d2328c3e308b9 0x3cc5b040f5800e 0xb744d589948caf 0x58414982788cbf) (w 0x15d41c6855e8ccb 0x19c628887048cd7 0x247233ac4490f65 0x144c58f46778896))) (q (q (w 0x10562e884148cff 0x266a2e8c28d1105 0x145c35d468581ba 0x193e0d0864e8d0f) (w 0x2a1a19ac5b90669 0x16dc018468b8a2e 0x1a3600187ae8063 0x15fa319c0050c65)) (q (w 0x134c49f457f800e 0x1a3e002885c89a7 0x21ba348c2d711c1 0x51c1bb46a78072) (w 0x1ae62248abc86ef 0x6aa35dc0ef115d 0x82417c41ab81de 0x1076003841c85f3)))) (q (q (q (w 0x7d2047c58b011d 0xc236dc1ad0a2a 0x143c31940318b02 0x16d62da86b28c67) (w 0x245a359c039123d 0x113424647058a1a 0x1ca61478c9c891b 0x1d7a39dc0f712cd)) (q (w 0x112c35d47478b72 0x6ae03681aa8d77 0x23a078c44b01e1 0x12dc236408f8ade) (w 0x112c07187e88e93 0x2b8c021811e8eb7 0x169c1a78b788ebb 0x12dc25a8cf505ba))) (q (q (w 0x33d42d3475f8ade 0xf6c07689028eff 0xe4c22488a3154a 0x10459f800881db) (w 0xd744ee87188893 0x1d1c37541bd837a 0x1e461a589e48dd7 0x8943fd804f0e61)) (q (w 0x1cc640d8148809f 0x1e7e2358b370291 0x81429f8bd709cd 0x1dee27d81a30ef6) (w 0x48c29f81090a71 0x426382834509f2 0x392091c2870e95 0x62c54940e5859a))))))) (q (q (q (q (q (q (w 0x68c10943458d16 0x230a27cc5b10292 0x16c422d468b82fe 0x31d444788d488b7) (w 0x1b442b687128f5f 0x1cda2b6c70f0e2e 0x74c46a47b38e8e 0xc8c26647bb98ea)) (q (w 0x1ee40c38990899b 0x62c29c415b82b6 0x318a29cc5b10a7e 0x50c2d8846d1776) (w 0x5c00a81f68f73 0xfb436840158b62 0x1f362bb8a828f7f 0x246a153c257054d))) (q (q (w 0x2b9421647d3826e 0x2674275442b8856 0x4c43a744e189c2 0x1f6e6508c868263) (w 0x1f8627f87e716f1 0x32a3f7c2130001 0x1bc01047f7862e 0x1960d780648043)) (q (w 0xa1405b80b50fe9 0xf8c19f870a900f 0x8c507480987ba 0x127c4e5481180d2) (w 0x1741008ad29027 0x176c5f682b4905b 0x31a41fc2c7045e 0xe1a422c0cd04aa)))) (q (q (q (w 0x15bc43d48518086 0xe4473839690ab 0x215e0cd8a5a872f 0x180c41388151599) (w 0x16d438748158ff6 0x12e43a248598e26 0x312a25cc2df163a 0x11345ad4745852a)) (q (w 0x10d4666485b800a 0x2176442874f17a2 0x17ba1aacc2506a9 0x30e20ccc19900be) (w 0x151c1e4486f816a 0x26c22a3c62f0bea 0x21ee63a87ad10aa 0x323243ec46b0b81))) (q (q (w 0x34ac2cb48838886 0x222e5f286d0910f 0x1eec63a8aeb05a5 0xf8c3a7488f92ba) (w 0x1fbe2d887ee9123 0x32aa3b3c19b0ecd 0x1bc45b387110646 0x100c38780390bde)) (q (w 0x26645ec82ba912b 0x151422681270806 0x100c2a2899904a2 0x3062450c44d024e) (w 0x25ea451c77105be 0x162438b48ad800e 0x2e4c442871307da 0x173c36884ab0c92))))) (q (q (q (q (w 0x4e4309807b00f2 0x4a4093803900e2 0x228445686138242 0x49c20185451332) (w 0x2d145ec48a1889a 0x26644508b0b0576 0x113409384030a8a 0x2254451849a9143)) (q (w 0x7bc38884710646 0x151401c81eb035a 0x2256020819500b6 0x1bc42f786130e1d) (w 0x22840ca8041112a 0x151401c86f51332 0x1134093805b0806 0x17b60d385ec8c27))) (q (q (w 0x1f8c4e381eb0afe 0x184c4cc80410012 0x113409384030a8a 0x240a181a48c27) (w 0x22565b28b4d0036 0x1e8c60888790d4d 0xaec2cf82711812 0x113431286770d76)) (q (w 0x167e5b280430036 0x167c12881630349 0x6c5a68009112a 0x21e65b2844d0c4a) (w 0x21b4389836b1735 0xe4386899904a2 0x1afc388805b089a 0xa4409d489596de)))) (q (q (q (w 0xa843c582cb1812 0x9e45b78895141a 0x2d9443c89c704f6 0x21e6312844d0242) (w 0x2ae40818b3f14c5 0x69c15c80e903a6 0x13b426b40e99812 0x1c4c45b8a230276)) (q (w 0xa4438b86d11476 0x113409080e90526 0x9e413d84c70c4a 0x2dbc35f8b0b0de2) (w 0x942074cb65138e 0x271c074899912de 0x3a6312844d16ca 0x94408181d31821))) (q (q (w 0x8c413880090086 0x1c3430982bb0572 0x6c3128715089a 0x40a26bcb6501d2) (w 0x10c2cf854b03a6 0x3a43128b650082 0x17b415d44d789ae 0x135c00487e30462)) (q (w 0x3a65b280e90036 0x2bc32f843f0221 0x30455c83ab1096 0x24224892f1816) (w 0x89c15681c716de 0x2d8c34d88f90462 0x21e402086130e1a 0x1894090871501d2)))))) (q (q (q (q (q (w 0x306a057c44d16ca 0x306a074c039163a 0x27dc51482dd0972 0x144c2358b1710ee) (w 0x10b418d8aa501d2 0x24490839910fe 0xe4033806300d6 0x117a0e3c44b00b6)) (q (w 0xe40e386bf1176 0xc6c217844b00b6 0xab6289849a844f 0x65430f85ef0de9) (w 0x16c01c84eb116a 0xab43878b0b0de2 0xe64004801b003a 0x1c4a21fc44b085a))) (q (q (w 0x112635f80390f22 0x1c3c224850d087d 0x6c00e8067055a 0x89c21683990012) (w 0x89e385844b00b6 0xab438788db0891 0x2400d801d00ce 0x16c11384290732)) (q (w 0x1dc2113c70b0896 0x1bc438580391a22 0x10fe2898b18855b 0x7403782ad0e1e) (w 0x71c35f89210036 0x11ac40782268893 0xda41ae42278a26 0x89c58e87710c56)))) (q (q (q (w 0x1afc01c805b0892 0x248455241c7838e 0x71c2258393125e 0x1dac2998522838f) (w 0x16c34481fb116e 0x6c21f870f0072 0x2c033806f0de2 0x1134497801d038e)) (q (w 0x1c5c14987ae844f 0x8ac13e8a3b10b2 0x89c37a865504f2 0x113400583d907ba) (w 0x6c00e843f098e 0x1afc156806f038e 0x10fc387806f00ce 0x29a20e3c01b003a))) (q (q (w 0x1eec43d42278eee 0x13dc4988704855b 0x5fc2fd44498a1a 0xc9a0bfc3471732) (w 0x64466043278ade 0x29ec5d682dc868f 0x42e085878288bf 0x1932063c023018d)) (q (w 0xda409844b9885e 0x135e3b085268263 0x3022027c04f0d59 0x13ae13c827b031e) (w 0x2e4604828d04e5 0x1436147827884e7 0x2f12299c6370791 0x1f7c389459f800a))))) (q (q (q (q (w 0x27431245ed8d7e 0x184e119888118be 0x5940cf82051609 0x197e42f882a8cab) (w 0x40a3b0c1451085 0x5a462644fb89f6 0x63c4b9476b95be 0x145c3c647df8926)) (q (w 0x203e11587a08f1b 0x1af2421c86308f9 0x1af609481391966 0x212e03788fd0239) (w 0x11ac43e880b01f1 0x7a4120835c90b3 0x11345ac424180b6 0x166e1a3859a90bf))) (q (q (w 0x150a26ac62309a9 0xbe0e981d1005e 0x74628289150a85 0x74e17283e30795) (w 0x17921e5c4db0b51 0x144454244db81be 0x2c8444f85948bcb 0xf9c3034623835a)) (q (w 0x181e0d6889e87cf 0x218e4a78a050a7d 0x21de0a18185124d 0x29ca202c40506b1) (w 0x12cc600487989da 0x12562d882f9092a 0x12ce2ef84af02e5 0x2bba24ac2090929)))) (q (q (q (w 0x59c018487b8812 0x38453c487f82ca 0x8b460b4881858a 0x2be3db80ae912b) (w 0x59c3b282311615 0x1274120489f8f42 0x22861a585ea8483 0x1afc182853d0e26)) (q (w 0x16c03582df05ea 0x2c9426c81f70fae 0xa7c464868b031e 0x16044d182790496) (w 0x1e8428b81670072 0x149a17ac0bb113e 0x16bc34086290482 0x1afc0fd836b0b9e))) (q (q (w 0xc3410187130483 0x5240d18b3303e6 0x1c11482790526 0x1e8428b81670072) (w 0xc1617a8717113e 0xa3c285806517e5 0xc1411f8145028e 0x145c0b382f50e2e)) (q (w 0x90217ac89f0f42 0x52438987210406 0xe4114830d0172 0x90637881010f42) (w 0x51c1268ba100c9 0x904366823f0012 0x1e8428b81670202 0x906378889f0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x7cc12582910311 0xbd43688241156e 0x1bc43d0851702ce 0x2e1c0c7889a8313) (w 0x145c0b38ab703e6 0x5240e787c28483 0x8ac120818b0172 0x1e840b3867f08d6)) (q (w 0x10c29a84e48483 0x524114800900ca 0x59c3c289c1181e 0x1c8408087a10a2e) (w 0xbd611489a080cb 0x9043d081670292 0x2eac1eb4305913e 0xf741f943d78906))) (q (q (w 0x123416f83d50252 0x27c1eb87d7089a 0x80c13c823f0e26 0x1941828147040a) (w 0x1e840b3872100b6 0x19644f82410202 0x40403282f50171 0x9043d0889f02ce)) (q (w 0x306c3fd840a80cb 0xb7c38686ad117e 0x63c23187d7153a 0x26840a4809b1192) (w 0x6540d1805b157e 0x2adc0f981f70496 0x90438a818900ca 0x227c37e87a1042e)))) (q (q (q (w 0x1bc428b81670072 0x18a44f9835c80cb 0x59c01c87df0b5e 0x145c02d878d05be) (w 0x1bc455b806508e2 0xd7c33a8b088137 0x1c4428b8167162e 0x1bc43c682df00ca)) (q (w 0x26c2c885af0c52 0x2b7c02d87850072 0x2adc03284710a2e 0x2b7c5e980090de2) (w 0x11c40b381e50082 0x26e378851700ca 0x26c2de80071341 0x1bc4032851702ce))) (q (q (w 0x26c0cf84ea8137 0x194238878502ce 0x13542f5409b8de2 0xc3410187130d7e) (w 0x2adc3d0824b0292 0x7cc1a2805b03f6 0x127416f809b0e42 0xe423887850f1a)) (q (w 0x194378851702ce 0x1bc40b38be28137 0xe445041018136 0x8540c587d705be) (w 0x1c840e186bf0e26 0x145c0b3810103ee 0x203c0a441898de2 0x70c0c482090483))))) (q (q (q (q (w 0x59c080872103ee 0x40604d86f10a2e 0x62602d88610b79 0x26c3d0868b1135) (w 0x145c0b381f70e42 0x1940c480030de2 0x59c080805b0136 0x902032c6f10a2e)) (q (w 0x26c3788203040e 0x8d43d0410180ca 0x4043ec86870012 0x59c28b809b00ca) (w 0x144c63e40658de2 0x24c4f18bb48137 0xcd4094865e8203 0x50c4f18a470f16))) (q (q (w 0x143c3898093028a 0x1edc15086490162 0x1942e781010006 0x2c42d9870b0072) (w 0x35c370410180ca 0x32d445b87748313 0x1c3406b83968483 0x1b441f2833485eb)) (q (w 0xbd441d81290272 0x1c4c12088eb0dc2 0x40437e85b30a1e 0x173c2f186490f3a) (w 0x19405880390e16 0xdfc2a841018e22 0x19ec2dd861b043e 0x147427a867d0cf2)))) (q (q (q (w 0xd400881bf02f6 0x2f340f08c3305fe 0x16bc33185e30f3a 0x32a419c86ad0ff6) (w 0x21dc2a0417b88ca 0xee41d6855e83c3 0x9061a58b54843f 0x1c5217ac0df0239)) (q (w 0x237c1ac42ff887e 0x22cc1e683e108ae 0x1dc431b862b05ca 0xc36192840c860b) (w 0xce622883c3081d 0xc9403082e706b9 0x115c1ef8451081a 0x10cc3d4434b87c2))) (q (q (w 0x22c19c437f8862 0xb944c1834b079a 0x108403083048673 0x190c19c84570786) (w 0xc163b8862b0c6e 0x237a19cc40508b1 0x2441af832302aa 0xd8c22987a90c2a)) (q (w 0x1e3c331833906ca 0xe042ce85af0c86 0x1162048c2e506f6 0x135a0aac43306c6) (w 0x16dc230434b8b72 0xdee1c0870a86cb 0xf362268aaf024d 0x1c521ebc5630e29)))))) (q (q (q (q (q (w 0x151457e43f38aee 0x118c2a483d6880b 0x337c249440b86f2 0x10ce1bc8532881f) (w 0x235221fc7890e29 0x34b438a44518016 0x115e1b5882c88a7 0x178a241c4ed1501)) (q (w 0x112c3f6448d8072 0x135e51c871489ab 0x1c52272c42f1729 0x23dc0a444eb90b6) (w 0x14d447144f58bbe 0x32ec1ce876b05b6 0x5a462f8aab0cfe 0x11342d88005170e))) (q (q (w 0x414d446b88d6 0x73c2848af9064e 0x52467a877f0b4a 0x522284c44d0b62) (w 0xfd2285c2070406 0x244c1ad43f58b62 0xf3e02e83ce8a4f 0xe41f6881d0245)) (q (w 0xe4e1c987148a67 0x1c5211fc545047d 0x8bc38a422b8456 0x14f62b98714845f) (w 0x1c522a0c55d0e29 0x151423845498eee 0x15562aa871488e3 0x8f22acc5590e29)))) (q (q (q (w 0x15141d0423d8a8a 0x118601c84608743 0x1c5222ec03908b9 0x15d438a455d8ade) (w 0x158e01c85868abf 0x1c522b7c0390b05 0xe3438a438b8716 0xe461c88714871b)) (q (w 0xe7a1cdc5450735 0xe6438a439f8a8a 0x155e2ab87148733 0x1162292c0390a49) (w 0x8cc38a44598072 0x15c62b887148467 0x11ba11ac2350e29 0xe43d2446f8a8a))) (q (q (w 0x15d601c88848ae7 0x1c522bbc0390ee5 0x218438a458191aa 0x161e01c88c08b07) (w 0x20922c8c8d90e29 0xe43a545b78a8a 0x5f601c817c8b73 0x1ab22e7c0390d5d)) (q (w 0xe42d745e38072 0x186e01c88888b5f 0x1c5232fc9010e29 0x15144d146798d6a) (w 0x19f650187148cf7 0x1c5233fca170e29 0x273438a46ad91ea 0x1ad601c89f08d5f))))) (q (q (q (q (w 0x1c52366ca710e29 0x1514563474b9566 0x1dce2a289a08ee3 0x1c523a7c0390e9d) (w 0x151455a4777951e 0x1e2656587148f0b 0x2b72123c039048d 0x2d2c38a478b8a8a)) (q (w 0x1e962a288368f1b 0x2e6a3e1c0391459 0xe43a947d78072 0x1f063e087148ea7) (w 0x239219fc33f0e29 0x13a438a47df8072 0x1db63b6871489d3 0x1c523f6cb790e29))) (q (q (w 0x282c38a480f97be 0x20965558714903b 0x1c52352c5450d49 0x1ce438a482d93f2) (w 0x20de55287148e73 0x1c5242dc97f0e29 0x15140814237846e 0x189e01c86268207)) (q (w 0x1c52430cc750e29 0x232c38a47ad8f5a 0x222662f8714910b 0x31ea44dcc870e29) (w 0xe409e489f8072 0x228662d8714827b 0x1a22451c0391865 0xe467446898072)))) (q (q (q (w 0x22be2a289be915b 0x22f22e3c5c70e29 0x176c38a48b58072 0xdbe01c836e8bb7) (w 0x12fa3acc5450eb1 0x20e438a44bf8a8a 0x1e4e01c87929073 0x1c52145c28b0e29)) (q (w 0xe43ab48b9971a 0x1cee2a2873a8eaf 0x1c52359c5450d65 0xe41b843bd877a) (w 0x224e2a2889286e3 0x2afa45ec5451331 0x151412848bf8a8a 0x1aee2a286ba84a3))) (q (q (w 0x1c52346c68d0e29 0x2c38a45c18b82 0x17be01c85ee8017 0x17ca08ac1150e29) (w 0x15a438a45f38072 0x1e1e3c387148ad3 0x1c52460cc370e29 0x151410e45c98b92)) (q (w 0x1e5601c8794843b 0x1c52461c5451675 0x15144c5486590ca 0x23264698714918f) (w 0x1c523e8c7d10e29 0xe421342b7856e 0x22ce01c88b2884f 0x1c52465c0391951))))))) (q (q (q (q (q (q (w 0xe4154437d86fa 0x8ee11d87148553 0xfba20ec5450839 0xe432843ef8072) (w 0x18d62a286348ca3 0x53a20ac4150e29 0x1d7c38a414f8a8a 0x189631287148ebf)) (q (w 0x2902468c54512f5 0x3b438a48d38a8a 0x89601c822481db 0x1e42335c66b0e29) (w 0x187c38a47918072 0x153e2a2854e8c3f 0x190230bc6170e29 0x28cc38a46418a8a))) (q (q (w 0x10ae2a2842a91ab 0x1c523ddc7bb0e29 0xe442e483f907e 0xe5e2a2839690bb) (w 0x1c52072c0e50e29 0x336c38a47e18fc2 0x1f363e6871491af 0x1c523d7c7af0e29)) (q (w 0xe4409479f8f3e 0x236601c892c9027 0x1c52091c0390245 0x202438a485590aa) (w 0x56e0ad87149013 0x1af20ccc0390331 0x220c38a46bd8072 0xc9e19387149107)))) (q (q (q (w 0x1c5242bc03910ad 0x117c38a487d90fa 0x216642c871488bf 0x13a0e3c1c70e29) (w 0x167a027c5450072 0xab438a459f8a8a 0x89e1138714855b 0xcca27dc54509f5)) (q (w 0x221c38a43338a8a 0x223e4478714910f 0x1c52098c0390261 0x2f8438a46138c26) (w 0x224601c889091bf 0x40204dc09b0e29 0xe40bd41018a8a 0x87e10f871482f7))) (q (q (w 0xc12120c0390481 0xe419c43058072 0x24601c80908673 0x105a01cc03902a9) (w 0x295c38a41558a8a 0x11462288714882f 0x1c5227ac4f50e29 0x156c38a45459a2a)) (q (w 0x11ae23587148ab7 0x1c52284c5090e29 0x1cf420c47158fb6 0x267429f819c8833) (w 0x59c138822903da 0x1f6c052819c8fb7 0x1f403f807702ce 0x32c0028183005a))))) (q (q (q (q (w 0x1de13880970192 0x9c42d984890b31 0x60c03b80010eb2 0x8a411a80970196) (w 0x1fda03bc23104e2 0x166411f8077012e 0x52203bc2951002 0x216c3c485571716)) (q (w 0xbdc1c581ed0fe6 0x1435088d302ba 0x7c1ec8b6101e6 0xde45c7401f889a) (w 0x14542ce864301a2 0xf541ee874e80fb 0x4a428886c900fa 0x2d84079806f024a))) (q (q (w 0xacc509407d889a 0x1fe13c8b010496 0x4a403f8b130ad9 0x7c5b085170a22) (w 0x1bc092807d114a 0x23c1ea407f889a 0x163c1ea408f8b16 0x1f04047854f0326)) (q (w 0x9417780051646 0xd042a7814907b6 0x67c1588b230f82 0x14443f9800503ce) (w 0x522012c5170a2a 0x2e2410184dd05da 0x3cc01281f1056a 0x7c28b851116c2)))) (q (q (q (w 0x113403e807f00de 0x5244018594804b 0x2e2410184dd19ee 0x2d8401282b303e2) (w 0x1f400f85170a22 0x24cc03f844d00de 0x1c3c290870c803f 0x1f64f586ee804b)) (q (w 0x2203fc4ab1749 0x3ac077808f803e 0x7bc5b58b4e833b 0x23c22681270b66) (w 0x7e5b4801f033a 0x1002047c3690fbd 0x1454001806d035e 0x8e45dd8888833b))) (q (q (w 0x7b6075889483cf 0x1bea0f8c3e30e55 0x51439442298552 0x8fe21785748463) (w 0x1bd40a7c223029d 0x1c4424586f484e3 0x88c46c42ef8e1e 0x2e142b285b885ef)) (q (w 0x122606b879487b3 0x12c2245c19f0c81 0x20ec00444b185ae 0x172c52544dd8f8a) (w 0x81c03581f68a43 0x222a7c15f0a2e 0xeec2984557814e 0x2274306458b85b6)))))) (q (q (q (q (q (w 0x172e10b8b848b1f 0x1bee4158bb50ae9 0x1bea394c3610fbd 0x1d66220842f041a) (w 0x11f2331c6630b5d 0x19343308361138a 0x54c21782e50b9e 0x14144a785110de2)) (q (w 0x143c38b870f0f46 0x14143858759129e 0xe4c5bd447d8f46 0x11f621e847d089a) (w 0x10a23acc3610c99 0xf1a3c4c8250b82 0x173c2fe870b163a 0x1c5c38583e30fb7))) (q (q (w 0x2dd43c483790726 0x9844de84230b62 0x141423e85a90396 0x150a23ec44b10da) (w 0x249425d878994aa 0x15743f6843d0396 0x11f6282847d0f76 0xd841b481c10a85)) (q (w 0x1a220e0c4bb0fbe 0x7ec10286f100ba 0x10bc0e087a280bb 0xdd44fd47f78a0a) (w 0xdd441587f686eb 0x110428287a30976 0x17dc0a786fc8fef 0x32f40e2856508de)))) (q (q (q (w 0x1fdc2d489bd13fe 0x1c420a7c47d0a0a 0x1bc437e82230c4e 0xaf42378a9f1126) (w 0x11f40a7841f0596 0x1bfc2dc414f92c6 0x11f62bb82230e12 0x107c2db82d1144d)) (q (w 0x8922dbc2d90a0a 0x11f437f83c30446 0x11f638587170b72 0x130c1b084b913fd) (w 0x16b44158717041a 0x159438585050286 0x11f60a785b708fa 0x101225cc2d1083d))) (q (q (w 0x11f42dbc1470596 0x4445447d8a0a 0xb440e2882b0146 0x16c410688628dff) (w 0x48c38b47098a0a 0x81400086d10da6 0x1c2441589df101a 0x16c437f85a50aca)) (q (w 0xf8c2b141238a0a 0x159438585cf0e86 0x158e38b85050b4a 0x130a37fc50510c5) (w 0x1c262238a2706e6 0xbc187802b0985 0x222a015c1cb0286 0x26a42af85a30b16))))) (q (q (q (q (w 0xb4414e882b0056 0x51c130847d0ac6 0xbe09485050286 0xfc406483b1126d) (w 0xdcc44589a90252 0x4a4282882b0056 0x50c0a3829d05a2 0x2c2d4430f84c2)) (q (w 0xc3c1b9c505083e 0x1bfa017c14f005e 0x11f609488ef041a 0x20aa2b1c0df0241) (w 0x4a4004856308fa 0x12ac19187c288fb 0x14c38687110dc2 0x229468c81b903aa))) (q (q (w 0x1c0a78505041a 0xbc41e87ab0dfa 0x14c408640538252 0x20ac05380dd00ae) (w 0xbc41e827d00a6 0xda432640538252 0x20ac38b8bb1085e 0x53c1b9870b0d7e)) (q (w 0x20f4029847d164e 0xdcc091402f805e 0x1d62017c02f029e 0x1c5c415802b0956) (w 0xb44094814f0a0a 0xae017830f0e16 0x1c3c63683050121 0x1144385870d0dc2)))) (q (q (q (w 0x178c31e85af0c52 0x2984313863e805f 0xbc2378223116a 0x1bc424685cd0dfa) (w 0x53c282882b0146 0x7141688cbd057a 0x482017c02b0596 0x1c3438885a909ca)) (q (w 0x14e2f1863d0252 0x14a02bcb270011 0xbc415820d1a32 0xdd2029c505029e) (w 0x24ec5d840918976 0x1bc2048c5050122 0x37c46c8009105e 0x48e545810f01a2))) (q (q (w 0x150c02787790e15 0x12ec3f68b991a32 0x25b41bd41b98aca 0x6e402e870f044a) (w 0x24ec4d785a50aca 0x1b4435f870d088a 0x312437e82231492 0x4a40a780530122)) (q (w 0xac282802f0fda 0x48c0e68b9880bb 0x27442b2871104e2 0x1bf4111805d0b56) (w 0x312428287ed04c2 0x4a4015802f00a6 0x414d8c0c80a7 0x22c416e820515da)))))))) (q (q (q (q (q (q (w 0x16c40a1814713be 0x17628285a50af2 0x20ac223820d0f9d 0x16a42d2857900ba) (w 0x53c282826100a6 0x17ea015c02f0056 0xbe0a18b99040a 0xac49d85050381)) (q (w 0x12e4029cbb1085e 0x1944005870a80bb 0x16a4217833d0c92 0xac168850500ba) (w 0x14e0298717029e 0x1f202ec08f0d7d 0x1c12048c7df1122 0x6544574123825a))) (q (q (w 0xb2c232871117f6 0x48c38686fd0e22 0x19cc237814704c2 0x48e387814f0b5e) (w 0x17dc2d2856504e1 0x109c45a8195057a 0x1414130870d01ae 0x1b84091846f029e)) (q (w 0x252401740d780a6 0x14142d2841f0aca 0x4b60c4870c8247 0x88c09182bd104e) (w 0x173406b805304c2 0x53c2e786ab091a 0x42c51385a88247 0xbc2578cbd08e2)))) (q (q (q (w 0x48c37e402f8a0a 0x98406b802f0b6e 0xbe029814f0a0a 0x2dd42ba83dd110d) (w 0x35c394853e81af 0x14143dd842f0aba 0x14c0a7812c8217 0x16c442b8a3a8247)) (q (w 0x62654f84230de2 0x53c0dcc4ab0fbd 0x14fc1b080530056 0x141409181890a1e) (w 0xa8406b85d48247 0x10bc2ae85050fda 0x86c11c40d78f76 0x111c236821f0fc2))) (q (q (w 0x14bc3a08349110e 0x1eec2ae878901ae 0x51c13081231732 0x14c015814f0a0a) (w 0x17206bc2a1005e 0x8340e585a9085e 0x35e015850501ae 0x1afc33c820d0e11)) (q (w 0x12ac04782cb0b52 0x2dd428281430dfa 0xbc029802b029e 0x1bec385412381ae) (w 0x218c10681898016 0x1bf425582cb0b52 0x14c0a785050246 0x42a06bc0d7005e))))) (q (q (q (q (w 0x35c3f682cb0396 0xbc015850504c2 0x83421781888057 0xee422383490986) (w 0x53c51381430b4a 0xaf43f680530b52 0xae01785050056 0x294a017c36d08b1)) (q (w 0x12d43e84053859e 0x42e1f185b481af 0x1c2a091c3071581 0x246c004414f998a) (w 0x626226885f11d6 0x5b42898b0b18a1 0x5b6004814502e2 0x15e0eb80570e79))) (q (q (w 0x1c3a0e0c74d0191 0x10642f584751186 0xd2c3ce862b093a 0x146c45b848d0b3a) (w 0x160c35f836b0de2 0x2c2c00d801d00b6 0x125c1a541cd80ce 0x3cc26a869b0ab2)) (q (w 0xdac00d801d0006 0x1a2438781c70d7e 0x19c45b805b0dea 0x75658586f10a36) (w 0x1c32106c6290b5d 0x71c38881d50fae 0x19c35f836b00b6 0xd2c24e88c283ab)))) (q (q (q (w 0x1bd4344870f03aa 0x22dc00d801d00b6 0xdac58586f10a36 0x7360e680670d7e) (w 0x40429284ed0205 0x1e4419e870f0d02 0x1edc05788650e16 0x40c17f410186d6)) (q (w 0x13b416f84cb0e22 0x14942f5835b0296 0x1a04315841903ba 0x123419e859d0f3a) (w 0xdac378851b116e 0x10c02080630d7e 0x16c58581cd0012 0x754344870e83ab))) (q (q (w 0x1afc45b81010dea 0x2403180430082 0x146c58586f1039a 0x170441b404380b6) (w 0x15942e541018e96 0x7561b0874e839b 0x7dc40885b10b1d 0x29440a4850b03ea)) (q (w 0x16640358bb7119e 0x229a10dc0010b62 0x403581390382 0xe0430d41c18b2e) (w 0x1b0c097808e843f 0x10d4244412f8dca 0x36405b830c8473 0x15dc1f083df0c7a)))))) (q (q (q (q (q (w 0xe0449a85e30f2a 0x11c40b942718446 0x5ce2578d190b12 0x89456682a30451) (w 0x16a42b284ed09fe 0x173c35582bd0b4e 0x9c437a42298702 0x1c4c3868229085e)) (q (w 0x68c23842298e16 0x16c40fb81f318aa 0x112c11481488543 0xa5c13e8295089a) (w 0x9c438942298532 0x9c621786f50e1a 0x5240e781cb0b52 0x1c1c15242a38896))) (q (q (w 0x180c37a822315aa 0xa8c2e785e30bf2 0x1c2c13e85b10452 0xa5c14a8001089a) (w 0x264c0b942298532 0xa5c14c82290b1a 0x11342d886d10002 0x4d442241738dfa)) (q (w 0x23344d68a270616 0x2e8429a84710922 0x94c1538257192a 0x11342d882050292) (w 0x8a60c380010896 0x112c1468271054d 0x72c202427184fa 0x9c414e8149188a)))) (q (q (q (w 0x8a600081870452 0xa440b382a10291 0x2e5c26c840484e3 0x9c414e8d091526) (w 0x21ac5ed42a18b62 0x1f6424c806f0012 0x63c0c6813503ee 0x1fac14e82d30302)) (q (w 0x9c4000844d0b62 0x636000844d0542 0x16c40f984d9032d 0x9c61d6839a831f) (w 0x289c26c84c51199 0x28408d80dd03ea 0x5b4226844b0b62 0x1134591818f02d2))) (q (q (w 0x5b60a381450002 0x2840db811b03e9 0x63e00085b1000e 0x16c408d86a91861) (w 0x4bc10f87108543 0x7ac454811d026a 0x1134385844b036e 0x2c2c0fa412f8002)) (q (w 0xa8421785b1025e 0x2f4c0c78001028e 0x954138816d1a32 0xa9c12b824b192a) (w 0x6340a3828d04a6 0x112c2d880010452 0x5cc368844d0e16 0x1ac453412f8dfa))))) (q (q (q (q (w 0x2a4c0d6847082db 0x2e1a0b9c1871a12 0x289c4668a770a6a 0x16c40aa82a7192a) (w 0x1fc40758253028e 0x38459081ad08e2 0x112c22682970fe2 0xacc39041558002)) (q (w 0x122c0a4418d8f42 0x5cc08d818d031f 0xae20c6c1550002 0x634000817319ea) (w 0x40b9815515fe 0x69c5eb84fa82ab 0x12cc65e84710a96 0x113422585b10bbe))) (q (q (w 0x4bc0aa86d082e7 0x55625b8148825f 0xb7c4c089b90291 0x10bc385862f149a) (w 0x5242a786c8831b 0x42cc89af0352 0x11844dc815506c2 0x15d4217818d0c92)) (q (w 0x2adc245844d0002 0x12540a441558002 0x2bc42388623031b 0x16c40b98c05095e) (w 0x5543934173889a 0x1d1c00081730896 0x4e410d81c082ab 0x290c2bd818e82e7)))) (w 0x2adc0aa83dd0b2e 0x1bc29541558002 0x2604073886b08e2 0x39e000844d1486))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(5,121510666362994),(6,15090940898555117887506),(10,1004399485672038535),(15,14429937839),(16,891808944627974279),(18,13356478657134496407594),(21,16174653495),(23,1585329197416120397),(24,1035949972367917177),(28,193520154116173),(30,75264524646610818211381424),(33,102814136262769),(35,1121528813870317737),(38,8486502173640662081680),(39,70730646931578211273465906),(41,136903963091101),(43,67101028349899893801099311),(44,111611974221965),(46,9664430112),(50,15503646766),(59,616559428421391619444459118707),(62,1117012564825276509),(63,12766128769494864846874),(64,435806883542358030672054009992),(65,842273747176341672),(71,6174277649),(72,9150566931046450462752),(73,102816619495563),(77,8671010163816297185394),(81,132502896590993),(82,1085463728873414798),(86,65893393960006309677047957),(87,118210050842758),(88,14966775855),(92,98967926169768),(94,1035911484024758359),(99,7969714099905478402183),(103,100065759387671),(107,1121523315305422962),(114,842269348122902642),(115,75264155671178252521775219),(116,126458199097358),(118,127008291610738),(120,120410215088275),(122,8634062617631083839635),(128,8338914727845095194738),(129,1062978718233084019),(132,8892402629447102709940),(133,544997684231725112),(137,1080949682677350433),(138,846779546564911218),(145,1071983719471456422),(149,193522167259168),(150,119857236893723),(151,1040454121885163544),(152,5905784849),(158,111234457600773039487164461),(160,129208120270962),(167,14362542169),(170,616563963258292252904719802400),(171,9187564045974623625361),(173,8670811988390866919538),(182,96217603448977),(183,9187577545776241746090),(185,75263860491746227382329489),(186,11142090152090762821673),(187,891425031574052344718489616454),(189,284759156212289103443089768486),(190,931039717331005828323848421448),(191,75264524664630714949877934),(196,118208238690449),(198,596758131850855834395933532332),(203,614090803558139192279955792038),(204,463903200903553035),(206,1058472368484507787),(210,842273746907775115),(213,1071959527732404363),(217,1058470172212813997),(220,119857237065760),(221,1932092074401251350),(222,100953940049995807582715918),(227,129202213937266),(230,115456573587507),(232,75264524538506283131994285),(233,1540297599927115798),(234,14026473504),(236,104584406231583161454248006),(240,596759038655833440422230089897),(243,318540521241779764648093302042168820646002),(246,12550840467),(248,1117012560395837527),(262,335),(265,71939572589096243238879400),(268,17833685210871661313736710),(270,837770147146031219),(274,63779392602162),(275,71031291772857637833588850),(277,100617462112370),(279,102816485367922),(280,1121528264047124661),(281,102816619585650),(282,100617327632498),(283,9003065053099081228402),(284,517963990765625373),(285,115461405974642),(286,819754100241612915),(287,14831779872),(288,58829979648070),(291,930967483754975380807849967688),(295,102816619602077),(296,69521425964112830652268659),(301,62870636662092568835793031),(313,463044889579901707345624088729),(319,9187577559522553233577),(321,12765664862997775466522),(324,9187496482084474241138),(325,75263971163203469512474738),(339,14765465781),(340,59380809293866),(342,136903963377778),(343,96218006110353),(347,8338932741693915963506),(362,220457719136328),(369,1504261105520877582),(372,1085494517749383337),(374,136904768463029),(375,108207494967663784778072111),(378,87971467477131),(379,4243233054552609906714),(380,8892371099301103132841),(383,1058472919313989746),(388,75264487744112170787782809),(392,72846562074686396581355654),(396,8228225255655572308142),(402,3357685765020355543046),(403,9187473961886441472114),(405,8191345281055344517259),(407,128657693294795),(409,950359589014364275),(410,193521630511136),(411,1630361895557636173),(412,106397794961004555527651398),(414,413),(415,120411020517490),(416,1121528264315601077),(417,72846562349440613970485414),(418,1040455770481967273),(419,128102769434758),(421,62129386946608),(422,55617229250801190030164104),(426,842273747377684633),(434,1585333595194130464),(439,4464625538324551630880),(440,9150666050929243381894),(443,1085470326950109358),(446,604181540218852525506794217586),(447,213311497658440),(450,851283145454321821),(451,121510666264714),(452,846853145309220565352855535686),(453,118211795902578),(454,120410819158130),(455,103916399558813),(456,117112149532786),(457,120410953375858),(458,8080642294216769265798),(459,1053962167290355738),(460,120410684416114),(461,981902380739747955),(463,963886882650996851),(464,981901281160478835),(465,224306345467980),(478,8486520188039171563634),(485,120959903695019),(486,126458267320474),(487,8486322008206566809615),(489,16106881112),(491,124258908258418),(492,7748434218219788238904),(499,12618117929805699014681),(503,481941791085092944),(504,119311441690777),(505,16443154546),(506,8523400165387843002538),(512,71939572589095693147291782),(517,97863179329587),(519,71939646596776408078753966),(522,1099002568859426930),(523,129754990026866),(525,32342123342433154566053902),(526,8670811987839701573747),(527,1117025211356913779),(528,1504258906229702670),(531,517946396431958042),(533,67103463626397585247453299),(537,1932160244524965910),(540,3431499767861029175324),(543,136903291977842),(548,1085496717980967130),(553,9003029023752843591794),(554,1121525514999611506),(555,4169428079252425007121),(556,193520221225040),(557,8892375601248845799566),(558,193520221224992),(559,1058472920589369458),(560,193519952724000),(565,4766938252561950457015919296176242),(567,15436898419),(568,15705333875),(577,120958896480365),(579,1121528813870227632),(580,4243165518152532975645),(582,432),(586,72846451641950175097118889),(593,8892389113697733558444),(595,8486502191235264348343),(597,14631010397),(598,8634076146022420430995),(600,136354006147224),(607,69521020050158875686846579),(614,1630362445917470811),(615,13355929156955920621615),(617,1085496716772671633),(618,1053962723422060682),(619,842266599142613106),(621,999895335282385035),(622,120407261847686),(624,8781708649256550039720),(625,1062978719843836079),(628,102816686727282),(629,126458266804338),(632,109411956121223638827786285),(633,1085463729074946190),(634,75264524642104469267742834),(636,581901339926824181354634535080),(640,8781708637711677890730),(643,75264524673627467636146349),(644,616567892267205999351838343282),(645,98967926202513),(646,136901480063142),(656,517963990832963606),(657,132506923434160),(659,826971452515142071625730637838),(661,1058448728514699406),(662,12550750365),(664,8154379716069413822612),(665,846743254090383385),(667,72846377854976078946623630),(668,1085497267535347881),(669,12550815901),(670,136905640812658),(672,134155586650226),(674,1121515066619011186),(675,1022573837773095336522956595222),(676,842271545871089778),(677,129205234262155),(679,127005338443921),(681,1966161),(682,134705409581170),(683,707149264137044102),(685,100617461899378),(686,16712114290),(687,16443416690),(688,999919527356244051),(689,122056529387659),(692,6936818041063652671602),(694,9150666050924544720928),(695,1693419988130267224),(696,136905641074802),(697,3247018814125625311254),(698,6174736416),(699,30790016974870),(703,8633918500243380584595),(704,136905037152370),(705,102816619479154),(706,13872496542763753201720),(707,544983387359035417),(708,1121528813870252208),(712,1121511768218574962),(717,75264635254997320633229446),(718,428),(719,837770147750010995),(726,1099008064873668765),(727,424),(730,544997684231733304),(732,66528238829624),(733,213856219643910),(734,71939720181062681064751242),(735,213308745809960),(736,124255217016946),(737,224851335921670),(738,1842038771873669164),(739,124257498996850),(740,9187559539073642471538),(742,3547451),(743,420),(744,100617461899411),(745,842274297670369415),(749,1080992566047318130),(750,218256548134952),(752,216059672625224),(753,416),(754,1085463728604979342),(755,3350823),(756,9150584977888942637208),(758,1585399019894145056),(759,463901001343385614),(760,75264524642103368145567896),(761,1080943082385825830),(762,3383607),(763,132506923581610),(764,3449143),(765,75264524642109965081100456),(766,3449175),(767,3547447),(768,8486502191233452327059),(770,136901614207129),(771,1103511113872875695),(772,589330187723301519778324537516),(773,1693419988129865753),(774,589328978649876424613101191302),(776,9187577544676797251736),(777,8338910223695779127410),(778,3187043),(779,896319142465953906),(780,999887088743694470),(781,58830046847058),(782,222656742391880),(783,842273745229897842),(784,224306009833544),(786,102816619380850),(787,481918149437308975),(788,3481935),(789,3514703),(790,3187027),(791,3383639),(792,111833681612742123957444658),(793,1085498914118000787),(794,111834272426527470155358258),(795,3514711),(797,3383643),(798,3416411),(800,842273197487636595),(801,3514715),(802,120960977551514),(803,13872496542763753201751),(805,136903896244412),(806,66526628208720),(807,132502896615563),(808,1585333595462623264),(810,8892172917275381571719),(811,999919526350282887),(814,129205167079563),(815,101167351881842),(816,3449191),(817,359),(818,136901479964807),(821,120410818887794),(822,67103352950421348783612042),(823,3416427),(824,1085468127255666827),(825,3481963),(826,120411020517523),(827,120960977551547),(829,1040433780785995891),(830,1121516718302879858),(831,9187564036628237844594),(833,1035943925054292115),(834,122056327979153),(835,1040428282691068039),(836,463901001410535438),(837,12282372265),(838,968376736503914610),(839,8486502173640662188179),(840,9150670557278187004109),(845,8633918497494601515146),(847,4464634531778367258656),(848,999917328870465671),(849,1053958323832209555),(850,4746653365566915367323706623213582),(851,1117019166324744326),(853,3449203),(854,9003029041347177382002),(855,1121515066753458290),(856,116010826260627),(857,1053968764359983142),(858,517970588104065111),(860,1035948875272872070),(861,66195625441946407068024947),(862,12987345585943169695802),(868,16107307089),(870,124259378307186),(873,136353804386393),(876,1080981568514555993),(877,1058448728581857422),(879,837755298839748666),(884,14429134931),(885,1080949678381727772),(886,120406926311558),(889,9150639005139001606187),(896,97318524026896),(906,1121525515335147634),(911,1117024663345430617),(920,120958292951208),(924,986406529921523826),(925,67103463626389338171990131),(927,183626025746502),(930,1121523313090437255),(931,7584022560),(932,1121524965713928361),(935,5906235424),(936,13577348635934461386769),(937,517972787932479526),(938,12282380457),(939,66527433523256),(940,114907086028887),(941,14698127513),(942,8191340745016902631563),(943,9187528014428355649650),(944,131953543487632),(945,7464226349789387355817909219360840),(946,1058448728514674830),(947,91277847448039477437923375),(948,101167352111239),(949,74962256325246109491781767),(950,846779546565165170),(951,1080983767806247005),(952,69520097640890996618215539),(953,837770147146121331),(954,11142315338119512449038),(955,1121520564580032626),(956,122060220801225),(957,8892402629446565486765),(958,1040453574210543783),(959,134155184070824),(960,16375980203),(961,132506923630800),(962,6899902034917157068915),(963,1121525511442636914),(965,69520097640890996618289267),(966,75263971199249311713402994),(967,3514721),(968,508963388580306958),(969,3357703783266283421725),(970,517964540790104090),(971,86322065850502),(972,10537361542),(973,3481903),(974,3547439),(975,8671010145125203771506),(977,14832853192),(978,9150688572223633391731),(979,136901480038553),(980,213310893555784),(981,122058341351571),(982,136903694680178),(983,1121517265575280754),(984,122060489056398),(985,1117024657037000736),(986,102814740201606),(987,12550627462),(988,579424553153906724231464738985),(989,136903963025522),(990,122058341474443),(991,10201538649),(992,136904365719666),(993,414381198463688733),(994,14698152083),(995,111829881547431942942285874),(996,2892111),(997,6789122481387425915016),(998,120958427046002),(1000,136904768684146),(1001,122056327962759),(1002,1085494517078286505),(1005,126458199212114),(1006,13208413754460270542886),(1007,6174670880),(1009,102816686727315),(1010,1085498366644265136),(1011,1071985917487980717),(1012,122056328036505),(1014,136905036890226),(1015,69521462695449952620183705),(1017,16040878255),(1018,1918659564040838266886),(1020,13208332681418425950255),(1021,3416435),(1022,11142315338119445266446),(1023,13208697519719702085702),(1026,55616786528941771397922950),(1027,299607785746815195682787483658),(1028,120404644347993),(1029,1071985919098314891),(1031,136904768422002),(1032,435807790716356108556700885127),(1033,36574175471421786637598734),(1034,1032508487927246966222481711130),(1035,134156593750236),(1036,999919527894008008),(1037,14765433011),(1038,1121511768487010418),(1039,15839494325),(1040,1071960626908471438),(1041,1071952929991499918),(1044,13355929156955450859567),(1045,10470162465),(1046,1121526064285810802),(1047,122057536045191),(1048,1085497268072218825),(1049,120409074057386),(1050,1085496717980590253),(1051,120410952908914),(1052,8191183131674529734770),(1055,73753330415550139303633010),(1056,14698045582),(1057,108208048433037489553850406),(1059,851282596235452572),(1060,11585379528291274678314),(1061,8043618181886061543559),(1062,102261762416683),(1063,128658296430691),(1064,121510666264719),(1065,1504319930198515729),(1066,136903694557298),(1067,481918149437284378),(1068,589330491615121019353628369010),(1069,124257364779122),(1070,981870490338132000),(1071,118208238690451),(1072,136903963148402),(1074,842273747041992818),(1075,15838453821),(1076,15839469781),(1077,119311374540934),(1078,16175128798),(1079,11437373171306787553299),(1080,1058467972921270426),(1081,118208037339289),(1082,1099010266179010764),(1083,71939720392737911536476329),(1084,120958829699181),(1085,12322933999129271164942),(1086,1058472916428152946),(1087,999899734335611001),(1088,1058448728917401757),(1089,117110606110834),(1090,1121520564311597170),(1093,10470228001),(1094,1040432681274458250),(1095,9187496483181703692402),(1096,66526292607008),(1097,74962293205220706565341299),(1099,27506272503542194532073478),(1100,1085498363892015185),(1101,1121525515335155826),(1102,8523206506205483950226),(1103,50033148035101),(1104,9187537021625127215218),(1105,26391433527334),(1106,122057535987857),(1107,84672664182926),(1108,84672664182923),(1109,202317723697256),(1110,4243233078744013266991),(1113,56630755123222),(1115,131951059410991),(1116,9187559539074112217202),(1117,14899429409),(1118,8191336271652905345139),(1119,950361788238839923),(1120,1058448729051603058),(1121,1044962120431878259),(1122,1121523865060974759),(1123,579423041849184339849221587059),(1124,136904365981810),(1125,58830449360938),(1127,86321931640974),(1128,6899902032168378056819),(1129,981904029939548275),(1130,1121520566325100658),(1131,1121515066552057970),(1132,481917599077490714),(1133,16175161566),(1134,1004403333962997902),(1135,100616455217266),(1140,1504264404861640778),(1141,122056327962763),(1144,1504321037227212880),(1145,1630433372470599754),(1150,981886983818403975),(1151,1824007880823758854),(1154,1826906),(1158,1540278906819895321),(1159,8781442908838840983698),(1160,6973684503214724161680),(1165,122056529289351),(1168,14698111110),(1169,9187559541275551695048),(1171,71939720181063231424790694),(1173,132506923532469),(1175,999917328870269063),(1177,1949911),(1178,7584055384),(1179,14497276114),(1180,118210050629785),(1181,14832697501),(1182,8892393620046274076817),(1184,132503232192657),(1185,14497276102),(1187,1103484725190959258),(1189,14497275975),(1192,12619077197077225750535),(1196,1504258906229186574),(1197,124256962101362),(1199,1053963273782313164),(1200,183624683593798),(1202,1826902),(1204,120960977551494),(1207,15772475614),(1208,1058467972988493963),(1210,57495885367837220009859228409597673478),(1211,127008090284167),(1214,132506923507916),(1217,1540287703315832914),(1220,1666466566462398514),(1230,130304208887976),(1231,134156593627341),(1234,1121523315708190921),(1235,136905572950073),(1236,132505379938449),(1237,136903762043084),(1239,136903761952921),(1241,1071985918696046765),(1243,129207381745837),(1246,132505916629165),(1251,102816619479187),(1252,1085497264380387409),(1255,8523395662338441085066),(1256,129207381631133),(1257,15772475607),(1259,1121528812863414441),(1263,13758734493),(1264,103371644061172647422779414),(1265,136904701305001),(1267,842273747645841542),(1268,225331384385906642157557702662),(1274,999919527893639322),(1280,1067475172176052429),(1283,1121530462130856089),(1293,1121528264047395029),(1294,11142315338119512449041),(1296,900817241917956230),(1298,1117025214511390934),(1299,121510666248348),(1301,121510599155912),(1306,1751928294405693446),(1307,74961296945909645939253396),(1309,16175054954),(1311,1504264404861640718),(1314,727942899128487870845396770822),(1318,12618090910408166268998),(1321,136903963148469),(1328,8892389113697934983342),(1332,1058448728716075162),(1334,102816485294234),(1335,120409073991837),(1338,10201727009),(1339,842269349062525062),(1340,1058449279075868826),(1343,981904030141407378),(1348,8670987650769452613770),(1352,1630362445917298730),(1353,1040428282691272873),(1354,103366643761299),(1356,999919527893991578),(1359,1117025214175502509),(1360,1950085030084952078),(1363,999901931882307729),(1367,1035949974516023439),(1371,127005942538415),(1380,1098998170074448028),(1382,111829918476942290041921591),(1383,6899906528621179781254),(1386,11437499272096421175334),(1387,128108004565193),(1389,72846451619420630209118346),(1393,14698496157),(1401,15839232093),(1408,100617260753031),(1409,1085463729074913426),(1411,122058341245070),(1413,11745247375),(1414,122058341351558),(1416,968389381021966478),(1417,136351656902713),(1418,102816283992218),(1419,8781690634858845749382),(1421,14966120519),(1422,15436791879),(1425,1099010266178748588),(1427,122056059527303),(1428,1071983716048068679),(1430,995415378779332754),(1432,999899733731573907),(1433,71937949244090909535092874),(1434,1071985919098577069),(1435,129207784300717),(1436,8781492448434943377550),(1438,15772401839),(1441,532370438769445160685260710023),(1442,15503966383),(1443,1085494518353567920),(1444,101717107974310),(1448,132506923630768),(1449,71939572602610340723024042),(1451,1504261105521393678),(1452,122056529387667),(1454,118210050654355),(1455,851283145991192733),(1456,122057535996039),(1458,14429667470),(1459,8670987648018593210506),(1465,8191138079734263529606),(1466,16175194339),(1470,62870636635070971071570062),(1471,6789199049178630791316),(1472,102815075819662),(1474,134154512908402),(1475,8781690634856295686279),(1479,1558374128561045530),(1480,1067475718978773158),(1481,193521630543904),(1487,80274080784518),(1488,134156593750204),(1490,1558304301117038618),(1493,131957033476281),(1496,132505916514461),(1498,16643727447),(1499,1071984816164249742),(1500,131956025802833),(1503,119311374590104),(1504,120410952958099),(1505,1504258906229432337),(1507,1949915),(1509,16175055023),(1514,13208337187767973240879),(1524,999900284628238483),(1525,1071953480082784395),(1529,828762948495360138),(1535,126458267320454),(1537,1085498367650693293),(1541,101167351849095),(1542,136903225057464),(1546,136901614297260),(1547,102816485359770),(1552,8523413698176957669511),(1553,101167352111273),(1554,100617059377305),(1555,846779546028318867),(1557,66526628151328),(1559,66526359715872),(1562,1085495069049110694),(1569,842274297670393994),(1571,96218006110343),(1572,122058341351581),(1575,13208337187768711438383),(1577,8781708649254805168267),(1578,8523413698179507732623),(1580,1121530463808970936),(1586,117661771554950),(1590,1558295504352665629),(1592,9187577559522083152025),(1595,14314948153214964662301),(1596,1085469777194246313),(1599,11437526291494759424041),(1601,10738679823),(1605,950361788171845811),(1615,1121528264315543731),(1617,1085497268072161425),(1622,136901480013993),(1626,9664061455),(1627,13208332681419566800943),(1628,981904030141407387),(1634,10201276503),(1635,9187577548526832779416),(1636,9187564047073396727953),(1637,8781492448434943303822),(1638,119856431841361),(1639,8781474434036165386382),(1650,101717107900569),(1658,12685107368),(1659,134702188298408),(1662,6789217058629136621704),(1666,100617462104217),(1673,8634098644228005576842),(1676,132506923270320),(1677,1121530463137497257),(1678,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63e24a847105f1 0x314064831507f9 0x9742be8c17022e 0x6a60a3844d19ee) (w 0x14ec12f83bb1591 0x70616385a70896 0x308210dc0ef0f09 0x8b400481690686)) (q (w 0xb1c0d485a50382 0x55455b821b0b62 0x11c42268001031e 0x5240b48b028353) (w 0x25c06241c1800a 0x46c08c8b1511a2 0x81405184f30622 0x6a40e08149033e))) (q (q (w 0x40c78ab70b62 0x5a43b241a9889a 0x29b408d80eb0012 0x6a43bd81ad0292) (w 0x113422585b1031e 0x6a60008ab70436 0x1dac0b4876508e1 0x85210fc5b100de)) (q (w 0x1ac08c81cb16fe 0x6b42d8876503e6 0x46451b42298002 0x5243f38b390662) (w 0xaec04b822902be 0x240758a9514da 0x113422585b1035a 0x33d454a42298002)))) (q (q (q (w 0x97600081eb04ab 0x97459c81ed0291 0x65c0af800901d6 0x6a410f822908e2) (w 0x86c22685b102aa 0x220aac001156e 0x410d81a99702 0xe3c54a41ed8252)) (q (w 0x1ac0f58b0b1056 0x40af816903da 0x38415880ac83db 0x6408e80b9018a) (w 0x2c5c0fb81f901ce 0x7b462a81970936 0x2adc22585b108e2 0x554094844d0002))) (q (q (w 0x29e40738b5e8033 0x46c114882b0ec2 0x1d940f9806f00d6 0x640d681550b62) (w 0x2b60008ab70436 0x57c0b482550011 0x86c00c81ad015a 0x20aa00cc001156e)) (q (w 0x6b40a480a31102 0x2b622585b10ef6 0x3845368b5f0571 0x472073c0a31056) (w 0xb1412f822d1616 0x407089470156 0x2e1c00441ed8252 0x20ac035820b1702))))) (q (q (q (q (w 0x39c0cf814903da 0x640c780ad08e2 0x2adc10d81550252 0x11342d886d10002) (w 0x192435e4019825e 0x1b8421a833d0912 0x113405d80190e16 0x1b82056c135120a)) (q (w 0x2414226870b0472 0x3140918a2081cf 0x7a458580a70192 0x55600085b100de) (w 0x7e40b487990239 0x42d880e702aa 0x1bf405680bb025e 0x11c2073c0bb0032))) (q (q (w 0x5560048b17035e 0x63e05d80190df9 0x33405580270171 0x2ca42a840278192) (w 0x173431c8693149a 0xf7437a82230556 0x9c0aa41e98702 0x7a4064809501f2)) (q (w 0x16c408e80d1008a 0x1c2c0978ab70896 0x241422680bb0032 0x40f281e3032a) (w 0x9e05680e7031e 0x9c0668015068d 0x2adc0b98599015a 0x5605d812f0002)))) (q (q (q (w 0x1c2a073c5b117d5 0x63e2268155976a 0x8c0664015802a 0x5a40fb80270272) (w 0x4bc00085b100de 0x20ac42e41e38176 0x39c00480a703d3 0x2b401380150192)) (q (w 0x2ec09780010896 0x254004401583c6 0x1ac45380c9008a 0x40f180150272) (w 0x1bf200ac0bb025e 0x1160ca80d1084e 0x7ac06283470931 0x4d446780a700d6))) (q (q (w 0x7a204ac0010b62 0xf7437a804502da 0x640978ab7002a 0x78e000844b0176) (w 0x78c07380950011 0x1140b680ad004e 0x1bd4226801910d6 0x4bc0008ab7002a)) (q (w 0x33f442540158176 0x9c28581390046 0x54037816903ee 0x4bc00085b10896) (w 0x7e200ac0bb0032 0x1e5a022c06f02d2 0x205436e4095919e 0x1e5421786df086a)))))) (q (q (q (q (q (w 0x229c06880950bc6 0x4bc55b81f5004e 0x2ec00c870b120a 0x400a8045089a) (w 0x1b42ab40958b62 0x40358119100a 0x39e3c986ea815b 0x78e1fe848705b9)) (q (w 0xedc37e80e7168e 0x39e385838107ba 0x2a40a489b308e1 0xc2c00483310922) (w 0xd1c01682d7144e 0x2b441580e7019a 0x4640138a93100a 0x11404a806d00d6))) (q (q (w 0x4bc00c8905002a 0x113422580bb0002 0x2c403240158b62 0x59c5a48ab68033) (w 0xb61b486be804f 0x15da04ac44d029d 0xe0448640a9819e 0x18dc37a86d10e1a)) (q (w 0x1c2c00a844b0b3a 0x89200ac019089a 0x112c3d840ad8702 0x4be0dd859c81cf) (w 0x139a0a7c8910e2d 0x1e6c2d741bb89fe 0x7d621782ac83db 0x2a8210fc13509b5)))) (q (q (q (w 0x8a6451848d079e 0x189c2dd82bf18ed 0xbdc11180d501a6 0x11b206ac14d02a2) (w 0xde421f414d8ebe 0x15dc31b82170792 0xd7211cc0b30b3a 0xf740fa42558a4e)) (q (w 0x51c14785d284bb 0x2cd41a2814884bf 0x50428b81ad10b6 0xa8621d892284e3) (w 0x25c2151c46d1191 0x8240fb42a58896 0xac636686ac8557 0x1574156899f1355))) (q (q (w 0xb1609a811c8567 0x52216bccf70f4d 0x269a12fc25f0cca 0x8942bb85210aca) (w 0x145c0af82aa860b 0xc1e1c285688557 0xc2e263884f1195 0xc363e988eb0011)) (q (w 0x4b43e1886710ad 0x1ff2096c4030dc2 0xc3465a835f08ee 0x18ac3ce84ed025a) (w 0x167424688cb0552 0x11b41de80b10e1e 0x66c18581d7098e 0x2c159430f8646))))) (q (q (q (q (w 0xc36342830c8567 0x2f5218ac1370311 0xc5438583ef1392 0xfbc0c4870a8663) (w 0x4dc19887130a3e 0x173c33085ef196a 0x228c0fd82a909da 0x1c3c18786f502a6)) (q (w 0xaa4276812d0336 0x1f0a096c19b0646 0xc8c20186e10956 0x6261cb870a826f) (w 0x3cc187c067024d 0x2ce453681488663 0xd0e28a81ad0a56 0xd161ea83b30bd1))) (q (q (w 0x12ec53f839105b9 0x94c176823b0b2e 0x2edc40742538a7a 0xd6e0c5880e85db) (w 0x9f414982390de9 0xf74368870b101e 0xc6622683190626 0x15dc387827d1a35)) (q (w 0x2c406786f51166 0xeac1da8b85042e 0x113438583dd0632 0x50c0a288d70de2) (w 0x30342b883fe8633 0x60c0c080870b2a 0x81c0358bb703ee 0x4a422685b114ea)))) (q (q (q (w 0x23140fb436d8632 0x29d4103806b176e 0x81e2d8831906da 0xa642d8806b05d9) (w 0x2c2a176c2070002 0xc6600081290f96 0x29dc00481af03cd 0x7dc41188cf02ba)) (q (w 0x50c0a2844d0b62 0xc641a3880e82bb 0x20ac656815d00de 0x81c000829905da) (w 0x6be103829906b6 0x1bc08d84d70011 0x2020f3c6db035a 0xa4035813902ba))) (q (q (w 0x29c16940298286 0x13f400480c50b4a 0x26bc0f380210232 0x62c0c28bb705e6) (w 0x157440783fb0322 0x16c4450819d10aa 0x308c0a18145089a 0x21da010c2990002)) (q (w 0xfe4356818b029a 0x16c442a855d101e 0x40108299089a 0xa2c3a4880e8043) (w 0x248c0ea827e8103 0x16c409183ff0766 0x21545df83dd035e 0x8404081810aba))))))) (q (q (q (q (q (q (w 0x11341444123889a 0x534091846c829b 0x2a437a412390aa 0x8413e82930e16) (w 0xeac21f8217089a 0x313c37a40a990aa 0x12742e786610e1e 0x22e40f986f104f2)) (q (w 0x21a426c80a9101e 0x17240a684630b62 0x2efc091897d08be 0x2a642a844d0042) (w 0x9ac1bc8217087d 0x53631785f50792 0x534324855308c1 0x113438580cf0dea))) (q (q (w 0xc4c407827d0526 0x48c4be80a907fe 0x113442a83dd177e 0xac2010c021035e) (w 0x1a145b940a9889a 0x37606e8007000a 0x186030805f0b75 0x1c9c00a86b50e5d)) (q (w 0x92405641238896 0x28ac280414d8486 0x1e04193846d0626 0x1eec20a880f0f5a) (w 0x2cb20c2c5b10aba 0x9dc5c282a7013a 0x24aa0c5c3f30456 0x1dc13c41af8892)))) (q (q (q (w 0x75616582b880ef 0x2d5c1828a3506fd 0xf1437c87330826 0xfbc31e862905ce) (w 0x113c2f185af0482 0xf841f1861b0646 0x159405641e78702 0x1c0c30282230b2e)) (q (w 0x6745448b670346 0x11bc36a872d0e66 0x1134385844b002a 0x18f43148974815b) (w 0x178c2d780b5016e 0xf7405682e5025e 0xf7c1f283e107c6 0x1c2c00a81e70702))) (q (q (w 0x562056c6f5089a 0x5dc250801313d2 0x19a4234847908fe 0x188430e85e70cb2) (w 0x76418e832305ca 0x4bc31e86610c52 0xf8c2f185cf0b5e 0x75c17283df07c2)) (q (w 0x4e056844d0e16 0x7e4364805b04a9 0x13e405c82050406 0x164c2cc82570292) (w 0x11e423f849d0296 0xb9423985b108c6 0x8422a844d0e16 0x198423982a30896))))) (q (q (q (q (w 0x1c5c2d786290b9e 0xf7400983790706 0x113438583df07c6 0x3c1364013815a) (w 0xcc0b9889704fa 0x13d420886c90db2 0xd7c1b08363089e 0xf841ee873f06b2)) (q (w 0xf041e1844b0042 0x173c2fc85e30c7a 0x186a0acc44d0e16 0x5640b9c3dd03ea) (w 0x1c4437a820d0646 0x141a0acc0ad031e 0x1cfc1b0872f040a 0xde41e088d50482))) (q (q (w 0x834191814902e6 0x1b54396846d0a8a 0xf942d883dd02b2 0x84009844d0e16) (w 0x56622580ad031e 0x13e40e581cf0fd9 0x226c36a85450292 0x4c0c7802102b2)) (q (w 0x112c1ee83e5015a 0x14fa009c44d0e16 0x16c410284f3133a 0x85c2b28540815b) (w 0x4c0008cc482b3 0x4e482844d0e16 0x43a0b9c54511ad 0x37c410804b065e)))) (q (q (q (w 0x1442d8806d026a 0x1c6a025c0010342 0xf8c1b24051817a 0x2d9c4058784817b) (w 0x21e4154410f8b62 0xcc06d80370d4a 0x10d41bf86e70b76 0xa0c1c0861b085e)) (q (w 0xc8c31589510c86 0x18dc3918a4d05c2 0xde38d872d0b3a 0x22c01b83c503b1) (w 0x190c141862b0702 0x1c8c38d83230b3a 0x320c5ab40378e5a 0x2784028844f026a))) (q (q (w 0x34421a86e7006e 0x18ac31b86430506 0x1c6c1c0859d0c36 0xde39687230646) (w 0x34421a82c50dcd 0x2434141840d0daa 0x1be42ce86370c86 0x1c8c226871b0702)) (q (w 0xf841ef832480a3 0x4bc1e380b7016a 0x1674028863706ae 0x1c6c1c0805b0df2) (w 0x422028c723089a 0x11bc2d8808b835e 0x5de2bc82dc8213 0x2220c7c399087d)))))) (q (q (q (q (q (w 0xf4a0d0c36103f6 0x59c46f41af8026 0x1dbc089845c839f 0x766094885e8227) (w 0x79e3e0895b053d 0x15da0f9c01f0de1 0xada0e6c5b9039a 0x113448d41f5889a)) (q (w 0x8360a287b8840f 0x452121c51310b1 0x11343c641158d76 0x7e00f8b428493) (w 0x1dea12ac3f3107d 0xe4c214426b8a22 0xa3c3588a7e84ff 0xe8a141c6af0b22))) (q (q (w 0x2d41e2800d12c2 0x9ec1158148801b 0x59459988dd0b3e 0x1792144c5b10006) (w 0x2134388406980d2 0xa4e41786188517 0xae2151c5b118a5 0x211a153c1c30396)) (q (w 0x16b42d283f50596 0xac60b38b910f02 0x332215bc5050291 0x83c17442c58b62) (w 0xb9e0a586b2841f 0x2e12176c2e90291 0x2e3a12bc2570496 0x22f44978379038e)))) (q (q (q (w 0x1d6c2ce8643089a 0x48406880671056 0x1c42033c129089a 0x1c3435f81c705c6) (w 0x234c1ed41c780b6 0x492179c44d1286 0x19e094844d00ce 0x19c094820714e9)) (q (w 0x81e22688bc80cf 0x7dc0fc81870171 0x2f0403380088173 0x4a43ae41878252) (w 0x47a0c3c187089a 0x11340c3882b173e 0x1bb40948bc100ce 0x61e03381291782))) (q (q (w 0xb7c1ae8a3b0aa5 0x1674315844d07b6 0x3e404e80d105ee 0x77a182c6f1030e) (w 0x18ac3ce835d0342 0x52402a859d091a 0x52c0b180c305be 0x2cc45f4868f07b6)) (q (w 0x4a418286f50ba2 0x113445286f10dfa 0x27449b83f100b6 0x222c415818701f2) (w 0xd7c191871080ab 0xf6c16f859d0c56 0x16c02a84eb10fa 0x1c3407c809d089a))))) (q (q (q (q (w 0x11340948125030e 0x15622681290242 0x20ac02a80630249 0x2202ac129089a) (w 0x11342b1806703b2 0xe8202ac0550252 0xfdc156409d813a 0x3e622683da8187)) (q (w 0x58e226838b07a1 0x19c094844d1619 0x1842df405580aa 0x61e27e858080cf) (w 0x1d1c1ae83dd1295 0x167431580550aa6 0x7661f587628343 0x77e3a788990ead))) (q (q (w 0x1a5c2b582450aed 0x443a942458c3a 0x5e40ba4011801e 0x5e60cf86f082eb) (w 0x692182c6550de1 0x12d43d141a581ee 0x5ba189c2ad0fa2 0x102a0b7c1ad0c0e)) (q (w 0x54c65b826f042e 0x18dc58e8a4c8633 0x11344b280150b3a 0x1be218ec70d012a) (w 0xc72192c6f70d6a 0x62c14f431d8896 0x13b437982a88317 0x134c29c86090e6a)))) (q (q (q (w 0x1f345d881491282 0x10d41b086cb0dde 0x15d43a78131085e 0xc9e2d8872b0f66) (w 0x19c454f87cd0291 0x2fcc389842f0956 0x6437887470aea 0xcbe13e865f0162)) (q (w 0x1d1c098870103bd 0x2c400c86f10ada 0xc7419385b1065e 0x1d540c54019812a) (w 0x113411984e90c4a 0x66225831d0032 0x4a408e82890f31 0x2c4378806b1116))) (q (q (w 0x93c0a4418b94ea 0x1ac667818b1996 0x29d42d880b10de2 0x6600c80b19116) (w 0x732045c1410115 0x62e143859d0866 0x15a2127c3430de1 0x1c5a144c3070592)) (q (w 0x2cc18e80950316 0x113400c870b0dea 0x62e3318cb68033 0x235200cc0190da1) (w 0x113414142c9871a 0x29a465c816e8507 0x8bc40e877708da 0x206c13b416f889a)))))))) (q (q (q (q (q (q (q (w 0x641478575085e 0x2cc4f04307812a 0x18dc183870b064a 0x113400a80950b3a) (w 0x134c09143078896 0x1d3c3a386c506c2 0x113435a80370262 0xb1415b853e864f)) (q (w 0x1b0c1b08bb91282 0x16c419381310e9e 0x544b28019012a 0x1eea15bc44b060e) (w 0x52400c8095047e 0x11344cf8252858b 0x10bc2a98a530a7a 0x6404a85750e9e))) (q (q (w 0x6401082c5056e 0x331a129c44b056e 0x8e63e6823904fa 0x11342ae82d10c21) (w 0xa6e0a4829b0032 0x8e2058c0b104a5 0x6429e8095089a 0x2c437a831d1116)) (q (w 0xa6c129844d0e16 0x222c18e80210162 0x66129844b0032 0x173c05985fd13c1) (w 0x643684095864a 0x2c627e881e8033 0x2ada029c93b00a5 0x5408440b3852a)))) (q (q (q (w 0xd5408741098896 0x85211cc0190002 0x16c4151880b1152 0x17440048019184a) (w 0x167c00c8c250292 0x400a846f166e 0x1d1c09142158032 0x85414dc01304a7)) (q (w 0xa8e226870b0212 0xa8c0d9844b0471 0x62151c01508de 0x85c3e342b7984a) (w 0xf8c0a487351a0a 0x415b844d0e16 0xb5c50342c58032 0x1c2c35a83dd058a))) (q (q (w 0x178c3fd8001056e 0x1ffa162c019089a 0x1c9467282e508ca 0x173c330870b058a) (w 0x2162c019089a 0x210a16bc019153e 0x52c02782e50aca 0xa543d38279042e)) (q (w 0x1c2c01b82c505ae 0x11342e786610032 0xb1600a82a30896 0x333216bc2951885) (w 0x6da183c74f0d6a 0x82c042803b8076 0xc1c09c806b0146 0xdc009874f06c2))))) (q (q (q (q (w 0xa8c00a80190002 0x6de22682c50e16 0x7862d8820903c1 0x1f7a0dbc44b036d) (w 0x71429f836115e6 0x50c10287ef0392 0x6400085b1036e 0x6a20dbc2c5002a)) (q (w 0x4e4035820b04b6 0xdc3a7830706c2 0xa8c22580130436 0x64000844d0e16) (w 0x6a600a81b7058a 0x7c439a832311d1 0x1e9a0dbc3e30e3e 0x6dc03bc29500ee))) (q (q (w 0x1674315801907ba 0x94c226870b006e 0x716226844b0e16 0x422682d7036d) (w 0x6ac4b287470032 0x7143898355028e 0x42d8844b006e 0x6a42ce862b0032)) (q (w 0x716151844d002a 0x71438581a90535 0x202c00441a9889a 0x5242e88b0b023a) (w 0x16c410a859f106a 0x6a4094801508de 0x47600c8001184a 0x112c08e81b30471)))) (q (q (q (w 0x18c208ec01508de 0x1d4c0a5827b042e 0x113422580370e16 0xdc58d8711002a) (w 0x47400a844d0896 0x6a635a870c823b 0x4762f187fb0239 0x14449a887b084d)) (q (w 0x167431587030e46 0x65408481230352 0x4c0ce810f1512 0x11bc00c80010896) (w 0x1bd4226870b002a 0x6a401b4051823a 0x1c2c00a844b0026 0x56028811d089a))) (q (q (w 0x59c146822b04e9 0x316201bc0150032 0x5400c82970a7a 0x4261f1836e80a3) (w 0x35a087c0b9156d 0x1eec4ef893b135e 0x52206bc0150032 0xdc15b81cf1606)) (q (w 0xea08ec01502ce 0x29410580851256 0xd84217813900d6 0x4048857510ba) (w 0x51c226870b0032 0x542d8808a8077 0x474009803a8117 0x105a01dc0190002)))))) (q (q (q (q (q (w 0x232c27684630b8e 0x22c38883230552 0x2940ca870d002a 0x401d882b00d6) (w 0x2b4176403b8032 0xd842a7806b0a16 0x64000809110ba 0x632091c44d0e16)) (q (w 0x48a0c6c44d04d6 0x401d811d0026 0x17040b641238032 0x2b422d889d0a6e) (w 0x1ac05281490bca 0xec091882b0a9e 0xee00a80190002 0x13b423184cd0e19))) (q (q (w 0x1f341678417082a 0x22c388801507e6 0x22e01d85e30cde 0x1134104820d05f1) (w 0x29c0358804814b 0x7043278009119e 0x6340528149053a 0x47401d81350116)) (q (w 0x169a01dc0190002 0x542e383f3082a 0x29600a81410117 0x207c045832311e5) (w 0xf4c21787110e1a 0x2942f1866f0026 0xec00c8001006e 0x73c58580b8806f)))) (q (q (q (w 0x542d88167156e 0x11ac0af809a814b 0x26e00a844d0f3e 0x4c056c4ab07a5) (w 0x401d8037014a 0x154c3a740b98032 0x5b602580088247 0x142c0a488cf0d0e)) (q (w 0x64000854f00d6 0x5a40b68148831b 0x91c24e849902be 0xb8402d8431119e) (w 0x2d5c22c803905be 0x1c4438687170482 0x1a7432480130b62 0x1c2c2ce862b067a))) (q (q (w 0x2e40c686c9089a 0x6400080a50136 0xde01d8037002a 0xe600a855b0031) (w 0x1a4422383ad0475 0x541f9892b1742 0x1ac0b885e48077 0x4094882b1096)) (q (w 0x26e01c81450032 0x2e8201dc0370075 0x5401d83f3059e 0xec236808a8077) (w 0x82468c403b806e 0x4135814905a6 0x522052c03b0032 0x24205cc2b7153e))))) (q (q (q (q (w 0x7841b089a91056 0x1c2c54f855f0292 0x405c8453089a 0xdc052846d0032) (w 0x249a052c03b002a 0x3140648183144a 0x1bc0368009014e 0xadc1048c7902ba)) (q (w 0x11342d88a9f0292 0x6409a8001002a 0xee01b803b014a 0x29601c8013015a) (w 0x233c1ce82570a61 0x1364109876100d6 0x169422284430bb6 0xfcc3e682cf0116))) (q (q (w 0x51400a844d0b62 0x6405581350072 0xdc00c8001014a 0x55405640398076) (w 0xa2052c03b089a 0x68c0dd40298a16 0x1ccc47481b70636 0x42d883e30e3e)) (q (w 0xdc226870b0032 0xbd41c340ab8076 0x13fc4e884e710a2 0x6409a85b10346) (w 0x1cd41b383ee815b 0x2e639587370e66 0x9f43b4865f0011 0x1ab42b280b90b72)))) (q (q (q (w 0x2ac056846d0096 0x30940a482d11106 0x1c2c00c8001002a 0x167431580a50072) (w 0x12e01b803b089a 0x2ae4c182e50671 0xa600a80290031 0x1b2438780ab0e19)) (q (w 0x18dc315833d0c92 0x204430640ab8b3a 0x142c467815d0292 0x12c00980ab00d6) (w 0x1c2c00080150b62 0xe401d844d006e 0xde00c80a5026a 0x1c1ce823b0681))) (q (q (w 0x249c3b0806b0b7a 0xfe42ca80a9090a 0x14f414b871500a2 0x542d881470a8a) (w 0xdc22680190002 0x12bc1028c028073 0x52400c80010b62 0x5401b80210072)) (q (w 0x289c15881ae8077 0x15743dd842f01ae 0xe40a480190002 0xec00a80370042) (w 0x10bc04d85748073 0x11b402980b10982 0x4c1fd89af101e 0xa0c2a282970116))))))) (q (q (q (q (q (q (w 0xdc01c80210032 0x80c055403b802a 0xa545a98013040a 0xec0a48781030a) (w 0x6400085b10aba 0xdc010844d0e16 0x1dfa01bc039002a 0x113416383f306fa)) (q (w 0x401b8145002a 0xedc0f140398032 0x46406680c50fca 0x81405184f30622) (w 0xa740a481c1033e 0x47401b844d0b62 0x319201dc0190002 0x8243ea82e900de))) (q (q (w 0xe401dc03b0556 0x12e00c8001089a 0x11400480eb09ad 0x6ac00a8149033e) (w 0x1b2404840458b62 0x1142a789651056 0x64000804b0072 0x5141444039806e)) (q (w 0x113401d404b802a 0x2c8a01dc0190002 0x5429d82cd0aaa 0x50c0af819704e2) (w 0x384025803b008a 0x400a844d0072 0x142201cc0370032 0xee00a80210aba)))) (q (q (q (w 0x113400a805104a9 0xe4059803b006e 0xe600c80370002 0x1134309815b08d9) (w 0x29fc0634045802a 0x2e14004891104b2 0x46c08b81f9056a 0x29a40d6860701d6)) (q (w 0x7d4117846d0cba 0x5400c844d0b62 0x2c043da88648097 0xd32028c0150466) (w 0x45c20081f9002e 0x84c15380eb0236 0x5240cf8051053a 0x16c402581ab0032))) (q (q (w 0x4c01481e8802f 0x5c2d881ab008a 0x401b80390096 0x14401d40138032) (w 0x5bc0a4819f0356 0x542d880130042 0xe401b80190002 0x38462380e48027)) (q (w 0x400a8013026a 0x20b2000c0370032 0x4e1fd89af09fa 0x196a000c44b0001) (w 0x43a00ac4690b86 0x21b200bc167004e 0x51410840198002 0x34645d0893d0f4a))))) (q (q (q (q (w 0x2f2a010c4f7083e 0x446d40278002 0xde0008b3c8053 0x25ba00bc517002d) (w 0xdc37840398002 0x11600085b28077 0x2d12025c14f0e15 0x1502028c6f10002)) (q (w 0x4353405388c6 0xde01b88928117 0x26e34083e903b1 0x1bc2051c5110de1) (w 0x21fc13c4027804e 0x9f42da40a58002 0xe4c19f84a707ba 0x15844c140a98002))) (q (q (w 0x2ae00088090ca2 0xcf43a3809b1855 0x2b600580c28137 0x2c60c389ab0559) (w 0x2ce3a3825d0fbd 0xc4a061c0011349 0x2214270832908be 0x316289814113c6)) (q (w 0x346201ec4bb0079 0x29842fb84a30386 0xe4c33e83d4818f 0x55c29140c98002) (w 0x28042d140cd89ee 0x15442b2837910ea 0xde41ec40d78a9a 0x45e1bc81cc821f)))) (q (q (q (w 0x4660ff81fd0431 0x134208dc17b0ff1 0x101c20482250906 0x4762f1866f085e) (w 0x66c3b380750bdd 0x50e1f1874680eb 0x1ff208dc11b099d 0xafc16080d300ce)) (q (w 0x88c31382f701aa 0x4ba033c48d0f3a 0x21bc00a80b70632 0x54c1728cb70332) (w 0x198424685ff098e 0x3b423640158b9e 0x1ce441840d38202 0x232c276831b1032))) (q (q (w 0xe4c231846d099e 0x178c337819b0202 0x406b40d58002 0x1f0464588c881af) (w 0x516000877c825f 0x10b20aac0010ef1 0x409241578002 0x49e0008126824b)) (q (w 0x47a090c0010241 0x4214411f8002 0x57600087aa82b7 0x21c20afc0010d41) (w 0x455741678002 0x5b60008a9882d3 0x20ba0b7c00115ad 0x459341718002)))))) (q (q (q (q (q (w 0x60e0008b0682f7 0x2fa20c2c0011661 0x45ac418d8002 0x66600089ce832f) (w 0x129a0cfc0011071 0x439d41a38002 0x6ae00088ea8353 0xc20d7c0011235)) (q (w 0x41b840318002 0x6de00082508367 0x1a120ddc00113e9 0x455341c18002) (w 0x726000832a838b 0x1fa20e6c0010f79 0x446341cf8002 0x786000860083b3))) (q (q (w 0x12b2026c0010099 0x432b41e38002 0x7c600088a483d3 0x10aa0fac00116c1) (w 0x43e941ff8002 0x8160008c488407 0x87a105c0010cd9 0x402b420d8002)) (q (w 0x846000830c80af 0xd12109c0010661 0x406e42158002 0x866000830e81bb) (w 0x9fa10fc0011175 0x414942258002 0x8ae28a86f08003 0x1bc20d6c1ad0de1)))) (q (q (q (w 0x1bc378416582ca 0x1c60eb807080df 0x1bc20fbc1f70de1 0x75c0da42098412) (w 0x7e60fc86f0836b 0x1bc2036c06d0de1 0x7bc378406b80d6 0x7ae0f586f083df)) (q (w 0x14620f2c1e50de1 0x1fcc378422f83ae 0x8ee0eb86a28473 0x2b6a128c1d70d05) (w 0x75c3b8425383ae 0x95e3c286f084ab 0x1e2a12cc1d70d35 0x5c4378425b83ae))) (q (q (w 0x97648786f082e3 0x1bc2135cb0b0de1 0x1d94378427196ce 0x7e00f86f084eb) (w 0x1bc213dcbf30de1 0x75c2fd427f984e 0x8de0eb82368507 0x31a144c1d7097d)) (q (w 0x73437840c783ae 0xa3615786f0839b 0xc220f0c1d703c1 0x29e4378429383ae) (w 0xa6e53486f0852f 0x15fa026c1d70099 0x138c378429d83ae 0x78e0eb81e28547))))) (q (q (q (q (w 0x1bc2153c1d706ed 0x7c437841e983d2 0x7d60fa86f083e3 0x5fa07ac1d701e9) (w 0x89c378417f83ae 0xaa60eb840e844f 0x82a072c0e50de1 0x29dc378420b83ae)) (q (w 0x83610686f08557 0x1bc20cec19d0de1 0x75c06e421b8436 0x600086f081bb) (w 0x1bc2034c0690de1 0x32b437840a5814a 0x860eb8020855f 0x1bc200bc0170de1))) (q (q (w 0x15438541d78b3e 0x108402d81248563 0x165a15ac2b10252 0x189a0bbc4b502ee) (w 0x26a07ec8d901fa 0x201a085c10b0562 0x23a40e98a3f006a 0x22ac1588281037e)) (q (w 0x42c340862b0c6e 0x167424f809b0696 0x1c3c3898553067a 0x42e071821e806b) (w 0xdc38b84c70069 0x154c04d403588de 0xde263870f0e26 0x154c2ce862b0569)))) (q (q (q (w 0x1c5c01b809b8e1e 0x26a20dfc027006f 0x30bc65a83dd02c6 0x1e0c0fd83610d12) (w 0xb7c58e849d16a2 0x173c33087f908f6 0xd438b870f02a6 0xdc0df80c708c6)) (q (w 0x118c0c5870e806b 0xac401b81bf018e 0x10bc3ac4035806a 0x159424e88170f06) (w 0xde1f185b90eae 0xe220b1c1350f7d 0x65c415418b8c5a 0x5660ac8268837f))) (q (q (w 0xcf434e858515aa 0x11ec231848d0bfe 0x173c330849f02a6 0xade23a83e6856b) (w 0xafe2cb8989126d 0x2a0b9c78702e5 0x61a058c0b10192 0x5ce0b989af088a)) (q (w 0x3413e82bf0e15 0x2e4c134826f07ba 0x154c11181530e8e 0x192437e870f0e26) (w 0x18ac24685ff067a 0x362e786ab0b3a 0x1c2c37e80150e1d 0xd401d800d0162))))))))) (q (q (q (q (q (q (q (q (w 0x3601c80290136 0x610681350001 0x5638b81430e25 0x1c4c18a8cb50341) (w 0x1c342a9889e806b 0x544137409b8dc2 0x17fc0ac4143816e 0x16620a8c48d0b72)) (q (w 0x55a0acc9af02ee 0x109c2a880d106f2 0x5de2e786ab0446 0x35a106c2d90541) (w 0x154c42787df085e 0x3411185cf0d56 0x1ba42a840d78dfa 0x1c4c4278635066a))) (q (q (w 0x173c355833d0c92 0x1bf4111800d01ae 0x1f14135812481af 0x4a409242698252) (w 0x1ac36481bc84df 0x1674315826f00b6 0x3406b826900aa 0x1cb43c886c681af)) (q (w 0x1d9c28e84ce84d3 0x1c4c388884f05de 0x1e7437e82610e1e 0x19bc2e78661091a) (w 0x35e06b800d0bc6 0x132c26481770e19 0x22ac39f82410636 0xcf4340830305fa)))) (q (q (q (w 0x5de389859d0c56 0x9aa120c05101ad 0x6fe0358129037e 0x13bc548426f84de) (w 0xe9c08e80ff0872 0x154c19a8b9302ee 0x178c337833d0c92 0xaf417b819b0e26)) (q (w 0x88c00687110c4e 0x6ea07fc2410dfa 0xe7a0bbc64b073e 0x6ec08683b1014e) (w 0xbec3d440a78882 0x193401785bb0ace 0x47406c8acd149a 0x1b44053870d01b6))) (q (q (w 0xcf432483e30b0e 0x173c355859d0c6e 0xb0a017c0d10446 0x5343078669027a) (w 0x264086413d91fe 0x1c3422081bb02ee 0xaf40688717027a 0xaf4370802f0dc2)) (q (w 0xbdc31380fd0286 0x1c4c38882230336 0x1a0406b84730dfa 0x90424685ff067a) (w 0xac402a8129001a 0x327c097402f81fe 0xbc00682610f82 0x35c11c804481af))))) (q (q (q (q (w 0x463686e081ff 0x24dc368870d06f2 0x1c2c1ee83ed0202 0x1c3c38b810906de) (w 0x11b401786fd04c2 0x1c4c006859d0c86 0xf744a5870a8003 0x54c1b781090fba)) (q (w 0x173c330870f0e2e 0x63898001005e 0xe941e4410184de 0x1a6446c856b04ca) (w 0xbac3fa85c50066 0x21bc142828103fa 0x1d9c2f783e30fba 0x1c5c0a982b50c8e))) (q (q (w 0x1e7419e869d0e1e 0x167431b848d0bfe 0xbc0cd85cf0cc2 0x1c4437e81010562) (w 0x6389800d0002 0x34c04d410180a2 0x4040178261006a 0x543854035801a)) (q (w 0x13c201ac03501a7 0x176430a85dd08ce 0x80450e41098bae 0x134418f8438821b) (w 0x18209ec19b1052 0x9143d48775016a 0xea409e84ef0a3a 0x1e743ab85b9094a)))) (q (q (q (w 0x2d62f1866f091a 0xa1c14081090265 0x24d408680b502ea 0x19bc246879d01f6) (w 0x11cc388819b0bc6 0x15ba05ac2b107c6 0x159445184cf0a3a 0xf5c5c2826308c6)) (q (w 0x19bc19e869d07b2 0x42610b819b0bc6 0x1ff4451805f0231 0xde41e480b704ce) (w 0x2d437080fd0212 0x12343ce82b107c6 0x1c440cd859d0c6e 0x437e81010e2e))) (q (q (w 0x1c4c0068035005e 0xd62a980b28003 0x1c3202fc0ff0001 0x24d419183dd0626) (w 0x13b42c0842f0e26 0x178c465866f099e 0x11b402f87110336 0x3400080d708c6)) (q (w 0xb2000c6fd005e 0xadc136402d83e2 0x2c4c36880cf0eae 0x18dc137814f005a) (w 0xf8c246859d0bfe 0x24cc028870b0e1e 0x4051871704c2 0x194408e870c805b)))))) (q (q (q (q (q (w 0x21cc068870b014e 0x66c03386e1026a 0x17fc63f859d0f1e 0xbdc0688717091a) (w 0x1bf41118627057a 0xbe0068711005a 0x170c17d83210c41 0x293420685670c9a)) (q (w 0x2b3408e80d901b6 0x1b84053870d0702 0xac407e83e30286 0x1c5c017812900aa) (w 0x167432186370336 0x173c355848d0bfe 0x189c15e82f701a2 0x1c4401686fd0446))) (q (q (w 0x127461a402f801a 0x52c0a987570e1e 0x2c4c3688ad507da 0x1bf41308471005e) (w 0xb424685ff0e2e 0xb8a017c00d0002 0xc5438686bf196a 0x18ac37e826101aa)) (q (w 0xb400687110b3a 0x2df202fc02f0002 0x17bc0fd86bf00b6 0xd840cd876700ea) (w 0x19c00c870e80cf 0x194421787cd0292 0x4d402f870b1122 0x1e3c38b86fd0056)))) (q (q (q (w 0xb4246879d0b3a 0xbc00680010e22 0x35409b870c80bf 0xb437e800104c2) (w 0x19e017800d0e22 0x214011805912d1 0x1afc02d8139010e 0x1d9c03a85ef03f6)) (q (w 0x15aa011c3610336 0x199c254817d027e 0xb542f082470d2a 0x12ac21b80230256) (w 0x2244328833b085e 0x1b84033870b07c6 0x1bf4015851b00be 0x1a742ce878f0e2e))) (q (q (w 0xb4246879d067a 0xbc00680010e22 0x4cc03085d68047 0x1d9c2f7886f00e6) (w 0xac40cd870f02a6 0x17fc3ce80fb0032 0x9940874059891a 0x1c5c38788b31306)) (q (w 0xd5c3fe405f842e 0x232c1e483c704ce 0x256c5c2846306f2 0x26a4107814907e6) (w 0x17c09b870d0cd6 0x20ac37080fd042e 0x8c15883e300b2 0x66c38b802b0176))))) (q (q (q (q (w 0x1e742ce86370dfa 0x4388802d091a 0x542011c02f001a 0xae236870f02a6) (w 0xac406781171219 0x170a02cc3ed04c2 0x18841108033001e 0x189c42b877503b6)) (q (w 0x7ec19d83010752 0x77c6178575057a 0xac28780590a66 0x1b441f6860b0eae) (w 0x98401780231626 0x18dc37e819b0e2e 0x1e7419e869d0b3a 0x4388802d091a))) (q (q (w 0x9c000400f801a 0x133c10b80528047 0x168c15e84ed0c4e 0x26ac2f8402d8b4e) (w 0x140c023818102b2 0x124c0bf82830552 0xaca017c4af0a1e 0x54c08d40338192)) (q (w 0x1c44387884f0336 0x173c2f1866f0cc2 0x8e01186fd001a 0x1143f68529101d) (w 0x1f04097824d0496 0x34130846d0046 0xb2006c00f0002 0x178c3378711047e)))) (q (q (q (w 0x400c800c801f 0x3616d820c8003 0x8e10c820311f9 0x1c5c3a881b30d7e) (w 0x63a016c7130e1e 0x2cb41564047846a 0x24845c7405394fe 0x2ffc478837901a2)) (q (w 0x1674321862b03ae 0x16600086f500ca 0x11e42f380111489 0x2c741d18a3f0d66) (w 0x213c19b80590e16 0x19bc1ee803b0e22 0x1d1c3ef862b0cc2 0x1c3c2ce85cf0bc6))) (q (q (w 0x1c4c37a855300ca 0x437a40118002 0x22fc0a2828880b3 0x1d1c1ee8943126e) (w 0x1912008c01100b2 0x17e3d1816d072a 0xf741f280770da1 0x1c2c02c8747002a)) (q (w 0x18c09340118022 0x46008871280cf 0x29413e801f0ad9 0x9ac5b287170366) (w 0x1bd4032801109d6 0x414430401f8002 0x9ac0928b65020e 0x437a806509d6))))))) (q (q (q (q (q (q (w 0x1d600880c880e7 0xde4324863b18d9 0x23f42558bff1726 0x1cc37080750e1a) (w 0x13ac1358b65003e 0x437a80650dfa 0x2cc38b401f8022 0x7c385874f07c6)) (q (w 0x5a00fc0110aa6 0x1a04016401784d6 0x1c3c38b833d0152 0xb600f801100b2) (w 0xb4058822f0089 0xb6069801f0022 0xb601680110069 0x84445b8cb50835))) (q (q (w 0x3b43868065826e 0x1bf42a989d30e22 0x12c008802d003e 0x2484033404b8aa6) (w 0x212410c40738012 0x43435f807302d6 0xcd4329879d0b9a 0x1c44023831307ba)) (q (w 0x44062828b018a 0x1bd437e802d003e 0x1bf2008c04b0002 0xe4388404780ca) (w 0x154c016801f008e 0x7c008870c803f 0x1843d440118e26 0x1c441b58046803f)))) (q (q (q (w 0x6ca016c6bf0e1a 0x4437a8129035e 0x15c40940478002 0x49406f805b037e) (w 0x1c3c3648197039e 0x4a44158a750e2e 0x11e02380110562 0x7c414687991115)) (q (w 0x1e52025c129035e 0x3743e2870d0956 0x494068803f0012 0x4415881290242) (w 0x7040d5800880af 0x1c440f687fc80c3 0x1f140a580570486 0x16c01f8009030a))) (q (q (w 0x1bf40258121024a 0x11c09481af00c2 0x12e00080110dea 0x5ac00e82ff0059) (w 0x38c00480170cf6 0x65c0e780df024a 0x1bd4094882b14ea 0x12c02380010022)) (q (w 0xfc00440178e26 0xa540908125031a 0xb4108888a805b 0x96a016c129035e) (w 0x49413d819f0332 0x65c0e780df052a 0x4a4016882b14ea 0x5c016c0010dea))))) (q (q (q (q (w 0x5e00c80118022 0x2242023c0270021 0x12e39a86c706d2 0x15e09c817b09b9) (w 0x19623780c70021 0x10943fe82530e21 0xc5b2814b02be 0x4412a825b0ee6)) (q (w 0x1b52039c46f0dfa 0xb9a03ac6b712b2 0x784039877306ae 0x55c12881fe80e7) (w 0x52c10e892100ef 0xc6c0398b1d0d66 0xa2c388830b004a 0x16bc339848d0f3a))) (q (q (w 0x5c02c804700ca 0xde436987da802f 0x5c22081bb044a 0x257a032c0e3039e) (w 0x2c4410a84b112fa 0xcfc1c981a302d2 0x1ce00b80590022 0x10dc046801f01d1)) (q (w 0x74c1e383630636 0x4ac05583e30ca2 0x1b843878b1d029e 0xcf4324870b0e2e) (w 0x44013859d0c6e 0x7e00b806500e6 0x49461781630955 0x1afc0e38369011e)))) (q (q (q (w 0x7c38b80310046 0x5c02c85af0c52 0xc60118060803f 0x7e0088019003d) (w 0x15c44540618216 0x15e00f80611056 0x37c31581c70011 0x29d40e781250b3a)) (q (w 0x15c094803101ba 0xc600f826f002e 0xfc00486330089 0x20ac0118121024a) (w 0x15c09480110062 0x6000801f0dea 0x38c35f883710a5 0x5c00c870f0422))) (q (q (w 0x9240d1401f8022 0xf7401e40238726 0x223c00787a31282 0x7c44286fd0aba) (w 0x1c2c5e186bf1352 0x18a401680470046 0x6438780290b5e 0x1645e38b750592)) (q (w 0x60088001002e 0x438680190259 0xa437e8711008e 0x14c46440018022) (w 0x95c19984d4801f 0x460008a6d0576 0x200bc22d0001 0x69c000401f858e)))))) (q (q (q (q (q (w 0xb60d880008047 0x2018c1ad0001 0x3dc000403d8a92 0x11e0798000807f) (w 0x202bc0ef0001 0x3ac000405981c2 0x19615c800080c3 0x2039c2cd0001)) (q (w 0x8cc00040858576 0x2360bc8000810f 0x2047c2cb0001 0x1edc00040a582ba) (w 0x2a62c18000814f 0x2055c23b0001 0x95c00040b3936e 0x2de12c8000816b))) (q (q (w 0x205dc1830001 0x9d400040c584e2 0x3265378000818f 0x206ac9c70001) (w 0x1db400040d796ba 0x36e60b800081b3 0x206ec27f0001 0x6a400040df846e)) (q (w 0x38e0e2800081c3 0x2074c1c90001 0x1f8c00040eb839a 0x3ce567800081df) (w 0x207bc9390001 0xa6c00040fb852e 0x3fe33b800081fb 0x2080c29d0001)))) (q (q (q (w 0x14b400040938126 0x41e1518000820b 0x2084c1e30001 0x1074000410b854e) (w 0x43e2a58000821b 0x208bccf50001 0x1894000411983d2 0x47646880008237)) (q (w 0x2096c53b0001 0x3d4000412f8c3e 0x4ce30b800081eb 0x209bc6410001) (w 0x89c000413d89d2 0x50e1398000827f 0x20a2c9bd0001 0xc14000414b8c26))) (q (q (w 0x53e3468000829b 0x2057c0af0001 0x2304000415194da 0x566102800082af) (w 0x20aec8330001 0x3940004115822a 0x57e155800081cb 0x20b1c1f30001)) (q (w 0x10c000416d8436 0x5d64f380008087 0x20bbc25f0001 0x39c00041798426) (w 0x5f6127800081cf 0x20bfc1d50001 0x69400040838106 0x2b8c22083ca8003))))) (q (q (q (q (w 0x23c041418180e6 0x8ac40580c48107 0x60c05a80c48307 0x24dc50d809c816b) (w 0x2d623780b4813b 0x522025c04b0e39 0xabc04681eb0a1a 0x2340bb815e818b)) (q (w 0x52404780dc8307 0x1c2c013801481bb 0x1f140ec418582c6 0x5b401d81850252) (w 0x1ad20b6c163008e 0x2e4387870d07c6 0x58c01d870b004e 0x1bc0be40b982da))) (q (q (w 0x9aa09fc19d027e 0x614094811f0f8a 0x12ac328416d808e 0x7d4072871702fb) (w 0x19240b680b90e16 0x5f205cc163067a 0x2e92072c33d0c92 0x1cd4377817d886a)) (q (w 0x34402c80e50e56 0x1c2c2ce86430172 0x9bc01d816d02c6 0x46401381b28173) (w 0x7d404540e58172 0x1c640be86e282db 0x8240a1417d8e3a 0x1a40fc81f70276)))) (q (q (q (w 0xd9c38980a3029a 0x1674321817d0122 0x1bc0b28171018e 0x16402b80610012) (w 0x3940b1816d01a2 0x56a034c26f0172 0x11bc19981070b42 0x4fc07e80fb02a2)) (q (w 0x112018c0470062 0x440af884103de 0x572008c031008e 0x135401e839902be) (w 0x11c00880e700da 0x60406440118062 0x4608c80108063 0x32a036c0b5027d))) (q (q (w 0x2641cd83af0b36 0x1c4c012826880df 0x28405f8193097a 0x49c02d80db0292) (w 0x9630281950242 0x6f42b28c710d91 0x5c027c04f0292 0x18140378025042e)) (q (w 0x2340af81eb03ca 0x1ac02d806902c6 0x85c0274017824e 0x5c0428151026e) (w 0x1a409a885d07ba 0x19cc2ce862b0e16 0x58c008806d0b5e 0x49c035805b0242)))))))) (q (q (q (q (q (q (w 0x961f28094802f 0x5c02d806b00e9 0x942ce862b024e 0x5e0b1870b0022) (w 0x5c075803d0f81 0x44036846d00d2 0x3441cb401783ea 0x4400b803b007b)) (q (w 0x11b400781630e16 0x440b180690076 0x46137801700c2 0x5d200bc0c501cd) (w 0x46400b815d01d6 0x60c0418064802f 0xabc013823101ba 0x9ea013c0690022))) (q (q (w 0xec0c4404f81de 0x97201dc0d102c6 0x3640a482390396 0x60c147803b0296) (w 0x9c02b8061009e 0x4400b82af02c6 0x644260401180d2 0x460288010802f)) (q (w 0x9e2d7879b03b9 0xb4081403b80b6 0xe1c081404f865a 0x5dc01180b309fe) (w 0x13c2d0806480a3 0xfe01682a5007e 0x3e2011c02302fd 0x13e05580d5091e)))) (q (q (q (w 0x1960b582f11185 0x8200fc01f0681 0x19d4004402180e6 0x1a638581791356) (w 0x474004804901fd 0x11c08481790f46 0x12ac5c940498022 0x30c024809a80d7)) (q (w 0xbc405340498072 0x1c2a036c06105e6 0x5e400440498092 0xbca037c01101ea) (w 0x1c2c027800905e2 0x444f1809300de 0x12602480450072 0x11c0b3803f00d1))) (q (q (w 0x16c0d0871280d3 0x8640044075824e 0xf743a381128107 0x2362ce878f013a) (w 0x184046817b036d 0x114117806900ea 0x84402480110e16 0x2407482dc8093)) (q (w 0x44084800d0f46 0x1c2c01c80c30136 0x1411e80b6801b 0x4400680698006) (w 0x1b2006c039003e 0xd4c2d4406d808e 0x8f404b81111246 0x3409680731276))))) (q (q (q (q (w 0x7c38580c300da 0x1d1409d400d8072 0x4408081210012 0x1b64f180930072) (w 0x1944bb8bab1119 0x24c385804f0012 0xe4022800d13c6 0xfdc04e400d8022)) (q (w 0x41403a8047011a 0x22dc3858229032a 0xb41038008809f 0x48409d81050062) (w 0x8bc026829316ca 0x492016c011008a 0x164004813b040e 0xa4c0168057008e))) (q (q (w 0x34027804d0e16 0x22006c0110092 0x424035402d80ce 0x1e3c008802d0e26) (w 0x4403482110b3a 0x34402383968093 0x9a024c049009b 0x22dc08e8195196a)) (q (w 0x440388126804f 0x9c0038005009f 0x12402680278022 0x44080808280cb) (w 0x24c01c806f007a 0xec093403d93c6 0x440368105032a 0x19401e88b7009a)))) (q (q (q (w 0x340088039003e 0x154c1f285728077 0xefc58e86d1019e 0x3400480e3007b) (w 0x13610c810d0076 0x122032c06b0e25 0xf2024c00d003e 0x12402680a702f6)) (q (w 0x2201ec03b001a 0x12600880710176 0x6e2013c03d004d 0x1b24013804700b2) (w 0x137c0424027807a 0x4401f807702ea 0x44117809b007b 0x11c02880a6807f))) (q (q (w 0x3cc01f404d80ae 0x43c0398064807f 0xf42ce878f007e 0x5da01ec011045e) (w 0x8bc026803d0046 0xefc01d8027008a 0x6d2006c011001a 0x2dc08e823d028e)) (q (w 0x9e02187128047 0x20ac445817b014d 0xee094812100b2 0x104093400d801a) (w 0x1efa01ec009023a 0x19438b874701ee 0x151c34f403f8e26 0x12407180cf1626)))))) (q (q (q (q (q (w 0x1c5c05e83e30c92 0x1c00686f50aa6 0x38c03880ba809b 0x16c0d04051800e) (w 0x1c4c026870b024e 0x10c093404d807a 0x134021c0050e26 0x11c02c809a809b)) (q (w 0x34a026c04d00cb 0x10c026800d015e 0x42006c03b00ca 0xa405b402f805e) (w 0x1ec2c483cd013e 0x35c093807100f2 0x1e40664043800e 0x4408481270242))) (q (q (w 0xf400680070092 0x1b5445686d6809b 0x1c2c012c0250d9e 0x1340148471005e) (w 0x4401e80510086 0x2ac0b4402f801a 0x1ec03c80190a46 0x49c003807101ae)) (q (w 0x59c65180f08087 0x1c006804909ee 0x8403e4049807a 0x2c4c0248575006e) (w 0x3402186d30e16 0x4401e8051005e 0x51410787308043 0x2dc0278361085e)))) (q (q (q (w 0x1c010874f0aea 0xbc00680430da6 0x1e008803d00a2 0x1c01481090049) (w 0x14400680430e16 0x32003c011007a 0x4401180218052 0x1e00380050006)) (q (w 0x16840aa816f0a85 0x2d9435c805f0d16 0x38409340238032 0x2408a80010046) (w 0x302a000c0110212 0x484105813b0182 0xc10c81d9024e 0x1c00680310002))) (q (q (w 0x600880210212 0x18c020810510b9 0x24c4eb83dd024e 0x4408080090116) (w 0x70c0e840238032 0x5dc13c808f02fe 0x1b0c3e386c0804b 0x1aac02583690d8a)) (q (w 0x6f41b080250b9e 0x6c179859d0c56 0x49c10b805b003a 0x8c0018219016e) (w 0x400881010032 0x600680070042 0x190c386807f0e21 0x16406880210b3a))))) (q (w 0x601d8001008e 0x1c3c35f84570e25 0x331c3d740038dea 0xd2003c55d0102) (w 0x36000871300aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,8855473083360102506543),(3,75264266311108649603498098),(5,121510666362994),(6,16712073431),(7,9187496482084272357490),(8,46),(9,9187537015030875889778),(10,136355548684320),(11,1080992019110232201),(12,1974503),(15,136905305702581),(19,16107323535),(20,1974507),(21,579425456084811334407837638703),(22,84672194420870),(25,136905372655730),(28,1925351),(31,12987624852555139047456),(34,238),(35,1794203),(41,9187460451088028811378),(42,1761313),(43,1269899),(44,1286299),(46,9664430112),(48,1269907),(67,12282388594),(69,136354878382214),(71,1548461),(82,1310867),(83,1269894),(84,12282282098),(86,1121516168412340338),(87,14429905030),(88,136904970002546),(94,1585333595127021600),(103,100065759387671),(105,136355549724704),(111,1099006961804787759),(113,10268860561),(118,127008291610738),(133,132503567769647),(139,1548456),(141,12282183794),(143,10738679950),(145,16106848288),(146,1310862),(149,193522167259168),(151,100614911615090),(152,5905784849),(153,109413688991858),(158,12349530226),(160,129208120270962),(165,1017933376915955826),(167,118209782046834),(171,129204898603122),(172,1310877),(174,14698299562),(185,1121525510368862322),(187,136901479989383),(189,10268844167),(195,1121525514597146738),(197,963220717927865925822547918918),(243,8338761585115591278706),(264,1286289),(271,1261601),(279,1080995317913796655),(393,1121523315506872434),(414,413),(543,136903291977842),(597,14631010397),(674,1121515066619011186),(681,1966161),(685,100617461899378),(686,16712114290),(694,9150666050924544720928),(698,6174736416),(718,428),(740,9187559539073642471538),(758,1585399019894145056),(761,1080943082385825830),(795,3514711),(808,1585333595462623264),(831,9187564036628237844594),(935,5906235424),(960,16375980203),(967,3514721),(980,213310893555784),(983,1121517265575280754),(989,136903963025522),(996,2892111),(1000,136904768684146),(1014,136905036890226),(1031,136904768422002),(1045,10470162465),(1051,120410952908914),(1066,136903694557298),(1093,10470228001),(1096,66526292607008),(1113,56630755123222),(1124,136904365981810),(1131,1121515066552057970),(1185,14497276102),(1239,136903761952921),(1380,1098998170074448028),(1417,136351656902713),(1422,15436791879),(1505,1504258906229432337),(1546,136901614297260),(1673,8634098644228005576842),(1678,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x3200dc047106d 0x15b2006c0010066 0x7602a80290072 0x1c5c1f680550245) (w 0x6401540218da2 0x1c5c1f6801d0042 0x44000800d1626 0x222a006c6f50da2)) (q (w 0x1d3a010c12902b2 0x87a011c6d107ca 0x22cc387402580b2 0x8401185530032) (w 0x3438583e5019e 0x29c08f400d8da2 0x2c3dd4021804e 0x2bc08d8177008e))) (q (q (w 0x4f2005c001001a 0x8e0008157182a 0x4013c0470235 0x8e011800c8057) (w 0x3054029878102b9 0x7c003843f01be 0x404380110aba 0x1e005800d0046)) (q (w 0x6423680270295 0x400580070052 0x9f400e4007801a 0x4006808704ee) (w 0x42c2b6400b800e 0x16413e829f1116 0x2a408d827702c2 0x2c0a581410116)))) (q (q (q (w 0x3404380110056 0x79a005c0070002 0x9dc00281611a26 0x21c0a780af0152) (w 0x1ea458e818a800b 0x641b18435086e 0x5444885750256 0x1afc108888b0dc2)) (q (w 0x167409886370f1e 0xfb400580050e16 0x3436880070e2e 0x13fc3f640058002) (w 0x151442a88d7022e 0x4c003c0050002 0x5a005c0050002 0x127c2f9400d862e))) (q (q (w 0x40b940138e26 0x10f43d74015800a 0xc4c2ae89af1a3a 0x5e0028001003e) (w 0x19fc1fd84bb0fa1 0x7600280011192 0x1f42011c00101d9 0x1fb4240834f135e)) (q (w 0x2b43dd808f001e 0x7c68e80df0292 0x4400b855d008a 0xb200bc001000a) (w 0x5a00fc17b014e 0x8c06940178072 0x192401f4023802e 0x12aa013c017067a))))) (q (q (q (q (w 0xf8c32885ed0422 0xcf432480270e16 0x6401180170e2e 0x56400f882a802f) (w 0x1400b8129014a 0xc09c8088802f 0xa642e4880f001a 0xd241a88ac9022e)) (q (w 0x26bc1fc870b030e 0x5400580070162 0x157400b80050022 0x44022822f0002) (w 0x38c0104003802e 0x1e002813902f6 0x1c3c38b81530025 0x4d40ac400b8dea))) (q (q (w 0x1c005400d800a 0xe00180170022 0x1e00280e3003d 0x2e000801d001d) (w 0x2a007c0290005 0x44019855d01be 0x3c23680030002 0x6c2554003802e)) (q (w 0x34000800700ba 0x2f0c3e480bc8017 0x1c3c35f871706d2 0x44003800b0e16) (w 0x20aa001c0170006 0xe0038003004a 0x250c0a5815708d9 0x4cc0b581250182)))) (q (w 0xa440048149025e 0x156c02b804700c2 0x21c054811b04ee 0x280010006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1192,(R Z2275 u112 112),Z3589⟩,⟨Z400,Z1398,Z2621,Z3826⟩,⟨Z694,(R u34 Z1811 34),Z2789,Z4055⟩,⟨(R u82 Z998 82),Z2076,Z3071,(R u82 Z998 82)⟩⟩,⟨⟨(R Z139 u75 75),Z1247,Z2313,Z3641⟩,⟨(R Z455 u75 75),Z1447,Z2654,Z3861⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),Z1860,(R Z2880 u55 55),Z4122⟩,⟨Z1052,(R Z2115 u97 97),(R u126 Z3223 126),Z1052⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R u126 Z2365 126),Z3738⟩,⟨Z610,Z1508,(R Z2696 u114 114),Z3907⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R Z2910 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),Z2172,Z3325,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1341,(R u48 (R Z2460 u47 47) 48),Z3787⟩,⟨(R u79 Z647 79),(R u39 Z1751 39),(R Z2747 u125 125),(R (R Z3946 u32 32) u96 96)⟩,⟨Z951,Z2011,(R Z2962 u123 123),Z951⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2228 48),Z3493,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,Z2285,Z3595⟩,⟨Z405,Z1410,Z2627,Z3832⟩,⟨Z704,(R u98 Z1828 98),(R u126 Z2799 126),Z4063⟩,⟨(R u82 Z1008 82),(R Z2089 u33 33),(R Z3096 u59 59),(R u82 Z1008 82)⟩⟩,⟨⟨Z184,Z1264,(R Z2325 u125 125),Z3684⟩,⟨Z488,(R (R Z1471 u31 31) u61 61),(R Z2670 u50 50),Z3880⟩,⟨Z777,Z1886,Z2886,Z4130⟩,⟨Z1059,(R u34 Z2134 34),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1059⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R u127 Z2420 127),Z3758⟩,⟨(R Z614 u75 75),Z1534,Z2706,Z3914⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),Z2932,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3335,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,(R (R Z1363 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3799⟩,⟨Z654,(R u39 Z1765 39),(R Z2751 u125 125),Z3956⟩,⟨Z962,(R u48 (R u39 Z2020 39) 48),Z2969,Z962⟩,⟨Z1161,(R u48 Z2235 48),Z3536,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1229 u96 96),(R (R Z2300 u47 47) u61 61),Z3604⟩,⟨(R u1 Z424 1),Z1428,(R Z2641 u123 123),Z3840⟩,⟨Z722,(R u98 Z1838 98),(R u127 Z2841 127),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u82 Z1012 82),Z2100,Z3117,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,Z1273,(R u48 Z2330 48),Z3718⟩,⟨(R Z510 u66 66),Z1481,Z2679,Z3884⟩,⟨(R u48 Z795 48),(R (R Z1900 u97 97) u103 103),Z2892,Z4155⟩,⟨Z1069,(R u98 Z2152 98),(R u127 Z3260 127),Z1069⟩⟩,⟨⟨Z281,(R u82 Z1323 82),(R u48 Z2448 48),Z3763⟩,⟨Z618,(R u126 Z1546 126),(R (R Z2724 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z934,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z934⟩,⟨(R u82 Z1119 82),(R Z2217 u123 123),Z3422,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z349 u103 103),Z1369,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3805⟩,⟨(R u79 Z659 79),Z1792,Z2757,(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z967 u81 81),(R u48 Z2031 48),Z2994,(R Z967 u81 81)⟩,⟨(R Z1176 u95 95),Z2253,Z3542,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,Z2306,Z3633⟩,⟨(R u65 Z441 65),Z1440,(R Z2645 u123 123),Z3849⟩,⟨(R u79 Z759 79),Z1850,(R Z2855 u103 103),Z4114⟩,⟨Z1037,Z2109,(R (R Z3122 u123 123) u128 128),Z1037⟩⟩,⟨⟨(R u1 Z212 1),(R Z1282 u81 81),(R Z2354 u62 62),Z3724⟩,⟨(R Z533 u15 15),(R (R Z1497 u95 95) u125 125),Z2683,Z3896⟩,⟨(R u79 Z808 79),(R u34 Z1911 34),(R Z2906 u128 128),(R u79 Z808 79)⟩,⟨(R Z1075 u81 81),(R u98 Z2160 98),(R u63 (R u48 Z3272 48) 63),(R Z1075 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1331 82),(R u48 (R Z2456 u47 47) 48),Z3773⟩,⟨Z637,(R u98 Z1736 98),Z2733,Z3936⟩,⟨(R Z938 u17 17),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2958,(R Z938 u17 17)⟩,⟨Z1132,(R (R Z2221 u75 75) u123 123),Z3471,Z1132⟩⟩,⟨⟨Z387,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z669,Z1799,Z2782,Z4044⟩,⟨(R u18 Z981 18),Z2064,(R u126 Z3003 126),(R u18 Z981 18)⟩,⟨(R Z1181 u95 95),Z2265,Z3575,(R Z1181 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,Z2276,Z3591⟩,⟨Z402,Z1402,Z2623,Z3829⟩,⟨Z695,(R u34 Z1813 34),(R u126 Z2793 126),Z4059⟩,⟨(R u82 Z999 82),Z2077,(R Z3092 u59 59),(R u82 Z999 82)⟩⟩,⟨⟨Z172,Z1248,Z2315,Z3680⟩,⟨Z460,Z1452,Z2655,Z3866⟩,⟨(R (R u79 Z774 79) u95 95),(R u39 Z1866 39),(R Z2881 u55 55),Z4127⟩,⟨Z1053,Z2117,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1053⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u126 Z2374 126),Z3739⟩,⟨Z611,(R (R Z1526 u32 32) u62 62),(R Z2697 u114 114),Z3908⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z2911 u128 128),(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),Z2174,Z3327,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1343,Z2488,Z3789⟩,⟨(R u79 Z648 79),(R u39 Z1752 39),(R Z2748 u125 125),Z3950⟩,⟨Z952,(R u48 (R u39 Z2013 39) 48),(R (R Z2964 u123 123) u125 125),Z952⟩,⟨Z1156,(R u48 Z2229 48),Z3495,Z1156⟩⟩⟩,⟨⟨⟨Z88,Z1218,Z2294,Z3596⟩,⟨(R u1 Z417 1),Z1414,Z2630,Z3835⟩,⟨Z716,(R u98 Z1829 98),(R Z2802 u114 114),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),Z2093,Z3111,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,Z1265,(R Z2326 u125 125),Z3686⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R Z2671 u50 50),Z3881⟩,⟨Z788,Z1887,Z2888,Z4131⟩,⟨Z1063,(R u98 Z2145 98),(R u126 (R Z3228 u125 125) 126),Z1063⟩⟩,⟨⟨Z244,(R u82 Z1316 82),(R u127 (R u79 Z2424 79) 127),Z3760⟩,⟨(R Z615 u75 75),(R u126 Z1535 126),Z2710,Z3916⟩,⟨Z917,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z917⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3337,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1364 u31 31) u59 59),Z2525,Z3800⟩,⟨(R u79 Z656 79),Z1766,(R Z2752 u125 125),Z3957⟩,⟨Z963,(R u39 Z2021 39),(R (R Z2990 u50 50) u62 62),Z963⟩,⟨Z1167,(R u48 Z2240 48),Z3538,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1230 u96 96),(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨(R u1 Z426 1),Z1429,(R Z2642 u123 123),Z3841⟩,⟨Z723,(R u98 Z1839 98),(R u127 Z2843 127),(R (R Z4075 u32 32) u96 96)⟩,⟨Z1021,Z2102,(R (R Z3118 u123 123) u128 128),Z1021⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R u48 Z2331 48),Z3719⟩,⟨Z522,Z1490,Z2680,Z3885⟩,⟨(R (R Z798 u15 15) u32 32),(R (R Z1901 u97 97) u103 103),Z2895,Z4156⟩,⟨(R Z1070 u81 81),(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z1070 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R u48 Z2450 48),Z3764⟩,⟨Z624,(R Z1547 u96 96),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨Z935,(R u98 Z1950 98),Z2946,Z935⟩,⟨(R u82 Z1120 82),(R Z2218 u75 75),Z3424,(R u82 Z1120 82)⟩⟩,⟨⟨Z361,(R (R Z1388 u75 75) u95 95),Z2594,Z3806⟩,⟨(R u79 Z660 79),(R (R Z1793 u97 97) u103 103),(R (R Z2778 u50 50) u62 62),Z4032⟩,⟨Z970,Z2053,Z2995,Z970⟩,⟨(R Z1177 u95 95),Z2257,Z3543,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1239,Z2307,Z3635⟩,⟨(R u65 Z449 65),(R Z1441 u96 96),(R Z2646 u123 123),Z3854⟩,⟨(R u79 Z765 79),Z1852,Z2859,Z4118⟩,⟨Z1038,(R Z2111 u97 97),(R Z3123 u128 128),Z1038⟩⟩,⟨⟨(R u65 Z226 65),(R Z1283 u81 81),(R u126 Z2361 126),Z3733⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2690,Z3901⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1916 34),(R Z2907 u128 128),(R (R Z829 u96 96) u112 112)⟩,⟨Z1076,(R u98 Z2161 98),Z3317,Z1076⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u48 (R Z2457 u47 47) 48),Z3774⟩,⟨Z638,(R u98 Z1739 98),Z2736,Z3938⟩,⟨Z948,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z948⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2222 u75 75) u123 123),Z3475,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z388,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z671,(R u34 Z1800 34),Z2783,Z4045⟩,⟨(R u18 Z983 18),Z2065,(R u126 Z3004 126),(R u18 Z983 18)⟩,⟨Z1182,Z2269,Z3577,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2281,Z3593⟩,⟨Z403,Z1403,Z2624,Z3830⟩,⟨Z700,(R u98 Z1826 98),(R u126 Z2794 126),Z4060⟩,⟨(R u82 Z1000 82),Z2080,(R Z3093 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨Z173,Z1251,Z2320,Z3682⟩,⟨Z471,(R (R Z1469 u31 31) u61 61),Z2664,Z3868⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),(R u39 Z1867 39),(R Z2883 u55 55),Z4128⟩,⟨Z1057,(R u34 Z2125 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u126 Z2375 126),Z3745⟩,⟨(R Z612 u75 75),Z1532,(R Z2699 u114 114),Z3912⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2912,(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),Z2179,Z3328,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,Z1344,Z2499,Z3791⟩,⟨Z650,(R u39 Z1763 39),Z2749,Z3951⟩,⟨Z960,(R u48 (R u39 Z2016 39) 48),Z2965,Z960⟩,⟨Z1158,(R u48 Z2230 48),Z3496,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R (R Z2297 u47 47) u61 61),Z3602⟩,⟨(R u1 Z421 1),Z1423,Z2632,Z3837⟩,⟨Z720,(R u98 Z1836 98),(R u127 Z2834 127),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u82 Z1010 82),Z2096,Z3112,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,(R Z2328 u125 125),Z3697⟩,⟨Z501,Z1478,(R Z2673 u50 50),Z3882⟩,⟨(R u48 Z790 48),Z1898,Z2889,Z4153⟩,⟨Z1064,(R u98 Z2148 98),(R (R u126 Z3229 126) u128 128),Z1064⟩⟩,⟨⟨Z249,(R u82 Z1319 82),(R u127 (R u79 Z2427 79) 127),Z3761⟩,⟨(R Z616 u75 75),(R u126 Z1536 126),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z922,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z922⟩,⟨(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3339,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1366 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3801⟩,⟨(R u79 Z657 79),Z1780,Z2753,Z3958⟩,⟨(R Z964 u81 81),(R u48 Z2025 48),(R (R Z2991 u50 50) u62 62),(R Z964 u81 81)⟩,⟨Z1168,(R u48 Z2242 48),Z3539,Z1168⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1234 u96 96),Z2303,Z3620⟩,⟨(R u65 Z437 65),Z1430,Z2643,Z3847⟩,⟨(R u79 Z752 79),(R u98 Z1840 98),(R u127 Z2847 127),(R (R Z4076 u32 32) u96 96)⟩,⟨Z1023,Z2103,(R (R Z3119 u123 123) u128 128),Z1023⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R u48 Z2333 48),Z3721⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2681,Z3886⟩,⟨(R u79 Z804 79),Z1905,Z2898,Z4160⟩,⟨(R Z1072 u81 81),(R u98 Z2157 98),(R u63 Z3269 63),(R Z1072 u81 81)⟩⟩,⟨⟨Z289,(R u82 Z1328 82),(R u48 Z2452 48),Z3765⟩,⟨Z626,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2729,Z3934⟩,⟨Z936,(R u39 Z1962 39),Z2947,Z936⟩,⟨Z1126,(R (R Z2219 u75 75) u123 123),Z3458,Z1126⟩⟩,⟨⟨Z363,(R (R Z1389 u95 95) u123 123),Z2604,Z3808⟩,⟨Z663,(R (R Z1794 u97 97) u103 103),(R (R Z2779 u50 50) u62 62),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u18 Z972 18),Z2056,(R u126 Z2997 126),(R u18 Z972 18)⟩,⟨(R Z1179 u95 95),Z2258,Z3572,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1242,Z2309,Z3637⟩,⟨(R u65 Z450 65),(R Z1442 u96 96),Z2647,Z3858⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u39 Z1854 39),Z2872,Z4119⟩,⟨Z1039,(R Z2112 u97 97),(R u126 Z3220 126),Z1039⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),(R u126 Z2363 126),Z3735⟩,⟨Z571,Z1500,Z2691,Z3902⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),Z2908,(R u18 Z890 18)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3318,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1334 82),(R u48 (R Z2458 u47 47) 48),Z3784⟩,⟨(R u79 Z645 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2739,Z3944⟩,⟨Z949,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z949⟩,⟨(R (R Z1153 u31 31) u55 55),Z2223,Z3488,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z396,Z1394,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z674,(R u34 Z1801 34),(R u126 Z2787 126),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u18 Z985 18),Z2070,(R u126 Z3010 126),(R u18 Z985 18)⟩,⟨Z1186,(R Z2270 u112 112),Z3578,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1214,Z2283,Z3594⟩,⟨Z404,Z1404,Z2626,Z3831⟩,⟨Z701,(R u98 Z1827 98),Z2795,Z4062⟩,⟨(R u82 Z1007 82),Z2083,(R Z3094 u59 59),(R u82 Z1007 82)⟩⟩,⟨⟨Z175,Z1262,(R Z2323 u125 125),Z3683⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2665,Z3875⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),Z1872,(R Z2884 u55 55),Z4129⟩,⟨Z1058,(R u34 Z2128 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),(R Z2377 u112 112),Z3756⟩,⟨(R Z613 u75 75),(R u126 Z1533 126),Z2700,Z3913⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2922,(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),(R (R Z2191 u47 47) u59 59),Z3333,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1355,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3794⟩,⟨Z652,(R u39 Z1764 39),(R Z2750 u125 125),Z3955⟩,⟨Z961,(R u48 (R u39 Z2019 39) 48),Z2968,Z961⟩,⟨Z1159,Z2233,Z3506,Z1159⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R (R Z2299 u47 47) u61 61),Z3603⟩,⟨(R u1 Z423 1),Z1424,Z2639,Z3839⟩,⟨Z721,(R u98 Z1837 98),(R u127 Z2837 127),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u82 Z1011 82),Z2097,Z3113,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1268,Z2329,Z3716⟩,⟨(R Z509 u66 66),Z1479,Z2678,Z3883⟩,⟨(R u48 Z792 48),(R (R Z1899 u97 97) u103 103),Z2891,Z4154⟩,⟨Z1065,(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1065⟩⟩,⟨⟨Z261,(R u82 Z1322 82),(R u48 Z2446 48),Z3762⟩,⟨Z617,(R u126 Z1545 126),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z924,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z924⟩,⟨(R u82 Z1115 82),Z2197,Z3341,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3803⟩,⟨(R u79 Z658 79),Z1781,Z2756,Z3959⟩,⟨(R Z966 u81 81),(R u48 Z2028 48),(R u126 Z2992 126),(R Z966 u81 81)⟩,⟨Z1171,Z2252,Z3540,Z1171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2304,Z3632⟩,⟨(R u65 Z440 65),Z1436,(R Z2644 u123 123),Z3848⟩,⟨(R u79 Z754 79),(R u98 Z1841 98),(R u127 Z2850 127),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1027,Z2106,(R (R Z3120 u123 123) u128 128),Z1027⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R u48 Z2342 48),Z3722⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),Z2682,Z3895⟩,⟨(R u79 Z805 79),(R u34 Z1910 34),Z2904,Z4163⟩,⟨(R Z1074 u81 81),(R u98 Z2158 98),(R u63 (R u48 Z3270 48) 63),(R Z1074 u81 81)⟩⟩,⟨⟨Z293,(R u82 Z1329 82),(R u48 Z2453 48),Z3769⟩,⟨Z628,(R u98 Z1735 98),Z2730,Z3935⟩,⟨Z937,(R u39 Z1971 39),Z2948,Z937⟩,⟨Z1129,(R (R Z2220 u75 75) u123 123),Z3469,Z1129⟩⟩,⟨⟨Z384,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2610,Z3809⟩,⟨Z664,(R (R Z1795 u97 97) u103 103),(R u126 Z2781 126),Z4040⟩,⟨(R u18 Z974 18),(R (R Z2059 u103 103) u112 112),(R u126 Z2998 126),(R u18 Z974 18)⟩,⟨(R Z1180 u95 95),Z2259,Z3574,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1245,Z2311,Z3639⟩,⟨(R u65 Z452 65),(R Z1446 u96 96),Z2652,Z3860⟩,⟨(R u79 (R Z772 u75 75) 79),(R u39 Z1855 39),Z2875,Z4120⟩,⟨Z1051,(R Z2114 u97 97),(R u126 Z3222 126),Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),Z2364,Z3737⟩,⟨Z602,Z1506,Z2693,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z891 18),(R u34 Z1922 34),(R Z2909 u128 128),(R u18 Z891 18)⟩,⟨(R u18 Z1089 18),Z2170,Z3319,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1337,(R u48 (R Z2459 u47 47) 48),Z3786⟩,⟨(R u79 Z646 79),Z1746,Z2742,Z3945⟩,⟨Z950,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z950⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2224 48),Z3491,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z397,Z1397,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z681,(R u34 Z1802 34),(R u126 Z2788 126),Z4054⟩,⟨(R u82 Z997 82),Z2074,(R Z3015 u114 114),(R u82 Z997 82)⟩,⟨Z1189,(R Z2271 u112 112),Z3579,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
