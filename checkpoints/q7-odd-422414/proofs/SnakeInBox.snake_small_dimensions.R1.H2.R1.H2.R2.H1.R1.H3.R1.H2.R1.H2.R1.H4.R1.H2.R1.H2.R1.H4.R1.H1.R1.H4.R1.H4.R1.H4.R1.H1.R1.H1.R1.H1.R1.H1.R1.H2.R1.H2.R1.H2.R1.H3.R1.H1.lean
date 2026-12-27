import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s1909078 : Store4 := (node (node (node (node (node (lf 90119) (lf 1876181) (lf 25636634686) (lf 737347)) (node (lf 50029725442067) (lf 116562394103954) (lf 3391821) (lf 50029725442067)) (node (lf 8633859947400709554314) (lf 127008761233574) (lf 3187075) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 132507057856689) (lf 11678277678) (lf 101717107957927))) (node (node (lf 4764917767) (lf 15638012103) (lf 3482023) (lf 737366)) (node (lf 1859747) (lf 14564360392) (lf 3490139) (lf 1859747)) (node (lf 26941189349391) (lf 136905372803273) (lf 1335312) (lf 26941189349391)) (node (lf 136351858475176) (lf 133605831098546) (lf 15704809578) (lf 136351858475176))) (node (node (lf 25839664226315) (lf 7315496973) (lf 3162411) (lf 15435874405)) (node (lf 127004935774343) (lf 23623368796) (lf 3539303) (lf 127004935774343)) (node (lf 11215841098488869093392) (lf 129758144315562) (lf 286744) (lf 11215841098488869093392)) (node (lf 16980091067) (lf 1117027414004498644) (lf 126455514972206) (lf 16980091067))) (node (node (lf 14161436819) (lf 663625) (lf 3359035) (lf 133056611369066)) (node (lf 15637881001) (lf 893029) (lf 3482023) (lf 15637881001)) (node (lf 133603213598867) (lf 139104127639725) (lf 1335324) (lf 133603213598867)) (node (lf 680003) (lf 136904768684216) (lf 133053121708086) (lf 680003)))) (node (node (node (lf 1138823) (lf 6912811079) (lf 8658034801) (lf 1876163)) (node (lf 33537051025429) (lf 12544308438262509879316) (lf 3457359) (lf 33537051025429)) (node (lf 4094009387) (lf 62129454243881) (lf 3416479) (lf 4094009387)) (node (lf 12282380454) (lf 132506990543024) (lf 12483584058) (lf 12282380454))) (node (node (lf 22541666230281) (lf 1663051) (lf 3424519) (lf 15704342614)) (node (lf 1876137) (lf 1558296054712582170) (lf 3440993) (lf 1876137)) (node (lf 11142112669538808283150) (lf 9150634525732254580904) (lf 548880) (lf 11142112669538808283150)) (node (lf 11584834534455803985946) (lf 68727329415253) (lf 16643981347) (lf 11584834534455803985946))) (node (node (lf 3154255887) (lf 15906480331) (lf 3440943) (lf 16107044965)) (node (lf 127005875298439) (lf 1859683) (lf 3391851) (lf 127005875298439)) (node (lf 132503030849705) (lf 62129722712141) (lf 12482723864) (lf 132503030849705)) (node (lf 4228341815) (lf 70926621122617) (lf 136351119769646) (lf 4228341815))) (node (node (lf 30238247673875) (lf 7583965257) (lf 3506491) (lf 136355548954736)) (node (lf 58827831861259) (lf 1941733) (lf 3424627) (lf 58827831861259)) (node (lf 1089973376418857106) (lf 132507057627309) (lf 548892) (lf 1089973376418857106)) (node (lf 1728707) (lf 14020102025498824900700) (lf 12482953274) (lf 1728707)))) (node (node (node (lf 1204363) (lf 56630687883271) (lf 3187075) (lf 16107044931)) (node (lf 10478164998020038557708) (lf 14832836821) (lf 3359063) (lf 10478164998020038557708)) (node (lf 11879686315) (lf 66528037642281) (lf 3408255) (lf 11879686315)) (node (lf 66524279136281) (lf 1666395641519816786) (lf 1335382) (lf 66524279136281))) (node (node (lf 2885804043) (lf 58829040082955) (lf 3522841) (lf 16912449622)) (node (lf 56628540203047) (lf 6241869853) (lf 3539297) (lf 56628540203047)) (node (lf 11812593834) (lf 1630362445917470794) (lf 1875984) (lf 11812593834)) (node (lf 12617998514) (lf 68727329169461) (lf 100067235512366) (lf 12617998514))) (node (node (lf 26939175854093) (lf 15906611405) (lf 3211569) (lf 16912449637)) (node (lf 1384489) (lf 106994141370980030466244642) (lf 3539307) (lf 1384489)) (node (lf 1080961229026328744) (lf 68727060930605) (lf 1875992) (lf 1080961229026328744)) (node (lf 12685090993) (lf 1693423836756508728) (lf 13087719478) (lf 12685090993))) (node (node (lf 47832447000599) (lf 1728595) (lf 3277119) (lf 138555109113976)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 3178869) (lf 129204361732267)) (node (lf 34638441930791) (lf 1974385) (lf 1875996) (lf 34638441930791)) (node (lf 1646787) (lf 139104664527037) (lf 126456320278586) (lf 1646787)))) (node (node (node (lf 873787397950750854) (lf 7047028745) (lf 3293443) (lf 16643981379)) (node (lf 811043) (lf 188022327492678) (lf 3490135) (lf 811043)) (node (lf 15906250925) (lf 136905372803303) (lf 3539327) (lf 15906250925)) (node (lf 12416639145) (lf 134706483716275) (lf 1876131) (lf 12416639145))) (node (node (lf 1155085) (lf 129206375243915) (lf 3195173) (lf 16107044954)) (node (lf 96218610196615) (lf 8389369885) (lf 3359079) (lf 96218610196615)) (node (lf 26941189365777) (lf 130307900334283) (lf 16241278992) (lf 26941189365777)) (node (lf 68723570860061) (lf 136905641320661) (lf 11677646894) (lf 68723570860061))) (node (node (lf 10035389090457605750792) (lf 183623408467982) (lf 3473719) (lf 133056342933606)) (node (lf 12416524455) (lf 8929278099347788546210) (lf 3375473) (lf 12416524455)) (node (lf 92484965266054652776169490) (lf 139104396091627) (lf 16241279000) (lf 92484965266054652776169490)) (node (lf 12617973936) (lf 136904835801273) (lf 15369420854) (lf 12617973936))) (node (node (lf 1261038683667218452) (lf 63228026216531) (lf 3293509) (lf 1261038683667218452)) (node (lf 129205167055019) (lf 127558852821190) (lf 3408249) (lf 129205167055019)) (node (lf 11437260579666835947542) (lf 13577380161132188991568) (lf 16241279004) (lf 11437260579666835947542)) (node (lf 1745097) (lf 139104597409980) (lf 136351925076026) (lf 1745097))))) (node (node (node (node (lf 286727) (lf 1026937276964864194) (lf 8658067577) (lf 1597530)) (node (lf 50029725442059) (lf 1744981) (lf 3457357) (lf 50029725442059)) (node (lf 8633913990596238000266) (lf 1908841) (lf 3219847) (lf 8633913990596238000266)) (node (lf 101167352135846) (lf 132507057660081) (lf 12214255651) (lf 101167352135846))) (node (node (lf 79187223900077411688054791) (lf 14564335817) (lf 3514795) (lf 827478)) (node (lf 335907) (lf 50033349713947) (lf 3318163) (lf 335907)) (node (lf 11142112670088899674150) (lf 136905372803241) (lf 11677319184) (lf 11142112670088899674150)) (node (lf 1531963) (lf 2007157) (lf 16107044899) (lf 1531963))) (node (node (lf 1140973579) (lf 100344827939109294114947084) (lf 3309867) (lf 15436914790)) (node (lf 100617059360903) (lf 193522637176912) (lf 3211625) (lf 100617059360903)) (node (lf 11879702701) (lf 129207784521898) (lf 1335320) (lf 11879702701)) (node (lf 139100906021037) (lf 1135041812513980628) (lf 128654538260526) (lf 139100906021037))) (node (node (lf 15944596496403) (lf 925777) (lf 3391803) (lf 136355146301546)) (node (lf 1400875) (lf 958565) (lf 3506545) (lf 1400875)) (node (lf 837769598262853778) (lf 130307900154029) (lf 11677319196) (lf 837769598262853778)) (node (lf 811075) (lf 1121530463204868280) (lf 136351656640566) (lf 811075)))) (node (node (node (lf 1204359) (lf 6912925767) (lf 1056889) (lf 15436636262)) (node (lf 10478020865789331144716) (lf 14564368595) (lf 3490127) (lf 10478020865789331144716)) (node (lf 4094042157) (lf 66527500755017) (lf 3506557) (lf 4094042157)) (node (lf 1515577) (lf 132506722107568) (lf 1335363) (lf 1515577))) (node (node (lf 40133852274697) (lf 6107537483) (lf 3211535) (lf 16107044950)) (node (lf 1876141) (lf 1810525) (lf 3473761) (lf 1876141)) (node (lf 97318524510375) (lf 9150666052578913616040) (lf 1597456) (lf 97318524510375)) (node (lf 11584834533905444192282) (lf 68727329415221) (lf 16644333688) (lf 11584834533905444192282))) (node (node (lf 3154239499) (lf 14832771277) (lf 3457327) (lf 16108003440)) (node (lf 6715398561535624495238) (lf 63229100089443) (lf 3441003) (lf 6715398561535624495238)) (node (lf 16174686383) (lf 68726792478797) (lf 1597464) (lf 16174686383)) (node (lf 4228341807) (lf 70926621024313) (lf 138550143057966) (lf 4228341807))) (node (node (lf 47830433718291) (lf 5436416017) (lf 3522875) (lf 138554572243056)) (node (lf 90067113590792198824411146) (lf 2007269) (lf 3473779) (lf 90067113590792198824411146)) (node (lf 7852204085) (lf 8855504637150434525356) (lf 1597468) (lf 7852204085)) (node (lf 1859779) (lf 14020102025498824900668) (lf 12482986042) (lf 1859779)))) (node (node (node (lf 1335435) (lf 109964519030918) (lf 3195139) (lf 16107724912)) (node (lf 319523) (lf 16443449557) (lf 3408215) (lf 319523)) (node (lf 12684992683) (lf 62129453998121) (lf 3441023) (lf 12684992683)) (node (lf 66524279119897) (lf 1666395641519816754) (lf 737315) (lf 66524279119897))) (node (node (lf 5033287691) (lf 7181393995) (lf 3244315) (lf 1876058)) (node (lf 56628540137479) (lf 68725718605853) (lf 3162467) (lf 56628540137479)) (node (lf 11812593830) (lf 1630362445917470762) (lf 15435874320) (lf 11812593830)) (node (lf 12617998506) (lf 112434528969722038816768052) (lf 102266258800686) (lf 12617998506))) (node (node (lf 26939175854089) (lf 183623811153990) (lf 3162419) (lf 16913309820)) (node (lf 3825606697) (lf 133606435250403) (lf 3178861) (lf 3825606697)) (node (lf 1466419) (lf 68726792233005) (lf 15435874328) (lf 1466419)) (node (lf 1548473) (lf 136905641238745) (lf 12214517814) (lf 1548473))) (node (node (lf 47832446984211) (lf 50033618231379) (lf 3350935) (lf 47832446984211)) (node (lf 129205167038635) (lf 1612345848116068390) (lf 3342709) (lf 129205167038635)) (node (lf 34638441930775) (lf 70926084186217) (lf 15435874332) (lf 34638441930775)) (node (lf 1679555) (lf 139104664395965) (lf 128655343566906) (lf 1679555)))) (node (node (node (lf 1543626759) (lf 12101532530700077023240) (lf 3326211) (lf 16644595832)) (node (lf 1368227) (lf 188022327492630) (lf 3539287) (lf 1368227)) (node (lf 15906349229) (lf 132506789404841) (lf 196624) (lf 15906349229)) (node (lf 16711622839) (lf 134156727894226) (lf 15435874339) (lf 16711622839))) (node (node (lf 15944059559947) (lf 112163810721930) (lf 3309861) (lf 16241279066)) (node (lf 127005338443943) (lf 14832795852) (lf 3424615) (lf 127005338443943)) (node (lf 26941189333009) (lf 130307900334251) (lf 16643981328) (lf 26941189333009)) (node (lf 68723570810909) (lf 139104664576213) (lf 11677679662) (lf 68723570810909))) (node (node (lf 1204243) (lf 1712209) (lf 3506487) (lf 136354877866086)) (node (lf 15637749927) (lf 1876069) (lf 3408241) (lf 15637749927)) (node (lf 102816619585683) (lf 132507057873101) (lf 16643981336) (lf 102816619585683)) (node (lf 1597507) (lf 136905574121688) (lf 126456051843126) (lf 1597507))) (node (node (lf 1261038683667218440) (lf 50033618214931) (lf 3342661) (lf 1261038683667218440)) (node (lf 129204361715851) (lf 127558852821158) (lf 3424633) (lf 129204361715851)) (node (lf 11437233557518980268054) (lf 13577380161132188794928) (lf 16643981340) (lf 11437233557518980268054)) (node (lf 1876169) (lf 139104597278908) (lf 138550948364346) (lf 1876169))))) (node (node (node (node (lf 548871) (lf 1630279) (lf 8658067569) (lf 1876035)) (node (lf 50031738724379) (lf 7852433491) (lf 3359055) (lf 50031738724379)) (node (lf 1417261) (lf 66528037642343) (lf 3375485) (lf 1417261)) (node (lf 12349530290) (lf 132506990739664) (lf 12215148598) (lf 12349530290))) (node (node (lf 13356032135) (lf 15638077641) (lf 3547567) (lf 1876054)) (node (lf 10773348927599370633250) (lf 1558296054712647754) (lf 3375457) (lf 10773348927599370633250)) (node (lf 11142049619144025096206) (lf 136904835670185) (lf 12214255632) (lf 11142049619144025096206)) (node (lf 11584834534455804051498) (lf 68727597867123) (lf 16107462768) (lf 11584834534455804051498))) (node (node (lf 25839664226311) (lf 14027432139) (lf 3359023) (lf 15704342629)) (node (lf 127005875364007) (lf 23623368784) (lf 3309929) (lf 127005875364007)) (node (lf 132503030849709) (lf 1941613) (lf 11677319192) (lf 132503030849709)) (node (lf 16980091053) (lf 1135043461982748884) (lf 131953073193006) (lf 16980091053))) (node (node (lf 29139004497941) (lf 663569) (lf 3440955) (lf 138554169589866)) (node (lf 58827831877675) (lf 1876195) (lf 3359091) (lf 58827831877675)) (node (lf 1089973376620322978) (lf 139104396091597) (lf 12214255644) (lf 1089973376620322978)) (node (lf 1630403) (lf 2072701) (lf 138550679928886) (lf 1630403)))) (node (node (node (lf 1335431) (lf 5839052807) (lf 1056881) (lf 15704342595)) (node (lf 10478164980977407000588) (lf 14832804051) (lf 3391829) (lf 10478164980977407000588)) (node (lf 7315267629) (lf 57731273269289) (lf 3359103) (lf 7315267629)) (node (lf 31339772813337) (lf 1085497268139327664) (lf 1597603) (lf 31339772813337))) (node (node (lf 1138699) (lf 7181279307) (lf 3522833) (lf 16241279062)) (node (lf 125355869667490) (lf 6241869901) (lf 3490145) (lf 125355869667490)) (node (lf 96768768688294) (lf 1925227) (lf 704528) (lf 96768768688294)) (node (lf 103916399648939) (lf 68727597867093) (lf 16912449571) (lf 103916399648939))) (node (node (lf 3154239495) (lf 15906513101) (lf 3506479) (lf 16242221170)) (node (lf 8486285992611741450374) (lf 106993846205060452603936802) (lf 3457387) (lf 8486285992611741450374)) (node (lf 16174686381) (lf 68726792478765) (lf 704536) (lf 16174686381)) (node (lf 4228309039) (lf 1693423836756607080) (lf 102266795671606) (lf 4228309039))) (node (node (lf 30238247673863) (lf 7583965201) (lf 3162431) (lf 136355683172466)) (node (lf 102816082665643) (lf 1892455) (lf 3506547) (lf 102816082665643)) (node (lf 1499191) (lf 9298226494919463764140) (lf 704540) (lf 1499191)) (node (lf 827469) (lf 14020102025498824769596) (lf 12483076154) (lf 827469)))) (node (node (node (lf 1335443) (lf 1646665) (lf 3227907) (lf 16241279043)) (node (lf 352291) (lf 16443482325) (lf 3424599) (lf 352291)) (node (lf 15906218155) (lf 108807751456828358694338600) (lf 3473791) (lf 15906218155)) (node (lf 66524279021593) (lf 1666395641519685682) (lf 1335386) (lf 66524279021593))) (node (node (lf 13624500363) (lf 6107521035) (lf 3522845) (lf 15435874394)) (node (lf 88858040197222780681601030) (lf 6241820701) (lf 3309923) (lf 88858040197222780681601030)) (node (lf 11745444006) (lf 1630362445917274154) (lf 15704342544) (lf 11745444006)) (node (lf 12550815914) (lf 112434676557187076642734132) (lf 11677491246) (lf 12550815914))) (node (node (lf 26939175837705) (lf 183623811153934) (lf 3408183) (lf 128658296356966)) (node (lf 7046832169) (lf 8634112179769926238370) (lf 3342701) (lf 7046832169)) (node (lf 63225610018867) (lf 110016824868412175078228012) (lf 15704342552) (lf 63225610018867)) (node (lf 1548465) (lf 136905641238713) (lf 12214550582) (lf 1548465))) (node (node (lf 47832446984199) (lf 50033483997203) (lf 3547567) (lf 47832446984199)) (node (lf 129204227498123) (lf 1612345298024710182) (lf 3252619) (lf 129204227498123)) (node (lf 34638307581975) (lf 62129722695729) (lf 15704342556) (lf 34638307581975)) (node (lf 1745091) (lf 139104127525053) (lf 131953878499386) (lf 1745091)))) (node (node (node (lf 4764852231) (lf 14027399367) (lf 3350935) (lf 16912449603)) (node (lf 1400995) (lf 188022327394326) (lf 3359067) (lf 1400995)) (node (lf 8707709976289488486540) (lf 136904835915977) (lf 229392) (lf 8707709976289488486540)) (node (lf 136901614297257) (lf 134156727894194) (lf 15436374118) (lf 136901614297257))) (node (node (lf 24740957921293) (lf 1679437) (lf 3326245) (lf 16643981402)) (node (lf 100616656707719) (lf 193522637176912) (lf 3457383) (lf 100616656707719)) (node (lf 62125695688721) (lf 129758144512202) (lf 16912449552) (lf 62125695688721)) (node (lf 68723570745373) (lf 139104933028053) (lf 11677769774) (lf 68723570745373))) (node (node (lf 5570224147) (lf 663629) (lf 3522871) (lf 138553901154406)) (node (lf 12416589993) (lf 827491) (lf 3441009) (lf 12416589993)) (node (lf 133603213631667) (lf 132507057873069) (lf 16912449560) (lf 133603213631667)) (node (lf 581699) (lf 136905574121656) (lf 128655075131446) (lf 581699))) (node (node (lf 1261038683667202056) (lf 63227757748243) (lf 3424585) (lf 1261038683667202056)) (node (lf 129205167022219) (lf 1044962122311188646) (lf 3449251) (lf 129205167022219)) (node (lf 11437260579666835849238) (lf 13577380161131920359472) (lf 16912449564) (lf 11437260579666835849238)) (node (lf 1745101) (lf 139104060407996) (lf 704579) (lf 1745101))))) (node (node (node (node (lf 9518817198302440800262) (lf 5839069255) (lf 1056893) (lf 1597541)) (node (lf 10404224881745549475850) (lf 5704933397) (lf 3440975) (lf 10404224881745549475850)) (node (lf 3288703019) (lf 62129454243913) (lf 3391869) (lf 3288703019)) (node (lf 12349530278) (lf 132506990739632) (lf 12482723875) (lf 12349530278))) (node (node (lf 13745036271623) (lf 15638143177) (lf 3383707) (lf 15435874390)) (node (lf 1417385) (lf 1558296054712647706) (lf 3408225) (lf 1417385)) (node (lf 11142112670088899641358) (lf 8855486620552901755048) (lf 12482723856) (lf 11142112670088899641358)) (node (lf 11584834534455804051482) (lf 66528306159701) (lf 16241680498) (lf 11584834534455804051482))) (node (node (lf 1140973575) (lf 14832738507) (lf 3408175) (lf 15705350250)) (node (lf 127005338427527) (lf 193522637176912) (lf 3359083) (lf 127005338427527)) (node (lf 11879702697) (lf 68727060930667) (lf 12214255640) (lf 11879702697)) (node (lf 138551150198956) (lf 2039929) (lf 133052584837166) (lf 138551150198956))) (node (node (lf 46731190542357) (lf 7583965201) (lf 3473723) (lf 133057014022256)) (node (lf 58827831894059) (lf 1908965) (lf 3391859) (lf 58827831894059)) (node (lf 1089971177395601554) (lf 139104396091565) (lf 12482723868) (lf 1089971177395601554)) (node (lf 1663171) (lf 68727329366109) (lf 13087752250) (lf 1663171)))) (node (node (node (lf 1597575) (lf 6912794631) (lf 3162371) (lf 15705071722)) (node (lf 10478164998020038606868) (lf 16443416787) (lf 3424597) (lf 10478164998020038606868)) (node (lf 7315365933) (lf 66528037642313) (lf 3383707) (lf 7315365933)) (node (lf 31339772715033) (lf 1990771) (lf 704547) (lf 31339772715033))) (node (node (lf 1812062219) (lf 5167996939) (lf 3490073) (lf 16643981398)) (node (lf 1368103) (lf 8389369947) (lf 3514795) (lf 1368103)) (node (lf 96768768688294) (lf 59930565173323) (lf 737296) (lf 96768768688294)) (node (lf 103366643826858) (lf 68727597867061) (lf 16912769148) (lf 103366643826858))) (node (node (lf 9961448974183116652550) (lf 14027432077) (lf 3522863) (lf 16644874360)) (node (lf 8486322021408760414342) (lf 106994141352965631956762658) (lf 3506539) (lf 8486322021408760414342)) (node (lf 16174686377) (lf 68727060930637) (lf 737304) (lf 16174686377)) (node (lf 1432179320012849198) (lf 1693423836756607032) (lf 12214362166) (lf 1432179320012849198))) (node (node (lf 47830433718279) (lf 14027423944) (lf 3211583) (lf 138554706460786)) (node (lf 96218878664843) (lf 1612345848116297798) (lf 3539315) (lf 96218878664843)) (node (lf 34638441930803) (lf 9298240007367613317292) (lf 737308) (lf 34638441930803)) (node (lf 11953940565911115726914) (lf 14020102025498287898684) (lf 15369453626) (lf 11953940565911115726914)))) (node (node (node (lf 1597587) (lf 7047028807) (lf 3260675) (lf 16241942642)) (node (lf 417827) (lf 47834326425623) (lf 3473751) (lf 417827)) (node (lf 12685025453) (lf 108807751488355205353373736) (lf 3506559) (lf 12685025453)) (node (lf 11511025036863824265240) (lf 1666395090623021106) (lf 1335397) (lf 11511025036863824265240))) (node (node (lf 111062084059275) (lf 7181262859) (lf 3178789) (lf 15704342618)) (node (lf 100617059377319) (lf 6241755165) (lf 3342691) (lf 100617059377319)) (node (lf 1450033) (lf 1630361895557480490) (lf 16107044880) (lf 1450033)) (node (lf 1548349) (lf 139104933028083) (lf 13087653934) (lf 1548349))) (node (node (lf 10035389090457605750796) (lf 183623811121166) (lf 3424567) (lf 131956831289446)) (node (lf 11879653543) (lf 8929260084949279064226) (lf 3285391) (lf 11879653543)) (node (lf 63225878470707) (lf 110016824881924623227781164) (lf 16107044888) (lf 63225878470707)) (node (lf 1515697) (lf 136905641107641) (lf 12214640694) (lf 1515697))) (node (node (lf 1261021641035644936) (lf 63227623530515) (lf 3178821) (lf 1261021641035644936)) (node (lf 102816082649227) (lf 128108608643239) (lf 3375481) (lf 102816082649227)) (node (lf 11437260579666835947558) (lf 62129454063665) (lf 16107044892) (lf 11437260579666835947558)) (node (lf 1679561) (lf 139104597410012) (lf 133053390143546) (lf 1679561)))) (node (node (node (lf 2617434119) (lf 14564270279) (lf 3449251) (lf 16913031292)) (node (lf 1466531) (lf 136354006204616) (lf 3391835) (lf 1466531)) (node (lf 1433647) (lf 136904835915945) (lf 286736) (lf 1433647)) (node (lf 16711622825) (lf 134156727763122) (lf 15704342563) (lf 16711622825))) (node (node (lf 42333143965709) (lf 7315497035) (lf 3211559) (lf 16912449626)) (node (lf 127005875314855) (lf 23623073872) (lf 3506535) (lf 127005875314855)) (node (lf 62125695639569) (lf 129758144512170) (lf 229400) (lf 62125695639569)) (node (lf 12685107373) (lf 1135043461982863588) (lf 15369355310) (lf 12685107373))) (node (node (lf 5570256915) (lf 7583965261) (lf 3211577) (lf 131957099724906)) (node (lf 15637815465) (lf 860261) (lf 3457393) (lf 15637815465)) (node (lf 133602945163411) (lf 139104127639757) (lf 286748) (lf 133602945163411)) (node (lf 614467) (lf 136905573990584) (lf 131953610063926) (lf 614467))) (node (node (lf 32437539397651) (lf 63228026183699) (lf 3457353) (lf 32437539397651)) (node (lf 6862972516324592599178) (lf 127558852591782) (lf 3506553) (lf 6862972516324592599178)) (node (lf 11437260579116744491030) (lf 132507057856721) (lf 11677319203) (lf 11437260579116744491030)) (node (lf 1876173) (lf 1056831) (lf 1597526) (lf 1876173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a339c2e106a9 0x78c177467584c6 0x264178467783ba 0x88c10146798126) (w 0x19f628784b88cf7 0x12ec33fc4fd0891 0x1a0e27e84fa8d03 0x1a1627d84fd09b9)) (q (w 0x1112343c2d305f1 0x13f425444458a1e 0xb14345c4fb0d13 0xf32347c3cf0d1b) (w 0x14342004691860a 0x143c2524693884e 0x1a5e287850c8d2b 0xb1434cc401094a))) (q (q (w 0xbbc33e84f68d37 0x118234ec3050d22 0x108425e44618a1e 0x1a5e34b84f68d3f) (w 0x1362350c0db0655 0x1a9628686a38a1e 0x48a353c0f90269 0xac42bb46a98162)) (q (w 0x145c20046ab8c72 0x100421285188d5b 0x79c0f5833c8d5f 0x1ace13682c48d63) (w 0x1ad604f81610031 0x12e2229c50108a5 0x4541fc46a38d46 0xd641c246b78226)))) (q (q (q (w 0x1aee06282fa8d73 0x129a35ec3b7073d 0x6235fc5070a12 0x1412360c5ff0b22) (w 0x12bc2564427884e 0x122627084888d87 0x115a245c4af0915 0x143c24e441f883e)) (q (w 0x118a363c4a50d8b 0x165400c46c98a12 0x187c00c45958c06 0x162400c46038b5e) (w 0x107423d45898bce 0x1172365c43d03de 0x108422546af8d5e 0x16662cc80188897))) (q (q (w 0x1b3617482eb07ed 0x1242367c4fd0929 0x161400c46d18a1e 0x109422745858ba2) (w 0x121e3678486889f 0x141a369c6d10949 0x12b416146d58a12 0x50c05644238846)) (q (w 0x1b5e32985af0b96 0x1b5e36b81470b95 0x164631285910159 0x1b6617482eb07f1) (w 0x16be32985af0159 0x1076052841d0879 0x6c221ec3b707bd 0x111425246db8382))))) (q (q (q (q (w 0x1b760a581d8888b 0x69c36fc6c908a9 0x1afc16346e182fe 0x1b8e1db839c858f) (w 0x1212372c2d3067d 0x1ba625286e78a1e 0x142424f46eb84ae 0xc64313449f8926)) (q (w 0x102c2f146ed8c56 0x115e33f84568ddf 0x19fe32c82790c69 0x62378c30505e5) (w 0x196a379c5810b6e 0x3dc09846f58816 0x33604d80cc8def 0xca237cc0db0715))) (q (q (w 0x1bee1c48387044a 0x1bf605b81470265 0x19a228bc4af0a2d 0xf7237fc40d0816) (w 0x612380c2e705d6 0x89c1c5470382b6 0x108426f47058446 0x44c08d83408843)) (q (w 0x131e28784c689bf 0x682383c68507a1 0x13f42744709814e 0x1c2e1c9846509d3) (w 0x1392386c50f09c9 0x13dc1e84427884e 0xdb6174836c89cb 0x115e094845702ed)))) (q (q (q (w 0x10dc387c501081d 0x139a388c0a5000e 0x6dc1f547138a12 0x104420780068e2b) (w 0x10462848446881f 0x71c0ec446388c6 0x17e407385c88e2f 0x1096212846a8e33)) (q (w 0xb5a235c191079d 0xf4216bc0a105ca 0xd6419f471b8d16 0xe8c0db83fa8e3b) (w 0x1c1e383837c8e3f 0x139a390c6df02ed 0xe8c1fd44e78822 0x138426647238556))) (q (q (w 0x4c2392c467099b 0x4c2393c113022e 0x55c0d3472981ae 0x1cb628484c88e57) (w 0x6442a6472f88aa 0x1cce0cc81d88e63 0x132239ac34507f9 0xa541fe44118822)) (q (w 0x1cde09b81328993 0xdea39cc1c107f5 0xd1c1f7473b826e 0x1cfe1a3837a8e7b) (w 0xca23a0c4fd0975 0x1d0e1c2838901be 0x1d1618183a307b5 0xc9a3a3c30307c1)))))) (q (q (q (q (q (w 0x1d261ed83df01c2 0x150e2a585430031 0x11da26ec4dd06f9 0x11de0f780070e1e) (w 0x19c031802b004e 0x2b22a5c07900f6 0xc0c1ee470f81ba 0x1d360df81b28e97)) (q (w 0xfda365c6cb0149 0xb9416a474f876e 0x1d4610f821285ab 0xe6a3a9c4af09c5) (w 0x3841ef4755852a 0x5741d0475787b6 0x100434b83ce8eb3 0xb023adc3a50d2f))) (q (q (w 0x65403d475d8d32 0x8d423b475f8052 0x87417f47618456 0xb4c1cd4763844a) (w 0xfdc08d80ac8ecb 0x53c1c347678eae 0x1dae37482bc8ed3 0x1dbe131876d84aa)) (q (w 0xe2a3b8c3470661 0x1b4c16247738632 0xf823bbc29d0eeb 0x9cc23b470f8e1e) (w 0xc0c1c5477984f6 0x1a3634683d08ef7 0x1ca409a477d860a 0xa9c36382c08e53)))) (q (q (q (w 0x1d4e3a984ac8eff 0xb0a3c0c26306f5 0xfc41b7478384c6 0x29c06b81b30716) (w 0xf123c2c0cb02c6 0x2b41f0878786c2 0xe843c280bf0302 0x87414082fb0736)) (q (w 0x84c3a881f90442 0xcaa3a8c2d3067e 0xee4056878586ba 0x2b41ef87848f13) (w 0xe6c1ce828b0302 0x1e1606d82030f12 0x2b23c5c5b70501 0xc743c5839b0f0e))) (q (q (w 0x36c065878503f2 0x16fc2c082f90602 0x8e43a882d30b6e 0x16fc2c08343067e) (w 0x8e600882d30b6e 0x8e41d080fd02c5 0xc76008858105a6 0x94a3a8c153073d)) (q (w 0x10023c2c2c50dd2 0x99429145158a2a 0x16cc0db81b28f0f 0x172c0e482af07de) (w 0xcec0a9835902f2 0xc141cd839f0b8a 0x116c23583d10746 0x143c25784f70a0a))))) (q (q (q (q (w 0x1c414e84910932 0x15140c885b90416 0x16c418e85c1068a 0x1e361ac85ca8f17) (w 0x16ea3c7c2af0b95 0xd74056478b8f16 0x2b23a4c7570e92 0x6cc26f8791833e)) (q (w 0xbbc18183dd02c6 0xa7424c84af097e 0x15123c9c5bf0b02 0x16e4105879300e2) (w 0xe6c1cf82c90676 0x1e4e2e085b10772 0x100c3c6c78d0b89 0x1a2416047958812))) (q (q (w 0x1e543c54689892a 0xc7400887930b92 0x1034203878c863b 0x1e5e18d82fa8f17) (w 0xeec056836f017e 0xb4c11c839b01ea 0x3d60fe85bf0b02 0xd6416282630b89)) (q (w 0xabc28785cb094a 0x1e66200875d0a1a 0xab4130806f0ef1 0xb04162829d0532) (w 0x143c27084a5092e 0xc0c17784b9097a 0x15fc2da819b07ba 0x16ec156c20b0b7a)))) (q (q (q (w 0xee41cd82c90a8a 0x3d42dc85c1005a 0xc2c17744bd863a 0x128c25a82d10ec2) (w 0x1bc03580070832 0x12bc25f85450416 0x9941628785095a 0x16f42bf85b50a46)) (q (w 0xb02037c20b005a 0x171425283590f1e 0x1ddc24882630a1e 0x82c196806f053a) (w 0xa0c2dd806f8b72 0x3323c7c38f0b92 0xb44177479b81ae 0x12f43c7479d896a))) (q (q (w 0x1e2c18e80f50b82 0x1704141806e81eb 0xe6c1dc85c90f2a 0xd419c85bb0472) (w 0x1262037c38f01ea 0x82c14e84010a2e 0xe8419d81b481eb 0x1e642dd42398d6a)) (q (w 0x16dc11c85b30392 0xc7628884008473 0x8e219cc2b90eb9 0x45407f423980de) (w 0xcee1d083430d6a 0x96c0c1879b0715 0xaf40c585c50606 0x129c1e78691079a))))))) (q (q (q (q (q (q (w 0xfa4283850909f2 0x17242dd85c1055e 0xe8c1dc83bb0b96 0x8e42d8815f073e) (w 0xd1419d82d30f16 0x16042db806f0032 0xcee2db823a8473 0x1be03781fd0472)) (q (w 0x1e1211cc2b10ac5 0x82c15682350f0e 0xe6c16485bb0b72 0x2c1dc85450f26) (w 0x1d72005c5c100de 0x142428842ad855e 0x7ba25ec4010a0e 0x129c160447b88f6))) (q (q (w 0xfa427cc5070a12 0x172c3c7c2af0a2f 0x2b23c9c3a30776 0x17140c3835d0332) (w 0xbbc17a8305015e 0x1e323cdc5bf0b02 0xb0416282af04c6 0x1e7e28784a50f1b)) (q (w 0xe6c164879b0972 0x82c1a285bb0f26 0xa723cdc5b10b72 0x12fc24882f502ea) (w 0x12b425284af0a1e 0xb2410587990f1a 0xd142dd87930736 0x2c2e4879b0b72)))) (q (q (q (w 0x7f419d400b8b82 0x2e03780090016 0x2b41b780c10f2d 0x1e3601282fa8183) (w 0x304053878905f2 0x7f4169839b0776 0x3043c5800a8183 0x2e2df858100de)) (q (w 0xaf2037c37f07b5 0xbba060c50d0d2a 0xc1413183790d46 0x126625784988d2b) (w 0x3fa07ec0fd0d69 0xde2351c1630022 0x171418286910d0a 0x11d422e46858b82))) (q (q (w 0x1714131868488bb 0x1e263a982bc8d0b 0x1e4e131878b86f2 0x7623cbc26f0715) (w 0x101c2e54799829e 0x142425387828f37 0x1e861d183e90a0e 0x1e8e2e584050736)) (q (w 0x6b40ec81370f01 0x10040e485b3033e 0x141c284851109b6 0xe8c1f483c5015a) (w 0x16fc2c0839b0686 0x136e2d885cb080a 0x1e2c181879107b9 0x141e2e285bf0b02))))) (q (q (q (q (w 0x14462e483050f15 0x136c1cc82630a0e 0xabc2e085c5080a 0xc0c3c544db8b96) (w 0x98c288819d07ba 0x136c05687a30732 0xd8c12483450b02 0xd6c2e085c5080a)) (q (w 0x80c1af85cb055e 0x136e2df85b70016 0xabc26d87a1073d 0xd6c2e28405068a) (w 0x2c101835f0b96 0x136e2dd85bf0b6e 0x9405f80fd0d45 0xf1418f82f905f6))) (q (q (w 0xe6c1d08343015a 0xd7c1b184db05a6 0x160400582030492 0xb0a005c5b70b7e) (w 0x10343c940fd8d8e 0xa643cf849089b7 0x82c14c45078416 0x98c3ba82988a23)) (q (w 0x170400582710416 0x1a9635284008d47 0x16e42e2840d0d45 0x12a4367829a8d47) (w 0x16ec13885068eeb 0x141e2e0800b0b72 0x141c3ca87490b91 0xd6c101828b051e)))) (q (q (q (w 0x16dc2df85810d46 0x3641f045078016 0xfea351c31f05f6 0x80c145828d0ece) (w 0x1e0a1afc35f076e 0xa9424e850f094a 0xdbc08a83430452 0xe8c3c7449d83fa)) (q (w 0x2c1af85cb068a 0x1d262c085bf0b6e 0xe74030849d0501 0x141c16982710e92) (w 0xd7c2e582af0b8a 0x16042df85b70016 0x1d2615c8562893b 0x84a24ec49d0b75))) (q (q (w 0x1d9e17c82fb004a 0x1a8617c86a10601 0x1d9c131830306f1 0xa64248850f09b2) (w 0x9c41a285b70b72 0x1a8410285c50016 0x16fc28382d3093a 0x1d9c18d80ac893b)) (q (w 0x160424e835d05a6 0x127628385b70b7e 0x1e542e4835f0f35 0x16dc2df8581093a) (w 0x66c0c3400b8016 0x306060840086bf 0x128c3ce449d84c6 0x1de420c83070a0f)))))) (q (q (q (q (q (w 0x8d413d801b000e 0x19d412b8299053a 0x143c25f84850922 0xaf425684a5095e) (w 0xc9a350c2630416 0x1e461f0878f81b6 0x16ea3c9c2a107c1 0x172c3a782ab0d42)) (q (w 0x16d415786a08f2b 0x17142e085bd0afe 0xcb41c7879b8b72 0x16fc2db8203047a) (w 0xaf23cec5c5081a 0x16ea3cfc29d0da6 0x10342dc87950f3a 0xe3c2de857f0b6a))) (q (q (w 0x8f42e0800b065a 0x17142df85b70406 0x1e7623c81ee8f2b 0x10ec17784a30412) (w 0x34c1cd80a50592 0xdf41d183ad075e 0x12fc271869107a2 0xd4425684af09fe)) (q (w 0xc14204878b057a 0xf141cd47a184c6 0x16d415787a08f47 0x172411e85bd0afe) (w 0x43426e47a58b82 0x134c27d835509fa 0xe8c28083cd0d0a 0xb24168839b0966)))) (q (q (q (w 0xe3c2de857f0b6a 0x17041828409065a 0xfda1aac5c504c6 0x143c25282bd0556) (w 0xbbc34e84b90746 0x98c2e083050812 0x82c1aa84b38b8a 0x12e634583cc86ab)) (q (w 0x17043d283550b95 0x16e42e485c5047a 0x16fc2db82030f2a 0x2b21aac5bb0016) (w 0x92c26f83850646 0xedc3a783f9048e 0xc0c283847889a7 0x984139838503de))) (q (q (w 0x12ec15e829904b6 0x143c27e84a5092a 0x7be105850d0a26 0xe6c2d883d5030d) (w 0xa7416480af02ea 0x12fc24882ef05e6 0x12b425284af0a1e 0x1e1c15e41758606)) (q (w 0x11e6105838502ea 0xe1c08882a10e1d 0x91415e834102ea 0x7bc200847904b6) (w 0xe3c2de857f0b6a 0xabc203823d065a 0x16dc10184d30b96 0x82c2c085bf0016))))) (q (q (q (q (w 0x5d61aa85c10b72 0x7c13d82730ec1 0xbd412982990616 0x12fc242849105de) (w 0x12b425284af0a1e 0x82c20582bd0f3e 0xb242dc8239003f 0x1d0c12d8245067a)) (q (w 0x15fc2da81750b92 0x80c2e0800b0b7a 0x5d61aa85bf0b6e 0x16ea0f7c6eb0589) (w 0x12bc250417582ea 0x8ac3b586748473 0x17143cd820b04c6 0xabc2dc85c1071e))) (q (q (w 0xe1412d82bc84e7 0x129425d82ef0606 0x1434289850f09fa 0x1004137847885df) (w 0xe6c164820b05de 0xcb413982af0b82 0x5d41dc81fd0016 0x71405642738b72)) (q (w 0x1d3c1fc82910eae 0x160413982ef8b96 0x5d41dc800b0b7e 0x160420382ee84e7) (w 0x16ea177c3b90b7e 0x5d400582ef04e6 0xbbe1a7878a84e7 0x8ea185c4b30b95)))) (q (q (q (w 0xd5619f833d006a 0xd541648787003d 0x16dc2de857f0b6a 0x98c1774479855e) (w 0x1a72177c3050f42 0x82c177869507ce 0x15fc2da85c50616 0xe6c164840b0b7a)) (q (w 0x172a177c5c10416 0x7c15582af07ee 0x16ec2de857f0b6a 0x16fc177874304b6) (w 0xb242dc85c90b82 0x7e00582730736 0xeec2e581fd08f1 0x16e400f85c10b76))) (q (q (w 0x9cc00581750b92 0x5d615580c0803f 0x3fa139c20b04a5 0xcea177c1ad0226) (w 0xcf437281fd006a 0xc2e00f800b05a6 0xf54056811103b1 0x1d9c2df8581063e)) (q (w 0xbbc1cd83fd0f46 0x160437283a1006a 0x16dc1858203048e 0x2c169833d0b7e) (w 0xc641c2401f803e 0xcee0cd85b08617 0xb5a1ddc19b07bd 0x28416a42d783d6)))))))) (q (q (q (q (q (q (q (w 0x5a604f816885ab 0xa02065c09b0195 0xbac1e0428183d2 0xf0e17583c28783) (w 0x84a16cc0a105b1 0x27c0b341e583ca 0x3fe04e80fe82cf 0x402081c09d0205)) (q (w 0x79c11d4101813a 0x33e04d80ce8427 0x59211dc2eb077d 0x27c0b14165813e) (w 0xefe17583c482c7 0xc9a1b5c2e906d5 0xb9c195432785ce 0xdbe174836e8657))) (q (q (w 0xbba194c2e70651 0x102434842ef813e 0xc5616f8314878b 0xed218bc2df062d) (w 0xb8c1d943b585c6 0x56604b81588767 0xd5a05ac0930169 0x254075435785c2)) (q (w 0xb3e04c82ce81d7 0xb42166c0990599 0x102c23542d18132 0x11ae20686b287cf) (w 0x1dba23cc7310c5d 0x7243704485881a 0x12560ef87608923 0x1e2a250c1e10ef1)))) (q (q (q (w 0x102c3be44ad881a 0x106620c80068967 0x1a20dc41b000d 0x105400344138826) (w 0x1e20b8006882b 0x292011c4290045 0x10e40524417886e 0x29621d80a48853)) (q (w 0x73a21bc471039d 0x11b40e7443988de 0x10ee23f821a839f 0x90a10dc47d0435) (w 0x1204121446d8906 0x11be24682888487 0x1002144c48f0511 0x142412144018a32))) (q (q (w 0x11be284846e8487 0x86a011c4fd0045 0x13f4144421b89fa 0x10ee270843a8513) (w 0x10ba236c4e108d9 0x11d4216442f895e 0x10c623a8430885b 0x110221ac4750869)) (q (w 0x14040e744418a02 0x104e2818412839f 0x1052214c5030851 0x135c003441589ea) (w 0x10662518418800f 0x106a238c4a30f39 0x26c00c441b88e6 0x28605080188137))))) (q (q (q (q (w 0x6204ec09d0031 0x162c00c409f813e 0x11d62cb801888e7 0x6223ec59d0031) (w 0x169400c447f8b4e 0x120e2b080188903 0x62246c5ab0031 0x148400c448f8b42)) (q (w 0x3600680ac8033 0x2b2009c0130159 0x16340564015802a 0xb3e0f182ce815b) (w 0xb42166c1e30599 0xb7416742d183c6 0xb3616e82cc859f 0x1662168c2dd05a1))) (q (q (w 0x7ac16a44a38c12 0xb6617282d885ab 0x11ca050c1eb0141 0x181c23a41db83b6) (w 0x2b630480ac88e7 0x11fa23ac60b08f9 0x184c240447d8c2e 0x12062b5848288ff)) (q (w 0x123a241c61b0919 0x14ac00c448d8c1e 0x123e20582c48033 0x9ca156c4070559) (w 0x72419d44af8466 0x12ee030839c8677 0x134e009800d013d 0x12ee1cd84bb0501)))) (q (q (q (w 0xdea26bc2510711 0xa343aa44dd8d4a 0xe7414783a089c3 0xe2c08c836c851f) (w 0xb241d044f5870a 0x13f620d84b689f7 0x4c00a800d0de5 0x54c138839e8a03)) (q (w 0x13ee13884fa8a07 0xff2283c15f0309 0xd1c26e45098382 0x11c107825689bb) (w 0x16fc0cf8500841f 0xcee19d85b28a1b 0xa6a287c3450e75 0x11c4262451380e2))) (q (q (w 0x131627e82cc88e3 0x1b2a27ec3a50b95 0xde228cc351069e 0x9e42dc4521868e) (w 0x15861ae83868a57 0x14022b5c6c30589 0x9c415245018b7e 0xcf411482a48b03)) (q (w 0x162e00f82d304e2 0xfa22c6c41d09a9 0x7dc1aa4597868e 0xe24112838686ab) (w 0xb4c1aa858a8b33 0xb4c3d143558b6e 0x1676169833c8b17 0xbd22d0c26f0709)))))) (q (q (q (q (q (w 0x6c20d40b5816a 0xce12b82530066 0x1ab436187870589 0x169e13182c48b4b) (w 0x7a2d5c4f907d9 0x162e2df858b03f2 0xdba2cbc3a50b2d 0xd0c005811503ee)) (q (w 0xbea005c2d30b3a 0x6ca110c3010442 0x1dd4160459d8382 0x162c11485808c0f) (w 0x3cc0d945818016 0xde2304c1bf0b17 0xf7212fc25f069e 0x66c0ec460b8746))) (q (q (w 0x185e35f83ee8c1f 0x186e15c81b90586 0xbec17c80250195 0x32e1908202804b) (w 0x19d617c821f0ecd 0x19ee148824b0cf5 0x1a1620b844101d5 0x10841f4874506f1)) (q (w 0x1a4625386d50956 0x1a562a280710b61 0x19d234ec2790a21 0x12b2352c5b705a6) (w 0xf82256c263068e 0x1b0c26746b38336 0x15ae2b584e28d7f 0xfe2290c2630a41)))) (q (q (q (w 0x6fc0ec46e186ce 0x1bce06f83268dd7 0x80a387c35b0405 0xd841fc473b877a) (w 0x1d1613682c28e87 0xfb23a7c75306f5 0x1a2c1604753874a 0x1d560e285008d17)) (q (w 0x7a3b0c1f90575 0xa2c150476f8516 0xa7e3b7829e8eeb 0xde23b7c31b0ed1) (w 0x12e4162456b8ad6 0x9a6134830f0973 0xdaa3bcc02700ed 0x9e414d477d83fa))) (q (q (w 0x1e5613c82988f17 0x14023cdc07102f9 0xe141c58367029e 0xfec1b2873a870b) (w 0xc84191875507fa 0x140239dc5bf0b6e 0x1e861c4879d829a 0xd9c1c0850d03b1)) (q (w 0xe1419187550f42 0x10342e2840b0b92 0x1d521c2c4070b96 0xf723d0c3fd0ed2) (w 0xd9c101850d0526 0x19ec39d87a106ca 0x17242df85b70446 0x172c20685c50816))))) (q (q (q (q (w 0x80a1b2c385080e 0x1d5412583f9052a 0x8941bf83230e76 0x1e72112c5bf0b6e) (w 0x7622dbc3870ed2 0xd9c28683e307e2 0xd9411285b70706 0x171420585c9070a)) (q (w 0x89620385cb081a 0xf821b2c48b099d 0x8942d24383833e 0xe1608c83f8844b) (w 0x95c21d80530281 0x1464214820908a2 0x16d42de83a90756 0xde41be810d0afe))) (q (q (w 0x14e11283ff0842 0xeae15c86170581 0x1dfa21dc6eb0a01 0xffc2d980850a56) (w 0xc7c02985c0899f 0x1b9c267843b01a2 0x158c15c83ed094a 0x7640db84a70daa)) (q (w 0x12ac210837d026e 0xc0c1ff8263058a 0x1a842dc4053844a 0x171c1aa85c10877) (w 0x15fc2da85bd00a6 0x170c12f84a50d8a 0xae41bc83450a42 0xb1425584210ac6)))) (q (q (q (w 0xf6418183ff04c6 0x171a029c5bb044a 0xd1c1d285c3053e 0x129c36a83ef07da) (w 0x6dc2b182b90582 0xcac06f80e103b2 0x171411283ff0b92 0x171402982270b96)) (q (w 0xa4c1e140538b96 0x11aa14fc3dd04bf 0x16aa1aac26d0e9e 0xffc2b184cf8572) (w 0x1062295c1b7044a 0x1e14031806d046e 0x86410b807d00f6 0xfc12145a587fe))) (q (q (w 0x8b62d2847b045a 0x1a942e0843b0b75 0x15fc2da85bd0877 0xffc1f4834f065a) (w 0x1b541e1838f0746 0x158c15c82c1094e 0x172c2e2822507fe 0x145a2d2c3dd0526)) (q (w 0x8941ff85630572 0xd1c1ee83a30b96 0x172c2e285a50b86 0x5ec3a885c68a2f) (w 0x144c057827104f2 0x170422e86d105fe 0x81410584b1094a 0x1c4131879f057a))))))) (q (q (q (q (q (q (w 0x15142dd85b9055e 0x62c1eb819b0b62 0x171411283ff0a2e 0x148a0bdc0530b96) (w 0x4dc11283ff06aa 0x9dc0b781588a2f 0x114c16683910726 0x146420e8417096e)) (q (w 0x6ec0dc831102b3 0xfb41e683c5079e 0x12a438686d50d06 0xae416084a5094e) (w 0x16f41d282690ac6 0x8941ff857f0b6a 0x148a0b7c351068e 0x1704182837d04da))) (q (q (w 0xb0425584210d4a 0x5bc2e385630572 0x4dc28b83470b86 0x171411283ff03b2) (w 0x9de1ff84ce84d3 0xd1c1a7843b0b85 0xb0425386d507de 0x158c1d282b90b8e)) (q (w 0x16f413481b70a56 0x8941ff857f0b6a 0x3aa134c5c90b8a 0x1e02118c3330462) (w 0xc3c1d783ad0a32 0x1a0c1e883cf0622 0x16f425584a90842 0x8941ff857f0b6a)))) (q (q (q (w 0x8941ff8782859b 0xfbc1ba83d08723 0x12a436a8683059a 0x8b42e1443b894e) (w 0x11b4114800b0872 0x114423d8141007e 0x6e4214841d014a 0xb341f783770216)) (q (w 0xeb42e085c70a32 0xc4418783a5075e 0x1a0c1e883cf060a 0x129c25484310daa) (w 0xae41c884b10956 0x9a40c585450ac6 0x16f4029817b0b92 0x8941ff857f0b6a))) (q (q (w 0x1462029c5cb0b8a 0x5620bdc3af075a 0x6ec0dc8311061e 0xf3c1e683c5037a) (w 0xe941f6859707d2 0x1b54252870d07fe 0x5662548683094e 0xffc1d2816f07d1)) (q (w 0x6541e8416f844a 0x170a116c3ff0622 0x11b4114800b0462 0xdf2005c141007e) (w 0x1084291826d0e8e 0x4dc1ff82c10956 0x16ea118c22503b2 0xc142e385c10b02))))) (q (q (q (q (w 0x170c11885c902de 0x9b41aa837d068e 0x17140ec81370a46 0x12ac21084a50d8a) (w 0xffc16084a70daa 0x8c62e58053044a 0x16ec134c085054d 0xf441388191039e)) (q (w 0x105c10a830f003e 0x171c2a2822d02f6 0xf7c2e4816f075e 0xe8c1a383510b86) (w 0x6dc29583ef0ac6 0x1b1436a86830462 0xb0425284a70952 0xffc2bf85b50b7a))) (q (q (w 0x172c02985c5044a 0x10ea0b7c5cb0e92 0x170a0e7c22507fe 0x143419d83470c12) (w 0x148c13682c30d22 0x2a118c22507fe 0x11ec2288441059e 0x10a420b85c1096e)) (q (w 0xc3c1bb83ad083a 0x171c06a8375060a 0x5640dd83d1079e 0x131c341810b0372) (w 0x12ac25482cd0ac6 0x16f416081cf094a 0x8941ff857f0b6a 0x17240c585cb0b8a)))) (q (q (q (w 0x14c0b785c50462 0x2e2e587490b96 0x6d2029c0f70365 0x8cc15440f781f2) (w 0x5400985848217 0x994292416f8bb2 0x8c60a5812e839f 0x5ba166c2b10efd)) (q (w 0xa2c1cd416f801a 0xb2417c428b8526 0xc4607c81b2859f 0xcda19dc1450261) (w 0x10c25043778466 0xb0436382a48723 0xcfc1248212875b 0x1ba412a44398686))) (q (q (w 0xb1410d84a88877 0x17640b744418056 0x114e06d80ce82df 0x1cf228bc0bb025d) (w 0x9ba163c26d058e 0x3140c3452b848a 0x27404d81348b03 0x169639081a68b0b)) (q (w 0xaea231c4630349 0x16ae1fd83f904a2 0x193a2dac1570729 0x1c4c1ca45b78e02) (w 0x176622781228b7f 0x1c4233dc15702ed 0x1baa16ec1e305ba 0x118c0944691829a)))))) (q (q (q (q (q (w 0x1a8612d877a88c7 0x1c42352c7050e1d 0x23a01dc03b007a 0xe4a01ec08100c6) (w 0xedc25d408f8596 0x70c1fc46e98516 0x58c17384d306c2 0x184374875707b6)) (q (w 0xedc1ce839b03d2 0xcfc12483428dd3 0x1c3e10582568493 0x15ae20682630ad5) (w 0xb02145c28b0975 0xd7419f47218572 0x1d1e08d81b28e77 0x1d5c26980f3067e))) (q (q (w 0x7a41ce806102c6 0xe6c14583db05ce 0x1d2620283788517 0xaa23a7c26304a9) (w 0x3f61ff82b101fa 0x3ae07584190885 0x1934009800d08f9 0x51c0a1800c8887)) (q (w 0x51c0a184d28ea3 0x4c00685888ef7 0x7242ea47818bde 0x26c097479d8bd6) (w 0x2b4009800d013a 0x1e8e36184ec8f43 0x1e023d2c2790efd 0x543d047a7802a)))) (q (q (q (w 0x1ea607681b28f43 0xefe1ce828f077d 0xe1c1c5824d06d9 0x8cc13280fc8f57) (w 0xf3a3d7c0850f5b 0x9943b6468b8d16 0x994119876c8f63 0x8840f2476d87fe)) (q (w 0x1ed616983008f67 0x6ca3dbc2d305f5 0x13241e047b98386 0x1eee158876c8993) (w 0x7ba3dec361067d 0x1c9c0d941ef84ca 0x132411d47bf81da 0xabc158857c8477))) (q (q (w 0x1e263c4837c8993 0xb323e0c3ff0b4d 0x7f413747c387fe 0x148c3d685c28f8b) (w 0x12ca3e3c5bb0ac6 0xffc0f747c984ce 0x1e040e4816e83df 0x1f2e15885668f03)) (q (w 0x540b781c90bdd 0x1f3e37382548f9b 0x152a3e8c359070d 0x8cc12947d380da) (w 0x1f5e11982548fab 0x8cc16086bf066d 0x3235fc3ff0562 0x1e8c1ca47d9833e))))) (q (q (q (q (w 0x16ec0e685d48f47 0x15bc15c863e8fb7 0xe9429c44c98992 0xffc34547dd8a7a) (w 0x174c0e685b88fbf 0x1f8e1db83f88fc3 0x1e2a3f2c20b0eed 0xffc30346898d12)) (q (w 0x148c0e685248c0f 0x8d411584a08fcf 0x946128836a8fd3 0x10e21b5c20b03dd) (w 0x3e41a1443981f2 0x7ec17387668fd7 0xfe412883fa8fdb 0xa5412582ba84a3))) (q (q (w 0xf7c113878e8fdf 0x7e43c8478f87ba 0xf0e3c783c30526 0x4ca3c8c1f90f89) (w 0x1fc606e87c581b2 0xff23f9c1c103b1 0xe1a3f7c3f90fde 0x67c3f947f58632)) (q (w 0x1fe61ac83f88fef 0xcca3fdc19f07b9 0xc7c17d47fd81ce 0xac01486ca8fff) (w 0x101c20586709003 0xbce10582f29007 0xfaa402c2330cc9 0x7140ec4427884e)))) (q (q (q (w 0x3ec09848078286 0xf7414986a49013 0x4ca352c3e10f56 0x203606f880b81b6) (w 0x1232407c3230f55 0x191c3ec8013002a 0x4ac0d947d9833e 0x1c43f2481183b2)) (q (w 0x174423a85430bfe 0x2b405b80bb04c6 0x150e1ff809b08fe 0x14b431882c70c55) (w 0x82c33f45d18c52 0xa6c13883a1053a 0x129436885d100e2 0x15722e8c3ff0582))) (q (q (w 0x155428d8557058e 0x177c16385e49027 0x204c2e885dd0a4a 0x1fb43d045d187fe) (w 0x1eac2e847ed8176 0x1e822e8c7ed08a6 0x204e17282d50176 0x132407c81ad0ba2)) (q (w 0x7540df81c10262 0x5c3818811036e 0x1e8437c8542802f 0x9bc40881d5037e) (w 0x26c0f981f10946 0x75437b4017802e 0xb643f641f180a6 0x60435a80f9019e))))))))) (q (q (q (q (q (q (q (q (w 0x1efc0d881b3015a 0x5c0eb81d301b2 0xa841ed401783e2 0x7ec175820105ce) (w 0xaac39a837a83e3 0x98c349849d09b2 0x53c0a6816e83e7 0xb660f582d887b7)) (q (w 0x134a251c4050e7d 0x100c3a944d3802a 0x150e202873c89b3 0xb722e8c7cd0f01) (w 0x10343c142dd8132 0x148620685208df3 0x1e3a075c09501d5 0x29c40747038e02))) (q (q (w 0x100e201875a8e6b 0x146224ec40d0939 0x10341aa451985c2 0x133e20384ce8e7b) (w 0x11020bdc2e102f5 0x1034163426b84d6 0x110620584b8858f 0x84a1aac40b06a9)) (q (w 0x12e619e833f006a 0x165a269c0ad09a5 0x101c30d44098812 0x7ce20681f28b2f) (w 0x82c132804904ad 0x1cfe38486ea8c37 0xb123a9c5ef0f4d 0xf641c3475b87fe)))) (q (q (q (w 0x1e06252875a87b3 0x1e0e023820d04ad 0x2d62ed830d0169 0x1dfc186c7e90551) (w 0xffc2ea82b1010a 0x159436285d70b06 0x1b9c0e485250f06 0x1e340f2478f8f02)) (q (w 0xb4405a868705a6 0x1ebc3ca85dd0bc2 0x159433e86d10396 0x12a410d8303042a) (w 0xcc25b802b0eb6 0x7bc0218413087e 0x1e0437385250f06 0x1ddc03585830b9e))) (q (q (w 0x151c1ff878f040e 0xae0d1879d0392 0x1b2a05ac24d04dd 0x22c15a82b7021e) (w 0x1fe03f8063011a 0xae0e4802b0ba5 0x22e1ff80850f49 0x762046c2cb05e1)) (q (w 0x7240e7410f8e12 0x1e84280402b8056 0xe2c1c482e70236 0x7961ff83aa839f) (w 0x1e8210dc1cb0f0d 0x14f215ac3670dfa 0x99428e42b784ca 0xeac0dc81e48757))))) (q (q (q (q (w 0xd1410d82b5056e 0xac1c5838905ce 0x6643d0421b84b6 0x10fe0fb836c856b) (w 0x1a7417a84b705a1 0x1b9c368867d0066 0xffc15e879f094a 0x7fc17387968067)) (q (w 0x1b2e3d085cf83f6 0xac37e813101de 0x7fc17484b881df 0x40c3d0875b85ca) (w 0x1c9c30786fa8f03 0x1bf409880ab022a 0x3bc3c08133018a 0xac0d181310dfa))) (q (q (w 0x171c10a801e81df 0x8ac11a82710942 0xaa43bf808b0f06 0xac437386c50f8e) (w 0x148c2b184a5010a 0x15fc1ff82c50b76 0x7e0e585b90b7a 0x85604282b10619)) (q (w 0x3be10d80ef003d 0x197210dc1990a01 0x10fc19442a98416 0x71c393800a861b) (w 0xedc07781cb0346 0x4cc06287028653 0x1d5406d8186887f 0x66c1ee843f0016)))) (q (q (q (w 0xac07781cb0652 0x52194c02b0c1e 0x4417781130dfa 0x10fe133801e85df) (w 0xbbc09885c50a46 0x72c0d1818502d2 0x183c19480ef0056 0xac0cd83c70b6e)) (q (w 0x22e158808a82d3 0x1f04177c2650a6d 0xcaa194c3ff058a 0x14ea110c2fb0442) (w 0x1f92195c62f06d6 0xac4297436b87fe 0xbbe13182ee8a5f 0x82c019475581de))) (q (q (w 0x2bc3d782b10c56 0x31432b86110b46 0x9ec31540338056 0x18e404287c30066) (w 0x4cc07785770a6e 0x1bc433f40338eaa 0x129433e86d10532 0x18d213dc3ff058a)) (q (w 0x82c32c87818116 0x1a7431e427b84f6 0x1b4413d865b0cda 0x31401982c5094a) (w 0x5a409980af0056 0xbd23c3c75507fe 0x196c105829909f6 0x21410a87c28533)))))) (q (q (q (q (q (w 0x166c29987830c6a 0xf4416f8305061e 0x141c0af818b0532 0x1b1436886e70f0e) (w 0x12a434184a50cfa 0xac0628033058a 0xffc0b48133015e 0x8bc339415f8eaa)) (q (w 0x10c26a82cb04aa 0x141c16e841d0c5a 0x62c0c9810d02f6 0x83c178837d06f2) (w 0xc1437884b30412 0x18bc296822d078a 0x17f4311854d0c4e 0x1084341815f0b1e))) (q (q (w 0x12ac25486e70cfa 0xffc02d82c5094a 0x4cc06280af02d2 0x16e01987550056) (w 0x106423d824100fd 0x1b04316802d074e 0x65c104820f05c6 0x10a4228845f0282)) (q (w 0x34c0b580a5083a 0xdf41bc83d1021a 0x1a0c37886770cf2 0x10d4373867d0842) (w 0x129425584a905c6 0xffc16284410962 0x30c05781c90396 0x189a069c3050056)))) (q (q (q (w 0x5060158133018a 0x5a40a080d30c5d 0x16c01987550266 0x19b4045863c81a7) (w 0x57e10586f08117 0xac06280af04f5 0x4cc0b480d30116 0x9a2045c0330eaa)) (q (w 0x190431a82b1042a 0x81c13540d38b36 0x14cc3c180d3061e 0x1b1433e815f0aa6) (w 0xffc16284a50dce 0x3140198755015e 0x19c2069c02b0266 0xcbc0098597100e))) (q (q (w 0xa6417a82d10302 0x1064368867d096a 0x6c3c2806b094a 0xb4105836b058a) (w 0x196c241855b0656 0x34c2d486190c9e 0x2dc057816907fe 0xac09980c50186)) (q (w 0x22c1c7805b0eaa 0x144197825481a7 0xb7425b807f05a2 0xdf4104810d083a) (w 0x108410786f105e2 0x64c21a86e70cfa 0x12c425284ab032a 0x14b4162856b0966))))) (q (q (q (q (w 0x163c2fe86230a9a 0x1d5405783ff005a 0x22c3178305071e 0x34c0a081690266) (w 0x16c06986c10066 0xb601581330186 0x19f4378820b0ad9 0x15ec2b982c5094a)) (q (w 0xffc3aa8033005a 0x4cc06280af02d2 0x154048402d8056 0x10fc2e2403380fa) (w 0xb40e5852301de 0xcf401a80fe805b 0x11c02c4035867e 0x7441fc4051804e))) (q (q (w 0x148c132801e80ab 0x30c04d401f8396 0x9241b7405b830e 0xc14336407f867e) (w 0x542c2408b8cb2 0x2b43a8801301a7 0x11d2077c143028e 0x50c3a88013002a)) (q (w 0xffc383410d828e 0x506131802d026e 0x120a086c6430219 0x193c0068013002a) (w 0x3740a1819b02bf 0x5ee3d9830082d3 0x7c01681690055 0x16c007848282d3)))) (q (q (q (w 0x16a007c64f002a 0x3c3808015015a 0x51c0a181690056 0x4a007c02d003e) (w 0x193c00941938e02 0x7c0a3800f0286 0x51c0078193005a 0x7c01681690286)) (q (w 0x189c3c08572801f 0x10841be83050116 0x4dc1ff848f0956 0x3c1e38263005a) (w 0xabc1fb86d68117 0x138c36182bd0556 0x190c182837d0c66 0xac0e583ff0b02))) (q (q (w 0xbac0078263026e 0x51c0a1801305d2 0xb40eb801f005a 0xbec17284d282d3) (w 0xc1408680c50312 0xac0c581410606 0x7c0a38143001e 0x141c045400f805a)) (q (w 0x2b4007858100b6 0x7c0a381430056 0x18c2007c169005a 0x1962015c62d074a) (w 0x1d4423f405b8416 0x4c00a814b0c96 0x52c0a181470c96 0x3e007801f005a))))))) (q (q (q (q (q (q (w 0x1a3200fc01508fd 0x1e82016c3ff04ca 0x1a74317408b837e 0xf4432d866d0c7a) (w 0x129425486d10d06 0x53c399414187fe 0x64e0ae83be82d3 0x6561b3823b0dc1)) (q (w 0x193c32683a50ca5 0x180c1d28442832f 0x3400980150906 0x5405041c9832e) (w 0x286172800d0026 0x1baa0e5c0150135 0x42434242098286 0x8560a381d88213))) (q (q (w 0xffc3a2422d833e 0x90605f82d6845f 0x612124c15d0309 0x2f605e826b89a6) (w 0x103a11dc23b07f1 0xffc160427b84fe 0x8ec3be83c084ff 0x9b4347429984a2)) (q (w 0xa441ef42d187fe 0x1b5426c432b877a 0xc3618687aa865f 0x6140c380bf09a5) (w 0xde614f86b286df 0x51c28b437d8646 0xf7412f83e0877b 0xef212fc19f063e)))) (q (q (q (w 0x55c0bc43bd81f2 0xf1621383928783 0x12321efc7fb0141 0x191c00a8013001a) (w 0x54006809c87ef 0x10a61c083dc884f 0x124119843b057d 0x10a621483f88877)) (q (w 0x10fe112800f0b65 0xf6a214c42903b1 0xc6401243db8306 0xe4c273812288a3) (w 0x11d416580b108bf 0xf6c0b6815708a2 0x2b404d80a1026e 0x3c0a6850101ce))) (q (q (w 0x1c741fb81af0b12 0x4c0068443013a 0x28426980ad002a 0x10a41d182eb076e) (w 0x7640a687990dba 0xe4c181860a87b7 0x2c434f84e905e2 0x11d423384650596)) (q (w 0x47c0738451034a 0x10a60ab816d001e 0x10a4118c2310a01 0x1d4c0db871d07ee) (w 0x1b8c221809d0382 0x3404d80a109a6 0xf1c2db80150026 0x10a61ed81c5015a))))) (q (q (q (q (w 0x26c214818302dd 0x4c2698015001a 0x71405683c70b6e 0xfc43b4442987b6) (w 0x10a41ed832307ba 0x10a61db83dc87b7 0x17ac29382b10875 0x173221dc5f30ace)) (q (w 0x5da23fc00f039a 0x120e05887fd0e5e 0x17443a981cf02ae 0x5bc1a2818b0382) (w 0xb2c1bf83810336 0x3423e831908ea 0x134c3718013002a 0xd9c1fb80a105d2))) (q (q (w 0x73e1ed819f06b2 0x39c3fe87250355 0x120404287a10a1a 0x17443a981570b2a) (w 0x11d416581cf035e 0x5bc1a283810632 0xfdc056809d0336 0x54006847d06b2)) (q (w 0xba426986e30026 0xf6c0cf83670142 0x27404d8230839f 0x540568013001a) (w 0xf6c0cf82e906ce 0x73416584828137 0x7040d7423182ae 0x11d4118875306ff)))) (q (q (q (w 0x73c04d811f004a 0xfdc371847d013a 0x4c2698015001a 0xd9c0b780a1015a) (w 0x62c174834506b2 0x26e1ed819f0336 0xc5c11f828508e1 0xe5c1c9821701aa)) (q (w 0x48c17882f5066e 0x112c16580e70462 0x1c4c22c84cd0d3e 0x2c40ab817708aa) (w 0x1c743ec41cf839a 0xdfc3a98231839e 0x76c23a86e30886 0xdc404f809d08e6))) (q (q (w 0x66c0b7818b078e 0xf6c0cf80ad0142 0x1b8c1188442813f 0xdc40d1816301fe) (w 0x66c0b7818b078e 0x47c1ed819f0142 0x68e0e083f881ff 0x181432180ff0bde)) (q (w 0x27c00682eb05b6 0x27e04d83db033e 0x73c3ec80550fa1 0x1d4c0b186e30886) (w 0xb9c30286430346 0x27c00982eb05b6 0x26c0c583c706e2 0x67c050819b02de)))))) (q (q (q (q (q (w 0x7c400a405587b6 0x11441ed819f00aa 0x67c050819b023e 0x52c365405587b6) (w 0xf6c0cf80550a02 0x1e2c36982be80ab 0xf54370409f80e2 0x7140a683db070e)) (q (w 0x4a202ac09b00aa 0x1b0c15f409b8092 0x5be205869a81ff 0x1a6a0d1c00f0cf5) (w 0x1f5c2ee41db801e 0x6600980188463 0x100216dc0150885 0x99421d43db8bb2))) (q (q (w 0x3cc3de443b8a4e 0x11c618f83828887 0x1952239c2790b69 0x95c12a820b0466) (w 0x6bc0c0812e88eb 0x101413384dc88fb 0x120e05c81328903 0x87617c821d0ecd)) (q (w 0x6dc2a182b90ad9 0x123e05d87fe891b 0x5160a481450b21 0xa0225ac4bd07d5) (w 0x302140c3a1051e 0x302147c2b904ca 0x18ba25bc26d0572 0x101425b44d582de)))) (q (q (q (w 0x1352273c56d096f 0x101c14744d584ca 0x3c147c52d0ada 0x135429644fb8bd2) (w 0x38c057812e89ab 0x143615882688a0f 0x1caa291c2850769 0xedc1fd4543801e)) (q (w 0x1536007875c87f7 0x13562f4800f09a9 0x3022b9c3450e79 0xac4060458184da) (w 0x9b40ed458f801e 0x154315840d0a5a 0x17a427d863109aa 0x10342c0852c83b7))) (q (q (w 0x13ee16487fc89ab 0x16922c0c2af07d9 0x148c1cb459b801e 0xb4c37445238726) (w 0x16a609e852c8b4b 0x58a1efc31f07bd 0xd641c445b380c2 0x44408c83408b6b)) (q (w 0xe2c1b480ca8b8b 0x202410940cb8712 0x10a411386f28427 0x1242964369887a) (w 0xd5e2c68356887b 0xe1a2c6c1130dc9 0x99434d45d98d4a 0x181607687aa8c07))))) (q (q (q (q (w 0x46c305c1150365 0xd8e1b183408c33 0x1fd2311c3230bb1 0x1dda320c11b022e) (w 0x188a329c20704c2 0x4443a64623829e 0xc7c17f46738dd6 0x2b400984268cef)) (q (w 0xb6e32682da884f 0xafa305c1c30c15 0x1c8c3ae4445888a 0x182c11d467b8d2e) (w 0x1b640d884d302ba 0x80415d86cc8c17 0x70c305420183fe 0x98c3c441c3814e))) (q (q (w 0x1a16373861a8cfb 0xf3205ac0b50fe9 0x61a1e6c2e305be 0xac422242418482) (w 0x1a360718128888b 0x6600680150031 0xbea34bc7190cc5 0x10aa352c0e101b2)) (q (w 0x10cc043442b8826 0x105602f8087882a 0xbca219c61b0cb5 0x3400f42f38162) (w 0xe8c3a1401f8026 0xe1c08d87aa8cb7 0xcfc08980348d67 0xe6c2d9839c8d83)))) (q (q (q (w 0x1b2e16984b88b67 0x13412e82610941 0x96412982a50096 0x13619282028097) (w 0x7e625d81f90ecd 0x232129c111084d 0x7140ca425d8162 0x6d40df8426832b)) (q (w 0x15433142618362 0xa02192c6650cbe 0x14ca140c4d3002a 0x186c29a46d78092) (w 0x186c29346e18caa 0x53405046eb8be2 0x1bce0e280a08de3 0xeaa383c1c502bd))) (q (q (w 0x1c6634d82b70672 0x1c8e20684070cd5 0x1c962fa80e70cbd 0x7fc173826f09e9) (w 0x28414044f583f6 0x1cae06b81868503 0x14b2231c0e708c5 0x12de2b68631096e)) (q (w 0x1652397c14d03b1 0x165600a8013001a 0x1dba399c0bf030d 0x192c00f475186b2) (w 0x16563198594803f 0x1f2c21d865b0fbd 0x182c00785eb0bf2 0x182e0e2818b0336)))))))) (q (q (q (q (q (q (q (w 0xaec21d824706c5 0x19cc1fe83f9052a 0x182c0ec81190222 0xdfa123c00f038a) (w 0x70436c84d3084e 0x3c123875306c7 0x66439581d8848f 0x99429783aa86ff)) (q (w 0xeae34c82c1058a 0x7bc10587330be1 0x70429385e90092 0x3c123819906fe) (w 0x14c400c42478756 0xb0415782b68033 0x1d641bc452f858a 0x188c19181eb03d2))) (q (q (w 0x7a60cc80a9014e 0x71c08b826f0711 0xf7411382a103fa 0xfbc1d183450776) (w 0x45e0db819b07da 0xf0a1bcc67306dd 0xde40c3818502ba 0x7a60cc80a903d2)) (q (w 0xdc2e280150b11 0x15c11480e30072 0x9940248255024a 0x149c37580af0192) (w 0x5609b81870876 0x17a40cd87010c1e 0xc9c17b8186806f 0xf742f982270d82)))) (q (q (q (w 0xe8c1a283470776 0x45c13b81e50bea 0x1b9c36a8037036e 0x1294253844f085a) (w 0x17ec2b382c10962 0x13240cd800f023e 0x2f406640378e32 0x1c041bc81870ce6)) (q (w 0xde08f80370336 0x17a42f7801503b1 0x1bac16986c0802b 0x13641a285f70876) (w 0x17a400a81b707de 0x1b9c258842d089e 0x9fc25386d5094a 0x47c2f585fb055e))) (q (q (w 0xdc38c800f0bf2 0x1db416985f2802b 0x149c375804903f2 0x3c2f585e90bce) (w 0xe8c1d283030bee 0x540c583cf07a2 0x129425486e70d06 0x17ac2fc82af04fe)) (q (w 0x1c6401b800f0bf6 0xba425c84f4802b 0x54426980a103fe 0xe60ec81850ce6) (w 0xabc3ef81930391 0x16542d7815f0142 0x1e5433640578316 0x8141e8863d0c5e))))) (q (q (q (q (w 0x1bec16c83010606 0x18240c0815d070e 0x62c0a681b10c32 0x56431d40bd8156) (w 0x15bc31f85930c72 0x18ba064c6010c7a 0x11d2066c53b0866 0x1f7c3ee802b0092)) (q (w 0x50416f80c9019a 0x6040ae82d90442 0x2f417781b10c12 0x12a437386d10d06) (w 0x15c26482c1094a 0x47c01b80390316 0xb6a01cc0150e32 0x9fc12484a7065e))) (q (q (w 0x16bc0af80570992 0x5401c81b7037e 0x71a00ac719006e 0xaa40254037814e) (w 0x16b4328863f0c62 0xd0c1a2822907de 0x1b5a01cc7ab070e 0x12e3708475095e)) (q (w 0x18c4315848d0c51 0x3341e680c90096 0xb5c01c82ef00fe 0x61406d81ad02ba) (w 0x29c0ea8379030e 0x1b1437381b70152 0x1a0c25386d5094a 0x7a426482c10952)))) (q (q (q (w 0x540cc837f006e 0xbba00ac2470e32 0x16dc2694037829a 0x12e26986e28073) (w 0x14e202bc3590069 0x39c33240bd84ca 0x6641be40c98bf6 0x129413287ce819b)) (q (w 0x45e0e2872e81cf 0x4c056800d0395 0x50634984e4824b 0x1d0a0acc38504a1) (w 0xedc3814193838a 0x7a63e585ea8397 0x53c0fcc31b0f55 0x37c17d4247814e))) (q (q (w 0x9fe34284a48493 0xe32193c2d5077d 0x12429d432f86da 0x69e00781a68687) (w 0x6aa0d4c00f0351 0x3c0d241ab801e 0xdb60078436834b 0x1bea0cac0550329)) (q (w 0x25408443798b9e 0xdf60ce87328213 0x1a3a170c2e106ad 0x2ac06543578816) (w 0xe1638083c28197 0x17621ddc0550c45 0x3c1e043c38b9e 0xf3620385808783)))))) (q (q (q (q (q (w 0x13721e8c40d0cf9 0x2a41dd43ed880a 0x10ce13282548777 0x17f2048c0650121) (w 0x10de0ee86150f2a 0xb3221dc115084d 0x44408042cd810a 0x17ac159856688eb)) (q (w 0x136608d807e8567 0x9da26ec0c50441 0x8942e58563074a 0xde213bc5c90b8e) (w 0x7942b3430d861a 0x139600a800a86f3 0xf161d282cb0789 0x142c15c826d0845))) (q (q (w 0x69c28182688847 0x15ea230c4610d8a 0x1b1c08544f58b1e 0x140e04282b10df2) (w 0x134c0c1812b035d 0xabc27c83cc8257 0x6c40ad809c8307 0x16c14e409d8366)) (q (w 0x2dc097405b8f16 0x15a27cc149079b 0x27202bc71d0226 0x43e9405380a6) (w 0x27627e85c68003 0x200227ec06500f1 0x15be03c807b00ca 0xc6417d80d70e69)))) (q (q (q (w 0x554388445188a2 0xb94174833c82ab 0x12407382c2867b 0x92c26b40e784ca) (w 0x11a411c850c8497 0x2a4173802489af 0xd642cc450d85ca 0x16260fb87608b03)) (q (w 0x5342c7c40b02bd 0x1a5a2cac14f0b27 0x102c31e45c58816 0x118604284608bb3) (w 0x134a2f4c3df05a9 0x29c0fc45fd81da 0xbc023841483f3 0x1b1412a82a50216))) (q (q (w 0x99416184a50dce 0x17f40d8402f8466 0x98c32f44158366 0x180605d86768bfb) (w 0x96412b82330bf9 0x9440ac873e84b3 0x70418845fd8382 0xda606e83688c13)) (q (w 0x19ba025c0a10095 0x1034203866700aa 0xe0e19183828c17 0x154191819f053e) (w 0x18560a680ca853f 0x1642311c19f0f41 0x18c43fb859d01da 0xc2c08c87728cb7))))) (q (q (q (q (w 0xc2e007849c8233 0x19b233bc26d06ad 0x61233ec40b0c16 0xffc3d84685833a) (w 0x1c3c243869c8d1f 0x5e0638016890f 0x34a063c3a5079d 0x117a006c013001a)) (q (w 0x4e1ff80b102ae 0xbea069c3590fdd 0x4ca1d2c221101a 0x16fc18e445f81de) (w 0x8560cc82148b7f 0x82410a812b03b1 0x25404c83368257 0xbdc2b085908d33))) (q (q (w 0x3e40a2812f0a2e 0xbde15782c0828b 0x117a18dc31b0715 0x18943df85910176) (w 0x1b1e0df85908d3b 0xc7c2ff86750d45 0x1a8e34e81da8ceb 0x19d42c8811b0b19)) (q (w 0x101425a458d85a6 0xf7431883a3068e 0xc7c0db819f0382 0x163431481bf0b22) (w 0x12d60ed86a30fc2 0x14b22c6c2d30ce9 0x4dc240c6290902 0x7643f0858d0c62)))) (q (q (q (w 0xc7c0cf869d0852 0xfb22c6c4b503b6 0x16e43f085a904c6 0xfec15584d487db) (w 0x12d431483ed0c62 0x12d40ed858b0fc2 0x76c34e858d0b22 0x12d6273852c87db)) (q (w 0x14b41aa80170e6d 0x18c41a384b50fc2 0x18a41f6862f03b6 0x14b41d18676896b) (w 0x76c2e984790bfa 0xdc425a83ed0c5e 0x12ec2708738896b 0xab41ab86310746))) (q (q (w 0xfb4317862104c6 0x1f840ed84b505a6 0xfb431785d30e62 0x46e08d8310855b) (w 0x92605d82490a2d 0x3e4372811b0b22 0x76c25a82d3055a 0x3e4304807e8237)) (q (w 0x1612156c37103b6 0x17fc0b086f70906 0xca20b0c14703b6 0x141428586930d86) (w 0x8b41d181b707d6 0x10140b083bf073a 0x18a41b88631068e 0x117a0b0c0a7055a))))))) (q (q (q (q (q (q (w 0x18940ed87f301b2 0x4be0e5812e855b 0x5860a382ad02c1 0x76c0b087bf0b21) (w 0x16443df81da82c3 0x1a7c28a42ad828e 0xab4098432985e2 0x76c0b082d501f2)) (q (w 0x10f42dc41618236 0x1134361846a86af 0x2c4296813d024e 0x16e43f085d306ae) (w 0x8ec1a2835486af 0x87c15043bf8c5e 0x11c41ee82ff0526 0x94c06b80df077e))) (q (q (w 0x70429681370366 0x189c08d86250fe6 0x1f8425b81db06ae 0x94e3e4852c843f) (w 0x15cc0ed81750a11 0x16a4296840d04da 0x5da0bac5b90fc2 0x16a41ed43578d5e)) (q (w 0x18c420285b90fc2 0x62c20143bf82ea 0x189c08d862d043e 0xf6e0ba86310fc2) (w 0x12021f5c5a90b71 0x18bc0cf842701e6 0x2c41f581b307b6 0x16e43f086250ba6)))) (q (q (q (w 0x76c0ba8631043e 0xd5a1dfc3bf07b7 0x1f842e981af02a6 0x18c4202821f0316) (w 0x38c1ed81db02ea 0x5d610f81d3077e 0x1ab4361846b0a59 0x87e3d48590835f)) (q (w 0x10243178357845a 0xae43a284a70daa 0xefe0ed8175081a 0x18bc2fe83a305a1) (w 0x62c1df86310cb6 0x15b4314837103b2 0x76c0ba82ad0a5a 0x18c4211848c85a3))) (q (q (w 0x14b416883bf8382 0x76c20681af0ada 0x8b420a41af8c52 0x7640c584b30c5e) (w 0x15b4296826d077e 0x18a431283ff055a 0x5d4316811b0c4e 0x11e412942ad83b6)) (q (w 0x189c2e983570c5e 0x76c0ba862d0236 0x12f4246411b835e 0x103408d81c10c62) (w 0x6bc156862903b6 0x5860b081748237 0x1b1c03f83bd05ad 0xc443df80f90382))))) (q (q (q (q (w 0xdc40ba811b02c2 0x8b4213411b83b6 0x1c720b0c0ed0532 0x1afc310417581f2) (w 0xccc396831d0ada 0x18a431686270596 0xc0c10e838a835f 0x7640c5852d005a)) (q (w 0x8762ff814b0382 0x87434d86a10281 0x7040a581d90316 0x38c11d8345035e) (w 0x18ac0ba81c10366 0x102c1e381db0236 0x5d605d81328283 0x18ac0a080550c5d))) (q (q (w 0x1b1c0d941418236 0x52c31541af83b6 0x145c0d7421d8236 0x76c07c81af843a) (w 0xe1c3a387aa84a7 0x8740fc8590855b 0x76c12981af01da 0x6be0a0811b0c56)) (q (w 0x3b4186880d0f55 0x7e60a583c701f2 0x7e410ec14b0261 0x50408d862b03b6) (w 0x1b1c0ec41af835e 0x3e407687350c46 0x18bc10e814b0c4a 0x46c31581db035e)))) (q (q (q (w 0x51416b41418282 0x50416c811b0c56 0x1f8434d414183b6 0x1c520a2c25b0282) (w 0x38431781d90056 0xe0431885910646 0x53c2c8402b868a 0x46c315814d035f)) (q (w 0xe2430c802a83f3 0x46c31581f90716 0x1f843498505028a 0x682015c1db0282) (w 0x1541c587f301c2 0x76c0158195035e 0xae0a2811b0c56 0x18c402a840b0c5d))) (q (q (w 0xac08d862b080e 0x53c3e281d88057 0x102c33d41418382 0x7640c581410fc2) (w 0x76c0e08591029e 0x46c31580550c5e 0x51638481168283 0x50408d862b00aa)) (q (w 0x50414786308283 0x18bc23c802c835f 0x6bc36383230a5a 0x46c31581db0ba6) (w 0x38420a421d8606 0x18ac31287e10dba 0x94e10e81db0236 0x15b4147c71b0e41)))))) (q (q (q (w 0x101c0ec818b0c5e 0x87418181410c62 0x32c127811c85a3 0x164410180f306ba) (w 0x32e31285ff0772 0x32c14582c90651 0x50431884070056 0x94c10e830303b6)) (q (w 0x2c431583210646 0x46c16886ed0ba6 0x5dc0c586908197 0x94c2e9839d02a6) (w 0xc8c01581db0b22 0x1a42015c11b0c56 0x164422e802b07aa 0x2c406582d50802))) (q (q (w 0x50431884070ba6 0xc64191825303b6 0x46c16886ed0c56 0xac10f82248057) (w 0x46c31582d10646 0xae129821d03b6 0x46c315814d0b21 0x6ba015c02b01be)) (q (w 0xab2065c5d3039a 0x3e4098411d8c0a 0x504015811d035f 0x16e40fc811b0c56) (w 0x15c1db0196 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,381132867843024945417094249919360106897415),(3,14794586003383372562438),(5,138554572652590),(6,1026927379413827752),(7,516155),(9,21436154476303134535663187721095340074),(10,12281970735),(11,1040434330005200959),(12,11544100880),(15,131952939434096),(17,127242025229758921382625287),(18,8560329705972183711912),(21,1491030),(22,544992733744791569),(23,2596413376244472341471426259419153),(25,47193273152852639137864074471179190289),(26,8707921672960638042284),(27,11879686225),(28,828760749270958200),(29,16616688715103144019930474951534026758),(30,85837127803408787347546131),(37,9335174031210213376168),(38,75264229480686291741327529),(40,10035389090458142646279),(41,7158183480145871233158),(42,16980582641),(43,76473450479738993235148974),(45,12618662943977101778966),(55,9187577559523492823249),(63,9298240006267967209642),(67,163425615864559321056148537350),(69,8412566580757278351528),(70,13208386729564038815782),(71,13651113095330943262770),(72,85837127663793350608363532),(77,11142112669538808283153),(78,9298248979925070422062),(79,34760011924705551545983001),(80,15235121320),(82,14905419600110310195234),(86,13087637672),(90,9187564043225173393584),(94,16241279057),(96,70374918848574),(99,13872528072909484089400),(100,9298212957725321977899),(102,9298280542513910964393),(103,1035927981128999046),(105,1139543212648177852),(115,576511334804742161),(117,163425616307353245215308726278),(119,15302271151),(122,576517382991233046),(123,129205167079599),(126,3357667750071486357530),(127,28790456400),(128,1053937981860438154),(129,1053944578930204810),(132,247606446115881703097323814922),(133,1558304301117038618),(134,126455716896870),(135,1116996073896149165),(139,139104395657389),(140,1121528813870252205),(146,125355869667495),(149,8412562077158187917487),(151,5132066197314535751308738464964778),(162,1139547061341307053),(170,156546505472354227302322950545310788698118),(172,9335151511563211866289),(175,136350985945208),(176,5132048865247070021340033988288683),(177,102266796662930),(178,133053390700723),(179,133053122240658),(180,132503769112745),(183,8120827966),(186,127005405601961),(189,127008760971398),(193,576529479565533244),(201,139104597401773),(202,139104463233197),(203,1135043461781430389),(209,11437499272096421175334),(210,1414163272303001642),(211,1414163272303001626),(212,1414163272302936090),(213,1414162721943142426),(215,129205167063215),(225,1139547057717436589),(228,9298276038909652959349),(229,76473745663680668939780263),(231,163354646046384696539016463816118745096239),(242,563009331277561885),(244,12483010618),(247,38487134969870),(248,2040037),(249,1139514067401556016),(256,2072805),(260,102816686661805),(263,1504258905759424519),(265,1058458076242641071),(266,103366375366825),(269,833266548055834670),(272,9150666051479267508390),(274,11677450286),(278,136901815558313),(279,1585329197415915537),(280,100953939833753197487767566),(284,3514715),(285,1139547061408858300),(288,1089995916742942889),(289,126034501605920164077453324),(291,1135039612953878697),(292,1040455770481967273),(293,132505983885488),(296,9335151511563211866284),(300,12323506033797517328398),(302,108203104088588605979025455),(303,1135044011537260713),(304,125356876382376),(308,12765561280206010277917),(309,1026921882392559784),(313,1504258906229702730),(315,9298276038909786292270),(317,963152110539021030930667094022),(319,1589827299149471761),(320,133605965004968),(324,15532680978203457241108),(325,9187577560622870315190),(327,4722929499350499786781),(332,76473708765688922161774764),(335,136905439977641),(340,1135033558256771143),(345,102262970753082),(346,8412548564159745613996),(347,16912449617),(355,4612194984015327363089),(358,576510785585897501),(359,127558852591715),(362,15705358563),(363,16242229475),(364,16242262243),(365,133052451061874),(366,29922832695026112912244742),(368,307042983687456028022492430370),(375,1966161),(377,13208337187767973240879),(379,193522637447259),(389,7584055355),(392,129205234262191),(394,13282196222757367775272),(395,13282196226605859799080),(397,1085494517749383337),(398,27918336062),(402,1053910490579599466),(403,9298276039463570030770),(405,1139547609755197624),(407,623994626214584615929455706284),(412,70377133293597),(413,132502896615594),(414,15772459210),(417,136347495292943),(426,544997684566949905),(431,16711606438),(433,139100771680424),(434,2974031),(436,76473745663680668939722921),(437,463918595744194582),(438,219906553856046),(439,1040456870597681324),(443,1630361895557619754),(444,6862751804751230763066),(446,136904701305001),(447,12617965737),(449,136905372663977),(450,76171514204273412018733223),(456,16617195862012035563948715911055269894),(466,9150666051479267565734),(469,1048638),(470,576511335945879626),(473,13724918087124272185396),(474,13724936103172250435636),(477,9187564022882530328745),(478,1058472918575866025),(480,11437499272096421175318),(481,623997044324478254521815269548),(482,2596457950851484440261049218203698),(486,824255500577489065),(488,62129387044912),(492,9187564045974489211056),(495,9187577554025263235241),(499,1693419988129865753),(507,128654404550762),(509,1139547611231649980),(519,14351864145614343323654),(520,2973999),(521,14499438098204019736582),(522,1026924081684275368),(523,14315123789751604543522),(524,14942159955973048975366),(525,15089733908562725388294),(526,15089887040847405711394),(527,3449143),(528,3481969),(530,3547451),(531,125355869692072),(532,1139547611231748280),(533,9998432544218889142278),(534,3547409),(535,3514649),(536,3547417),(537,183623408033806),(538,3547421),(539,188032729440323),(540,1058470169796796554),(541,130307430113448),(543,12483674158),(544,66528238960720),(545,1139539913509134509),(546,166582119170077),(549,3481903),(551,3547439),(552,623997044324487282064853745838),(553,1049465169229701254),(555,153521491862228812826698629134),(558,3547447),(559,15302254758),(560,1022612225890252600466699935773),(561,264937908971150434294726705166),(566,128452353245149422426865676),(567,15385107025613780828180),(569,111829918476942290041921591),(570,1053939631262097546),(571,2028448957264014187361744988487686),(573,15052993570294320398402),(574,56826413437437686773571754),(575,102266795712559),(578,62128581591054),(579,4243215057748434223118),(580,3481935),(581,3514703),(583,1121523315976298665),(584,18136064257745605194104854),(586,247615514018863101733507317766),(588,3514711),(590,7584055358),(591,2842967),(592,2028466291749516060052333485178886),(593,13577366650333239574576),(598,563012083009781852),(599,12322906983029065572432),(604,129758144512204),(605,134156727894228),(610,262474119589653374185372729350),(611,3383659),(612,2064477),(614,3481963),(615,68727261855773),(617,125356339462312),(619,1418683915904180253),(620,76171182140359338062487722),(621,62129655578716),(622,74962256293718160435437736),(623,129206173802669),(626,1135039059775045760),(628,3449203),(634,9150161587289046253627),(636,1085468127255675049),(637,13356465085861937504303),(638,10330428911995486150678),(640,95669055717422),(641,508965587872342045),(643,96768767647783),(644,139104060407995),(646,127008962429102),(647,13577871088677286715472),(648,188023401275474),(649,1540278906819895321),(650,28455206974),(652,2535581007851665260734022372622370),(656,1657393389933256808),(657,921139219441970303187357696050),(661,14027415752),(663,193530958970971),(673,11585073225236054728730),(677,381132867843024945416319464148066944294922),(678,8590688315),(688,1085496718383251629),(693,7584186472),(695,3122240454699491197496891871067355355661123601),(704,1139543212648112304),(708,1810633),(711,136350985945217),(713,1117025210618675329),(714,136355616530561),(715,563009332418404381),(716,132506990485680),(717,18136064262251954405949466),(718,16980074666),(720,1085497268139294920),(722,9335174031210683621558),(723,23623368817),(725,139104597213372),(727,138550009200764),(729,1099011914909302966),(730,1139543212648169648),(731,15369437304),(735,4722888963653842223154),(738,9150639005139001679915),(743,16175112368),(744,837769597793140799),(748,16644055130),(756,9187577555674530676905),(768,1121523314097250473),(769,8590442513),(771,414378999977336854),(773,136905439060082),(775,136901815623856),(778,9187564032779745771693),(779,13023977845517972111420),(781,1504258906229432337),(785,9187505471139035340972),(800,1121528813870096557),(809,70374583246870),(825,12550865069),(828,196819561537571),(830,16241401970),(831,1089997560506671187),(832,2941231),(833,3449209),(834,136901480038569),(835,1094503917638443206),(836,4722884447410435317782),(837,576527280542285880),(838,11142603570144864419854),(839,414371851876311054),(840,132503702012077),(842,819750795531894807),(843,9150639005139001606187),(844,199018785882147),(845,8590590014),(847,3481959),(850,127008761127081),(851,129205167055014),(852,91277699689437103546294314),(853,16107044957),(856,15839617219),(857,9298244509318241558704),(858,8965991420966902775942),(859,139104596893867),(860,1139543212648366288),(861,1044962122311065775),(862,1139547611231568050),(864,8707921672960839467182),(865,3514721),(866,3383643),(868,3416379),(869,1094504467595583692),(870,16980418780),(871,3449175),(872,3383639),(873,2892119),(874,3416445),(876,16980418748),(877,16980074674),(878,132503769120943),(879,2580791),(881,1139547611231699122),(882,1094504467595583658),(883,3383631),(884,9335174031210683580598),(887,136351656714294),(888,132506386309288),(889,139103456174248),(890,136354877939814),(891,102816149790859),(892,23623245916),(894,12282355881),(895,16644964481),(897,9187577558973266985127),(898,132505715417264),(899,1139547057851531384),(901,1418697662014439474),(902,3383667),(903,1504258906229702670),(904,2028404384168011861222355525255174),(905,3416435),(907,1135009373028221100),(908,16912482366),(911,139102985822269),(913,16913399937),(914,8855491099955487432747),(915,12685009069),(916,11745444009),(917,101167352127657),(918,3416427),(922,9298280541963685331113),(924,139104597278907),(925,1085496717980573866),(926,62129655119889),(928,3449191),(932,13577366650333306880080),(933,136905573728361),(934,12550774954),(935,183626025746446),(936,1139543212648358057),(937,102266125484090),(939,136905573990569),(941,1925349),(942,8590688318),(943,10330721639373927006225),(945,127007620407462),(946,1099011915513651410),(948,132506990739625),(949,184176788340816),(951,132506990731433),(952,13356005721448725102666),(954,14564352200),(955,576508586428514326),(956,10330289283364003389447),(957,8412589094357435801746),(959,576511335945879578),(961,1504250109666402311),(962,70374113493062),(965,1540294300586926102),(968,1745105),(969,1121523864792793272),(973,93694961032856553415557145),(974,102266795933759),(975,4722780861869488390166),(976,1026917483809177768),(977,1589834447854387250),(981,9298244509318241452204),(982,3948013093976497405969),(986,1094503917571063974),(987,1094503917638443174),(988,139100771688618),(989,3948013093976497332238),(991,12550791341),(993,409872650295549978),(996,544997684231471121),(1000,1139543212648366256),(1002,1504261105521393734),(1003,1504261105521393678),(1005,100067235807295),(1009,1139547611231781052),(1011,100067235586064),(1012,247615514129579596624601300998),(1013,1058470170803527855),(1016,12416573609),(1017,139100771778736),(1018,1121528814205984944),(1019,1139547607473193129),(1020,1139544862318485692),(1025,16913465473),(1026,1135035757280059467),(1027,139100570378413),(1029,128104917229737),(1030,15637799081),(1033,8634098640380251963559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1909078,get4 s1909078 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1909078 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e16286d30f15 0x33e09a8729019d 0x105a08dc76b095d 0x7a08ec1bb037a) (w 0x14a05bc1bf016e 0x14e05b86130186 0x1dec0c387bf0569 0x184c325805302b6)) (q (w 0x30e11f82e0816f 0x14e02980b70311 0x14ea05bc69f05e5 0x11f209ac51b0322) (w 0x8240a180ed037e 0x50437e80188283 0x17dc03880ca82b7 0x18320c4c5eb0a92))) (q (q (w 0x76e0ef81e30662 0x78e2da80df0d71 0x9e431d808f0c6d 0x103400a408f872a) (w 0x61c1b7838483f3 0x574269819d019a 0x6760cd8672819b 0x542e4809d0d15)) (q (w 0x62c0cd88030992 0x2760a0815d0ce6 0x27604e819d0385 0x70436c837f09a5) (w 0x200c00a4141813a 0x11020e1c141033b 0x13741368643060a 0xb9432781970032)))) (q (q (q (w 0x2c095814700a6 0x50404e815d0386 0x54280412b83b2 0x76409581690296) (w 0x4ae0a08803013a 0x5040ae81c304ed 0x173c0454169836e 0x6b40b4814b09f2)) (q (w 0xfdc1a383c482d3 0xe426e807f0c86 0x134c2d782db0142 0x51c1e6403982a6) (w 0x13940ae80530072 0x4ac0db81ad02d2 0xe60a08803013a 0x191c029c0f9067d))) (q (q (w 0x13dc38683930596 0x54321821b079e 0x72417382e905f6 0x134c16d80a102be) (w 0xe40c581810332 0x2740ae81531006 0x16dc06640398282 0x50401c83c70336)) (q (w 0x1fe0c28039813a 0x102c00a409d8336 0x4ae0a585ce819b 0x4ac32587c902b5) (w 0x5410d86bb0c86 0x2ac173864f0816 0x1fc0c5809d05ca 0x57c066821a813b))))) (q (q (q (q (w 0x27413041418332 0xe601c807f0332 0x1a2a03fc80704d5 0x1fc0c583a30816) (w 0x8541fc83fd0556 0x744135407f8db2 0xc2c3a9409d8f42 0x1b34155812b0c96)) (q (w 0x1fc37e81c5013a 0x1bf404e407f8072 0x6204ec2e9038a 0x4dc0a5801f06aa) (w 0x1a2431c40198f42 0xd1417480188257 0x6603f809d042a 0x2760a181150261))) (q (q (w 0x18f200cc07f0032 0x1bfc334826309ea 0x1fe00c80390bf2 0xa5403f824b0575) (w 0x71404e83f907fa 0x1bf4383407f8286 0x27410a815e813b 0x19b200cc01900fe)) (q (w 0x129413c83a308c2 0x18bc29782cd099e 0x6e4401863d055e 0x19c401c85f90af6) (w 0xabc2a6407f8032 0x200c37e87530b5e 0x27601c843f0032 0x56e0a1872703b1)))) (q (q (q (w 0x3140c080f1064d 0x50c055845f0262 0x56c0c580c70bee 0xabc16084a90d06) (w 0x6403f88030bf6 0x1fe01c843f013a 0x3c00c88030e31 0x1fe01c843f00fe)) (q (w 0x64401854d0bd5 0x66c0ad409d8072 0x64264809c818b 0x31400cc11f00fe) (w 0x66c0f8826a80ff 0x6600c86fd00fe 0x1fe0cd80390e2d 0x9ac03f81d506fd))) (q (q (w 0x1fe0cd83c70b6e 0x197c0d282cb0e15 0x182c2fa86570e4a 0x1a140a98015081a) (w 0xdf402a8019087e 0xe40cd81d9036e 0xe8c1f882410d82 0x7641af87030396)) (q (w 0x1fc02a837d0e56 0x16dc01c801904d6 0x49a03fc19b078e 0x4dc02480af088a) (w 0x15dc31c8037030e 0x1c8c0e2860f0a6e 0x10fc00a83ff03f2 0xde0cd80390032)))))) (q (q (q (q (q (w 0x14f432e827f057d 0x190431884c9056e 0xdc0a6811703b2 0x66c03f8015080e) (w 0xde00c8039087e 0xe400c819d087d 0xff4125826e80ff 0xd9c04ec5990712)) (q (w 0x1fa062c14d00fe 0x121a03fc0c5038a 0x19f4317863d0686 0x541ff86f502de) (w 0xfc412d87910976 0x1f443b4838b05aa 0x53c0c380db017e 0x10fc0e3820104d6))) (q (q (w 0x6403f81410072 0x3340af40bf806e 0x10fc03f80bf06fe 0x1fe01b80390032) (w 0x10fc03f86ff0029 0x5601b80390032 0xa7200cc0d9084d 0x188c0ec403780e2)) (q (w 0xe6098808b01da 0x56203fc0170d4d 0x102c29d40bf876e 0x31e0a48174818b) (w 0xe6a066c2e90875 0x3cc39d4127876e 0x5260e686a88283 0x118a0acc40705ed)))) (q (q (q (w 0x101c0c1415b801e 0x57e0cf83ba82bb 0xce2006c0ad0019 0x102c14740ad880e) (w 0x6001800082d3 0x57a001c0f902c1 0x14000415f814e 0x1605c812c8003)) (q (w 0x2e619a84110251 0x165a096c40d0aed 0x23c33f4161868e 0x18fa047c5bf0e26) (w 0x5d6203816f900a 0x5be335816f0e9d 0x7620c0c01d081d 0x9520c1c3fd0a1e))) (q (q (w 0x1c42a9418586ca 0x61e288829b0bb6 0x1d5a0cbc3470e91 0x53c18d4199876e) (w 0x150c38f84728337 0x12a0cec7130d92 0x2cc17a41998332 0x127c13440b38422)) (q (w 0x3aa0dcc2790f16 0x20c04081070242 0x42c19a84a3003a 0x1b1426384210faa) (w 0x1be425284ab0dce 0x14a429b82ef068e 0x1f5a075c2330572 0x140c25280eb0dce))))) (q (q (q (q (w 0xae429b82ef0df2 0x74215804e81d7 0x129437382550faa 0x3f416180830102) (w 0x38c098404f8466 0x12942638335020f 0xe241a2852f0466 0x1f9c0a5804f04b6)) (q (w 0x5429280ad039a 0x101c1f2851f0a52 0x1bc2027c0eb0572 0xda43fb40ad848e) (w 0xed2075c6db09a6 0x23c18e412189e6 0x102c2038324811f 0x2422981328387))) (q (q (w 0x4c408981030786 0xcfa081c6dd0296 0xec405241c989b2 0x296183830908f6) (w 0x10fa0e5c0f10ea5 0xb4c25d41d188fe 0x11bc1d183a90bc2 0x20424a828300ce)) (q (w 0x81c2ed84a10f86 0x175c253820b0f06 0x8ac2b285470b06 0x8c412b80e7046a) (w 0x129437381cd0092 0x9941ff84c90586 0xac00a83e50fce 0xd2c23640e7802a)))) (q (q (q (w 0xebc3af854b0076 0xee1ff8191079e 0x170a0fcc0150055 0x11b41a2834b0d96) (w 0x20c250823d007e 0x171c2e087e901fa 0x144c04f820b040e 0x158c0fc8783006e)) (q (w 0x16c42de857f0a8a 0x12ac37386d101ce 0x1f9c13282c3094a 0x541f283ff0992) (w 0x14c0e586e481cf 0xfa43da83450176 0x1d9401b83a3040a 0x129c13886d10daa))) (q (q (w 0x1c41608607094a 0x14e16983ff001e 0x1734029800f0a91 0x39c00a800f00fe) (w 0x1c43034053855e 0x17dc0e5c2790a92 0xabc00a800f0b9a 0x22e0ea808a83f3)) (q (w 0x3e41de875b0366 0x14e073805303f2 0x14c2f8810d035d 0x5401580e7001e) (w 0x1524038879e80a7 0x149c13283ff001e 0x82c00785cd055e 0x14e02980150056))))))) (q (q (q (q (q (q (w 0x14c3ad80ef035d 0x994027405381ce 0xc642f8811b0ace 0xffc18184ad0bea) (w 0x5401580530be6 0xcea086c00f055e 0x6be0a18387022a 0x17c426382cf0ee1)) (q (w 0xaf408d8205094a 0x6bc2fa82630f3e 0x174403882af021a 0xffc0cf802b0a92) (w 0x8cc00a85cd01ce 0x43600780530be6 0x13c0db8617045d 0x50c2b382b303b2))) (q (q (w 0xd1c08680e707fe 0x6be00780530be6 0x542e881c70459 0x6be1f280e7035e) (w 0x17d40a586b30db9 0x39c00783e5035e 0x40a0d7c10d00a6 0x136a081c0150632)) (q (w 0x40c2fa83470566 0xf9408681af0606 0x14c2f985e701ce 0x6dc1bc4103801e) (w 0xd1c086c00f03b2 0x6be00780530be6 0x138c36182b3045d 0x4dc29382670946)))) (q (q (q (w 0x3c02985f3035e 0x644181802c835f 0xd142a48387038f 0x17d40a5810d0a4e) (w 0x542e680e7035e 0x43600781030bf2 0x5407387f10341 0x11da081c10d0206)) (q (w 0x1f4021806900ce 0xa4189805900f6 0xfda021c2df0002 0x39c02981470286) (w 0xb0c25584210946 0xbbc09b83ff0992 0x42202cc3e506e2 0x17c04380d50376))) (q (q (w 0xdec1f7801d0062 0xa9434c81db066a 0x1b543ea87d70216 0x1b9c36284c70842) (w 0x3c25284ab094e 0x14c073811f07fe 0xf941b882ef0992 0xc61a3823305be)) (q (w 0x21e1f284c90df2 0x4261f284c90959 0xffc2aa82c30062 0xdc417784c900a6) (w 0x1b43bc403187ca 0x20c0c0406d881e 0x1e1424283ad00be 0x9ea02fc3ff01fa))))) (q (q (q (q (w 0xc3c12c83b3008e 0xdc4142847b042e 0x1b2086c4f305be 0x4343e180810112) (w 0x107402f822b046a 0x6f40dd80d5082e 0xffc0f2873d07d2 0xb7c018837105de)) (q (w 0x10c4306859f0bba 0x1b5425286e70962 0x14d42ba822f094e 0x542648053010e) (w 0x86418a405f87ca 0x57403e80a5075e 0x105c08e818d00ca 0x103c20c841b0986))) (q (q (w 0x1462036c2df0826 0x6ec03b82750432 0xf40318069054e 0x167c2ee80310102) (w 0x12c421a84310c1a 0x15d411784a50d8a 0x132402980870a6a 0x18e02f83e5002a)) (q (w 0x1de11a808301f9 0x167c2ee806300d9 0xd3c1a884310c1a 0x10b402f837500a2) (w 0x14d4264822f0962 0x21c2ba80770062 0xf941b882ef00a6 0x63c0214051802a)))) (q (q (q (w 0x17c1a7837500a2 0x8bc258842d0862 0x167c30685750a6a 0x132402980870bba) (w 0xf9400a837105de 0x19401940438062 0x1a42078417023a 0x1802000c0010a96)) (q (w 0x83c0118655040a 0xf42078027008e 0x76410481b707ee 0x6340c884170cc6) (w 0x40c5817102e6 0x4fc21884350dce 0x12942548351069e 0x15ac03b83d10962))) (q (q (w 0x19142ba8535045e 0x4242ee859f0c1a 0xbbc02c80310086 0x132402980e706e2) (w 0x61f280150206 0x1b7433187350115 0x52c323818b0322 0x9e038802a8047)) (q (w 0x14d432f80230a96 0x32018c0150c8a 0x4c407687ab101a 0x39c1f2814b0b9e) (w 0x13f2006c10300a6 0xd3420b8027031a 0x34324811d03ca 0x42c00e8081081e)))))) (q (q (q (q (q (w 0x1dc01887d50fae 0xf94264805301ce 0x1b9c25884310002 0x40c0ac84a50d8a) (w 0x13c29a4031802a 0x342ef403380a6 0xcc13280010062 0x474048400d802a)) (q (w 0x741a9840f082e 0x1e14347846d0102 0x7b4115803f01fa 0x10d42558077001a) (w 0x9941ff82c30962 0x361f284c90066 0x25404c83770b3d 0x7743ea860c8063))) (q (q (w 0x131c018800d007b 0x99416184a50dce 0x132402983ff0066 0xbc2ba400d87ca) (w 0xbe2af85690a3a 0xdb4013818f00f5 0x42c00e8081000e 0x1e05187d50fae)) (q (w 0x52c01680390cc5 0x1774323865f0046 0xa4068811f000e 0x10c4007802f00ee) (w 0x129436286e70962 0xffc26482650586 0x1294373803d002a 0xcc00682650586)))) (q (q (q (w 0x39c1ff800f005e 0xf9408184c900a6 0x62c0b4400d8002 0x22c01c86dd0ab6) (w 0x4c407687ab101a 0x15442ab853f0296 0x40c02980e7001a 0x1ba006c00107ca)) (q (w 0x9bc0d083a30446 0x934053820907d2 0xe1c1c587ab068a 0x1a00ec01507ca) (w 0x130c01d83170052 0x20410b8413004e 0x1eec3d687d5008e 0x197c2ef85570466))) (q (q (w 0x4073811f0c22 0x12ac03b800d05be 0x1b1437384b10862 0x131c01884a90d06) (w 0xcc13282c3094a 0xf94264800f005e 0x1e029801507fe 0x1b54003814b0039)) (q (w 0xcc13282c3094e 0x39c1ff800f005e 0xf9408184c900a6 0x1a6a003c00d0606) (w 0x1a5a006c007080e 0xaac0c1401d820e 0x145406086710842 0x19a437f826d02c2))))) (q (q (q (q (w 0x740a581d703aa 0x198c2fc800f0af6 0xcca00ec53b0d2e 0x1e2011c0950132) (w 0xc42014c56f050e 0x1982016c0f90392 0x14e407b82b9058e 0x17842bc81cd0016)) (q (w 0x6dc1b8866f002a 0x70400785f70362 0x2e00785f70362 0x178400181cd0b8d) (w 0xdc432681ad002a 0x1674005800f0bee 0x18ea001c00f0bee 0x6001866f0002))) (q (q (w 0x18b432c807106d5 0x156407682db018e 0x178400785f7017a 0x4c40008667002a) (w 0x600086670296 0x171c0e680150bc1 0x180c29c40018002 0x4ca000c67d0002)) (q (w 0x34c2da40038296 0xbe3b180b48017 0xc62ae80070a9d 0x52c359810f0f55) (w 0x141c0d24033802a 0x55c22e84250346 0x156c02a85568077 0x157401ec40b081a)))) (q (q (q (w 0x1b6400c4043880e 0x1efc0d981330382 0xd8a00cc1c103b2 0x6600c81470286) (w 0x11e0f581e70fd5 0x116a027c40d0bbd 0x54027817901fe 0x144038804280a3)) (q (w 0x14600a83ff009e 0x1f6c16182790f45 0xbbc0128051011e 0x405386db02a6) (w 0xe8c16c81950056 0x62c11d83d50556 0x14240e0811103b2 0x1ee407986b7022a))) (q (q (w 0x43a012c019002a 0x5435b8111076e 0x96012874d0382 0xedc12885a501d5) (w 0x940e086d9002a 0xa441f1405180aa 0x16ac3fb80dd01be 0x1e4a029c1c106c6)) (q (w 0x37406f82950b12 0x9402983630fee 0x166206863880a7 0x17e28d873d0aad) (w 0x177c31c86ab013d 0x1cf43f381f280c7 0x4177805f00c6 0xd8c3fb81370056)))))))) (q (q (q (q (q (q (q (w 0x1440298509068a 0x640e0801500aa 0x1c42ef4051804a 0x7342ed40538aae) (w 0x1a541b5405f8b82 0x1f9c0f782650092 0x17e00a805f0416 0x146c032c27f0589)) (q (w 0x17c1128553007a 0x99400c80150056 0x994032403d8a36 0x1c437785db0a4a) (w 0x14402f8225007a 0xf600a80190056 0x12240be861b0269 0xa7424d849708ba))) (q (q (w 0x17c11280b10416 0x6400a802b00a2 0x180c2994065807a 0x14402f80650dea) (w 0x19600c80150056 0x64015805f01e9 0x176c02886ef007a 0x1dda01ec01500ca)) (q (w 0xa2202fc20b04ca 0xa5c24a8067074e 0x196106820700d6 0x1a1c3da80db0501) (w 0x8c414d80650002 0x8342ea87e90562 0x10cc12b8205040e 0x129425486e70da2)))) (q (q (q (w 0x15943778265058a 0xf401281c10db2 0x178c01585d70b06 0x16c4024854700a2) (w 0x542928019002a 0x3643b1826e80cb 0x66c3b781d9049a 0x940e08363029e)) (q (w 0x169c3554067807a 0x4aa035c6c30582 0x1d72029c0530d56 0x20c262406d8fb6) (w 0x1d403985410a7e 0x10dc289877f072e 0xac03682790f16 0xf9c31e406d8002))) (q (q (w 0xe8c1ca82790a9e 0x1b4403682ab0e72 0xf417685a7094a 0x640128299065a) (w 0x1ac27684ff0382 0x1bfc000805300ca 0x54015806700a2 0x1eda028c6db02a6)) (q (w 0x1a943f980d701be 0x240bd405385a6 0x16743f9810101ae 0xe6401280190d4a) (w 0xd8c02981b104a2 0xf401281c100a2 0x1034392401980ce 0x9621f85c500aa))))) (q (q (q (q (w 0x32201ec40d0385 0x9608f8025080e 0x1c8a028c4070b5d 0x19601280538032) (w 0x1872035c4070cb9 0x1942036c055080e 0x101c29e406f880e 0x9400c880280e7)) (q (w 0x1e63a6805080eb 0xa840fb8223065d 0xc8c1c183dd0526 0x6cc3a6807903a6) (w 0x94071807980aa 0x142012c06500ea 0x534028407b837e 0x1d402a807d829e))) (q (q (w 0x5fa012c02500ca 0x1a0412e4065804e 0x101c2f240758292 0x1d2c03a4081802a) (w 0x21e0a780508107 0x53403e80550b1d 0xbac269407d829e 0x23e03e87228113)) (q (w 0x6cc0b3801108e9 0x2fc0b280bf002a 0x1f408f80150dfe 0x102c1a14011811e) (w 0x1bd2048c12900fb 0xb2410282fd0416 0x133424c8333053a 0xe1c22c845b068a)))) (q (q (q (w 0x1c407080d902f2 0x1bbc1ff80430342 0x15400a802b0316 0x440ec8153004a) (w 0x9c0bc4099807a 0xb2419984d108ba 0x14c0b18061024e 0x54c1ff87e3068a)) (q (w 0x54027803d0316 0x592051c6ff0086 0x5404c80a30032 0x26600881d9004a) (w 0x28e04c804900e5 0x462052c3ff08ad 0x2bc058806b005e 0x67c02880a3014a))) (q (q (w 0x62c39188030102 0x440a9802503b2 0x102c2fc40118132 0x26620385fa805f) (w 0x49c16a83df0141 0x58c0b28061076e 0x1bfc39181c1038a 0x13ec2d94061802a)) (q (w 0x543b7834507e2 0x2c403240a18382 0x133420f80a10dea 0x694021846708ca) (w 0x5942c786ef005e 0xffc0e081c500aa 0x1960db8153002a 0xffc0bf80270085)))))) (q (q (q (q (q (w 0x190402840a1802a 0x282051c803048e 0x54c04c81a50dbe 0x1e2050c081036e) (w 0x2840d6807b029e 0x204051806b0162 0xf403080651006 0xaa008c0250022)) (q (w 0x4a422486cf030e 0x1cc1d0804904e2 0x9400a83ff053e 0x20405888030022) (w 0x144a032c2ed05aa 0xffc09484490d9e 0x9c401580490162 0x4401280150742))) (q (q (w 0x1cc17682d50102 0x1240ad40798086 0x1cc03c800102ae 0x20405881b7007a) (w 0x1e6032807b0132 0x1e603c80a300d5 0x55203dc0110739 0x1140208069012e)) (q (w 0x1174094817d02ee 0x97409d84c1089e 0x10c03d800100ea 0x1cc036818b07aa) (w 0x2c4082814d03b2 0xc8c16a806b00a2 0x941ff83030632 0x2040378803007a)))) (q (q (q (w 0x5d419b404580f2 0x54013407b807a 0x112c04d40978102 0x10c04b817d08b2) (w 0x5340ec80730316 0xffc058806500a2 0x19603c8081004a 0x2bc17f82050539)) (q (w 0x1c422e86cf02fa 0x62c02184d10996 0xb240ec802b00f6 0x1940358451015a) (w 0x9408f801507fe 0x11403c80811006 0x196203857c808b 0x163a03cc3670b1d))) (q (q (w 0x1c3c015407b838a 0x124094844d0916 0x2c41ff825b018a 0xaa04bc0150dde) (w 0x1bbc224874105e6 0xe340488303002a 0x2c40a783ff012e 0x54377876f0dea)) (q (w 0x2460228055004a 0x2e404bc2330bb1 0xf401283ff00fa 0x1bbc0588091068a) (w 0x26e00a804500aa 0x1f404b81850669 0x2441a2803d004a 0x26c37a831b04b6))))) (q (q (q (q (w 0x1f60a7804500aa 0x5403e81450b1d 0x17d2022c04500aa 0x103400f407d881a) (w 0x24602286fe803f 0x4c0c583a30105 0xccc0ef8373039e 0x111c16f872d066e)) (q (w 0xf1c0a482cb00ea 0x1d620686568027 0x4b4041c08500b1 0x11400881b100fa) (w 0x10c01b802a812f 0x48c0578301040a 0x119c234844b0932 0x4c03a80970356))) (q (q (w 0x541ff807d02ae 0xb640008137004a 0x440d88045017e 0x1b2404181aa806f) (w 0x1c40ab83c108aa 0xfec14685aa812f 0x25c00083b70d7a 0x1f404bc02b025a)) (q (w 0x7640c580430032 0x440128015006e 0x54027803d008a 0x540274037808a) (w 0x1434321409b808a 0x1b8c09e80010026 0x191c32585ef0a62 0x9408f801505ca)))) (q (q (q (w 0xdc0e080450022 0x17a402540a18136 0xb72025c6e3076e 0x63400d80690082) (w 0x5fc09483930272 0x2bc1d181230346 0xffc18f82fb07ba 0x67c0688157004a)) (q (w 0x4e40c680c28037 0x4c0e783370666 0x14dc00d80750596 0x942d186490c22) (w 0x34401e83c7008a 0x107c2748043081a 0x119c232844b099a 0x1f400f8157034a))) (q (q (w 0x284025800105b2 0xf940228011004a 0xdc0e081c5036e 0x11439180910136) (w 0x4e05b84588023 0x76200dc4070c3d 0xd7434882d70d82 0x80c02883b9029a)) (q (w 0xc8418c83d50646 0x15400d8011023e 0x5342b0402585d6 0x10604f863e806f) (w 0xf84022c19f00a1 0x1540088025006e 0xdc04383c2804b 0x4401283d707a6))))))) (q (q (q (q (q (q (w 0x142012c0550036 0x137c0ec406980aa 0xdc30a83d5048a 0x1da2043c1fd029a) (w 0xd6c04380690646 0x15400d8011004a 0x9402283dc804b 0xc8c028406980aa)) (q (w 0x1a60348055010f 0x440ec81130e75 0x9ca048c069029a 0xbc425f802b0916) (w 0xd0411480910592 0xc0c00a81d90226 0x2c41c4825b006e 0xd740a687f500d6))) (q (q (w 0x154040801100d2 0x11743cd802a8123 0xffc16482f10982 0x4c0d1409b802a) (w 0x9400a828b0002 0x10c04d81410132 0xdc181806b0162 0x2041ae814d0fea)) (q (w 0x62c02a80690022 0x4e00a802b0122 0x4b2012c19f003d 0x11cc276823904d2) (w 0x4155805904f2 0xd841d183b707fa 0x4402781c50326 0x6403e80150056)))) (q (q (q (w 0x6e201bc0130e46 0x1a621480010556 0x1a40ce84930f15 0x37c03884290002) (w 0x4b40a88043010a 0x54015804f023e 0x94391801900fa 0x150a034c013006e)) (q (w 0xac027827909ae 0x4b404281b7002a 0xdc012806903b2 0x164391801900fa) (w 0x1dd41cf40918026 0x130421281a702a6 0xc0c11380b105e2 0x66421480750592))) (q (q (w 0x42d286e9076e 0x7c04280a90122 0x1a40ec81b7025a 0x54008804f00b2) (w 0x94391801900fa 0x2a009c013006e 0x1bfc3a8807b0b26 0x9600988030022)) (q (w 0x53c04486db0069 0x47c00587f9029a 0x4c40186ff06b2 0x70402b40358022) (w 0x1bfc008811f006a 0xd0201ac0131006 0x31429580490d1a 0xc0c17884c1089e))))) (q (q (q (q (w 0x53c0f187690b02 0x200c1ac83ff0de6 0x1bd405886ff0022 0xb2400a80130dde) (w 0x2a012c025006a 0x1bfc40180250b2a 0x272005c0110026 0x2c11286ff0296)) (q (w 0x1fc437f807907fe 0x2c11286ff0dba 0x50c098401187fe 0x4e1ff800b044a) (w 0x10c403818b012d 0x13c1ff800b044a 0x59400a801100aa 0x4c07180cd0fc6))) (q (q (w 0xffc0058225045a 0x4402a807d002a 0x2c112822d003e 0x14c008805507fe) (w 0xf72008c01100aa 0x92c3d086ff101a 0x2c11281c503fe 0x440e983f307fe)) (q (w 0xf74195804c8027 0x2c1098224804b 0x1e8201ac01307fe 0xfcc0e2833d004a) (w 0x2c11283f50d62 0x4c00881d307fe 0x20343e84013806a 0x440e2858f0dfe)))) (q (q (q (w 0x961ff800b044a 0x10a402d40138026 0x4cc40680270176 0x1264021802b00b2) (w 0x2c1128015009e 0x4ba01ac05507fe 0x6a400080e30b4a 0x20c01a84690a86)) (q (w 0x188c027807d025a 0x1b343d0802500aa 0x7140db80150026 0x2c11280110382) (w 0x4e00881d507fe 0x1c42012c1d50021 0x3a4072805d02d6 0xe5c1c982df0042))) (q (q (w 0xbd4199802303b6 0x1a7c26684e9011a 0x166c248846708ca 0xd1406881b70a86) (w 0xf41658157015e 0xe1c09980bb0dea 0x9400986ff1016 0x1ec1ff800b044a)) (q (w 0xf2c00e40218022 0x1a7c266808d0666 0xb2c00980110382 0x5ac20e8120803b) (w 0x39414282e30792 0x6941cb8393012a 0xf9400e846709d6 0x761658011036e)))))) (q (q (q (q (q (w 0xcc41cb82a30bb1 0x7401d84d109de 0x6dc0ab82cb0042 0x2bc1a280d1007a) (w 0xe1c09980bb0dea 0x9400986ff1016 0x1ec1ff800b044a 0x16cc000401d8022)) (q (w 0x204c1f8801d0043 0x1ec40583870266 0x8940e280250dfe 0x70400983ff0016) (w 0xcda00ec011002a 0x13c420780e9046e 0xf04049818d0a46 0x2cc13e80710922))) (q (q (w 0xe5c0f080430056 0x1a7c266841f09d2 0x542a1846708ca 0x55c1e381b707ca) (w 0xb6424780750596 0xf41ff800b044a 0x7c054804b0002 0x7402a8061038a)) (q (w 0x4b404180130022 0x13a009c01d00aa 0x4c00a86ef00aa 0x4c02a807c8027) (w 0x4c01780110382 0x200c008c0110382 0x76008808e8027 0x4c200fc0110e45)))) (q (q (q (w 0xffc0058225003a 0x441c180508047 0x8c089801f0026 0xe5c11f8028804b) (w 0x1c4c33c83370666 0x115434f84cd085e 0x1c40bc845908b6 0x10c037806d01c6)) (q (w 0x4140c5807300ca 0x2640ab83870606 0x1ac165808101da 0x52c11680cd0fea) (w 0x1b7402280f1007a 0x2c1128011004a 0x4c00f802307fe 0xf5401080150056))) (q (q (w 0xb5400a80ed070e 0x1fd4008804501e2 0x9411686dd019a 0x2c112814b0046) (w 0x7e009801f07fe 0x44c08a83d90db9 0x4c1ff800b044a 0xf0a005c01f0046)) (q (w 0x6c0058045010e 0x4439180130022 0x40c2fd400b803a 0x2008c00f0f3a) (w 0x1ad4000401385a6 0x761c782d88037 0xb0200fc00b0589 0xe3c16b40218016))))) (q (q (q (q (w 0x9600587768047 0x97a014c00b0f3d 0x1694000402f871e 0xd600586528003) (w 0xde005838f0311 0x46a01dc00b0195 0x2c1d5403d8016 0x2e005805e8087)) (q (w 0x1162ea80070bc9 0x12631b80070cc9 0x2600480fb019d 0x172c11280070b75) (w 0xb6009802c8097 0x5b402a81a1022d 0x642f8404d814e 0xc0c0cb404f801e))) (q (q (w 0x7a40e585cc80a3 0x64021800f0f3a 0x10a029c0150056 0x16600a80578022) (w 0x5c00e80030749 0x14c02c804300fe 0x3bc01c80568007 0x5400181f1005e)) (q (w 0x734022400380a6 0xc0258043002f 0x82001c01500a6 0x99400f40218d86) (w 0x1682017c00f0a4e 0xba417381ff03f6 0x127415c85708073 0x2ac05482010b5e)))) (q (q (q (w 0x1c31940538c96 0x2ac05482010b5e 0x105401cc03900a6 0x15e01c812480a7) (w 0x10e201cc0390115 0x15c11040098012 0x3e400084430492 0xa82000c013005a)) (q (w 0xe0c382815f03ea 0x3431c402d829e 0x17d400c866b05de 0x6c0da400d801e) (w 0x11c07c8039000a 0x17e2002c6f70622 0x3c02a87d1038e 0xf405d804e8037))) (q (q (w 0xac2e885f30266 0x1e740f4804d0036 0x9942a485cd0022 0x54007814b0a4e) (w 0xce40680328037 0x5400180230012 0x1401940038032 0x640a5802d0006)) (q (w 0xe402940038036 0xe00d8003000b 0x19c004c0170095 0xe00a800303a2) (w 0xac2938267006d 0x3c2e680030bea 0x6e00c8017802a 0x74024805105f1))))))))) (q (q (q (q (w 0x18d4271820500fe 0x84020836b0052 0x1324038803b00c6 0xbbc00480450062) (w 0x54015801b002e 0xd241c840178006 0x19440b7863f0a7a 0x6e290856b0b5a)) (q (w 0xa2002c0bb0009 0x11401884c900e2 0x6417f8205003b 0x54001802b05de) (w 0x6c0064005800a 0x83430386e70842 0x1c425284ab040e 0x1324024801f003a))) (q (q (w 0x1418180450062 0xbbc00c80170002 0x600a802b0006 0x82c15480070c69) (w 0x400a802b0032 0xc1778019003a 0x22000c0150056 0x600080150032)) (q (w 0x540084005805e 0x4c25c40078002 0x90c1a283490be6 0x1fa4250823d007e) (w 0x1dc01a804f041a 0x129c00580250c0e 0x143ce81e9004e 0x149c17785670056)))) (w 0x161c2e680030bea 0x1c2a480170bda 0x10c0078001002a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h44 h48 h55 h59 h61 h79 h80 h90 h95 h96 h112 h119 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R u111 (R u80 (R u79 Z754 79) 80) 111)
  have u75 := (R u111 (R u80 (R u79 Z757 79) 80) 111)
  have u71 := (R u111 (R u80 (R u79 Z759 79) 80) 111)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have good : Claims4 f s1909078 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u98 Z1742 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4083 u109 109)⟩,⟨Z625,(R (R Z2112 u107 107) u109 109),Z3672,Z625⟩,⟨Z1072,(R (R Z2646 u119 119) u123 123),Z3866,Z1072⟩,⟨Z1369,Z2898,Z3982,Z1369⟩⟩,⟨⟨(R u1 Z103 1),(R u98 Z1828 98),Z3335,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2271 u76 76) u107 107) u112 112),Z3739,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1132,Z2690,(R Z3899 u72 72),Z1132⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z2964 u123 123) u125 125),Z4008,(R (R Z1444 u76 76) u90 90)⟩⟩,⟨⟨Z303,(R u34 Z1924 34),Z3517,Z4141⟩,⟨Z953,(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3792,Z953⟩,⟨(R Z1203 u32 32),(R (R Z2750 u119 119) u125 125),(R Z3920 u76 76),(R Z1203 u32 32)⟩,⟨(R u96 Z1530 96),(R Z3015 u90 90),Z4028,(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z452 65),(R u48 (R u39 Z2016 39) 48),Z3589,Z4159⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2560 18) 34),Z3830,(R u82 Z1011 82)⟩,⟨Z1280,Z2788,(R Z3942 u78 78),Z1280⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z4047,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u39 Z1752 39),(R u63 Z3269 63),Z4090⟩,⟨Z677,(R Z2140 u44 44),Z3684,Z677⟩,⟨(R u18 Z1081 18),Z2654,Z3875,(R u18 Z1081 18)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2909 u119 119) u128 128),Z3986,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z158,Z1852,Z3343,(R Z4119 u107 107)⟩,⟨(R u82 Z909 82),(R (R Z2300 u47 47) u61 61),Z3760,(R u82 Z909 82)⟩,⟨(R Z1155 u55 55),Z2697,(R Z3904 u72 72),(R Z1155 u55 55)⟩,⟨(R Z1471 u61 61),Z2971,Z4013,(R Z1471 u61 61)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1937 98),Z3539,Z4145⟩,⟨Z963,Z2488,Z3803,Z963⟩,⟨Z1215,Z2756,(R Z3924 u76 76),Z1215⟩,⟨(R u63 Z1566 63),Z3084,Z4032,(R u63 Z1566 63)⟩⟩,⟨⟨Z515,(R u48 Z2028 48),Z3595,Z4163⟩,⟨Z1043,(R u98 (R u82 Z2586 82) 98),Z3837,Z1043⟩,⟨(R Z1286 u90 90),Z2795,(R Z3947 u78 78),(R Z1286 u90 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3198 u61 61),(R Z4054 u107 107),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1766,Z3318,Z4095⟩,⟨(R Z697 u16 16),(R u98 Z2154 98),Z3716,(R Z697 u16 16)⟩,⟨(R u82 Z1103 82),Z2665,Z3882,(R u82 Z1103 82)⟩,⟨Z1404,(R (R Z2933 u59 59) u61 61),(R Z3996 u107 107),Z1404⟩⟩,⟨⟨(R u1 Z206 1),Z1862,Z3439,(R Z4123 u107 107)⟩,⟨Z935,(R u48 Z2333 48),Z3764,Z935⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R Z3911 u72 72),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),Z2984,Z4017,(R (R (R Z1496 u77 77) u95 95) u125 125)⟩⟩,⟨⟨Z356,(R u98 Z1948 98),Z3546,Z4151⟩,⟨Z970,Z2513,Z3809,Z970⟩,⟨(R Z1231 u72 72),Z2768,(R Z3933 u76 76),(R Z1231 u72 72)⟩,⟨(R u96 Z1643 96),(R (R Z3096 u44 44) u59 59),Z4037,(R u96 Z1643 96)⟩⟩,⟨⟨Z522,Z2064,Z3610,Z4167⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),Z3842,Z1053⟩,⟨Z1346,Z2859,(R Z3954 u78 78),Z1346⟩,⟨(R u98 Z1730 98),Z3221,Z4059,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 Z1815 34),Z3325,Z4099⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3722,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),Z2678,Z3886,(R u82 Z1115 82)⟩,⟨(R u96 Z1425 96),Z2947,Z4004,(R u96 Z1425 96)⟩⟩,⟨⟨Z247,Z1888,Z3489,(R Z4129 u109 109)⟩,⟨Z949,(R u48 Z2345 48),Z3784,Z949⟩,⟨Z1185,Z2732,(R Z3915 u72 72),Z1185⟩,⟨Z1510,Z2994,(R Z4023 u107 107),Z1510⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3577,Z4155⟩,⟨(R u82 Z998 82),Z2539,Z3826,(R u82 Z998 82)⟩,⟨Z1256,Z2781,(R Z3937 u76 76),Z1256⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3117,Z4043,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z2076,Z3639,(R (R Z588 u16 16) u44 44)⟩,⟨Z1064,(R (R Z2641 u119 119) u123 123),Z3859,Z1064⟩,⟨(R Z1364 u59 59),(R Z2880 u55 55),(R Z3958 u78 78),(R Z1364 u59 59)⟩,⟨(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),Z4063,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u98 (R Z1745 u66 66) 98),(R u63 Z3265 63),(R Z4084 u109 109)⟩,⟨Z627,Z2117,Z3675,Z627⟩,⟨Z1074,Z2647,Z3868,Z1074⟩,⟨(R (R Z1389 u95 95) u123 123),Z2901,Z3983,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z113,(R u98 Z1836 98),Z3337,(R Z4116 u107 107)⟩,⟨(R u18 Z885 18),Z2294,Z3756,(R u18 Z885 18)⟩,⟨(R Z1151 u55 55),Z2691,(R Z3900 u72 72),(R Z1151 u55 55)⟩,⟨Z1447,Z2965,Z4009,Z1447⟩⟩,⟨⟨(R u39 Z304 39),Z1929,Z3524,Z4142⟩,⟨Z960,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3794,Z960⟩,⟨(R u96 Z1210 96),(R (R Z2752 u119 119) u125 125),(R Z3921 u76 76),(R u96 Z1210 96)⟩,⟨Z1535,(R Z3016 u90 90),Z4029,Z1535⟩⟩,⟨⟨Z460,(R u48 (R u39 Z2019 39) 48),Z3591,Z4160⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),Z3831,Z1023⟩,⟨(R Z1282 u90 90),Z2789,(R Z3943 u78 78),(R Z1282 u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3123 u128 128),Z4048,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u39 Z1763 39),(R u63 (R u48 Z3270 48) 63),Z4092⟩,⟨(R Z692 u16 16),(R u98 Z2145 98),Z3686,(R Z692 u16 16)⟩,⟨(R u18 Z1087 18),Z2655,Z3878,(R u18 Z1087 18)⟩,⟨Z1394,(R (R Z2910 u119 119) u128 128),Z3991,Z1394⟩⟩,⟨⟨Z159,(R u39 Z1854 39),Z3384,(R Z4120 u107 107)⟩,⟨(R u82 Z912 82),Z2329,Z3761,(R u82 Z912 82)⟩,⟨Z1156,Z2699,(R Z3905 u72 72),Z1156⟩,⟨(R Z1473 u61 61),Z2972,Z4014,(R Z1473 u61 61)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1942 98),Z3540,Z4146⟩,⟨Z964,Z2499,Z3805,Z964⟩,⟨(R u96 Z1217 96),Z2761,(R Z3927 u76 76),(R u96 Z1217 96)⟩,⟨(R u63 Z1568 63),Z3089,Z4033,(R u63 Z1568 63)⟩⟩,⟨⟨Z516,(R u48 Z2029 48),Z3596,Z4164⟩,⟨Z1044,(R u98 (R u82 Z2587 82) 98),Z3839,Z1044⟩,⟨(R u18 Z1303 18),Z2802,(R Z3948 u78 78),(R u18 Z1303 18)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3199 u61 61),(R Z4055 u109 109),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1794 u103 103) u107 107),Z3319,Z4096⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3718,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1107 82),Z2666,Z3883,(R u82 Z1107 82)⟩,⟨Z1410,(R (R Z2934 u59 59) u61 61),(R Z3997 u109 109),Z1410⟩⟩,⟨⟨(R u1 Z207 1),(R u39 Z1866 39),Z3445,(R Z4126 u109 109)⟩,⟨Z937,Z2339,Z3765,Z937⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R Z3912 u72 72),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),Z2989,Z4018,(R (R (R Z1497 u77 77) u95 95) u125 125)⟩⟩,⟨⟨Z359,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3553,Z4152⟩,⟨(R u18 Z981 18),Z2525,Z3810,(R u18 Z981 18)⟩,⟨Z1235,Z2773,(R Z3934 u76 76),Z1235⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3111,(R Z4039 u107 107),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨Z528,Z2065,Z3613,Z528⟩,⟨Z1058,(R (R Z2619 u55 55) u59 59),Z3849,Z1058⟩,⟨Z1347,Z2870,(R Z3955 u78 78),Z1347⟩,⟨(R u98 Z1731 98),Z3222,Z4060,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1824 u44 44),Z3327,Z4100⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3724,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2680,(R (R Z3895 u72 72) u76 76),(R u82 Z1120 82)⟩,⟨(R u96 Z1427 96),(R (R Z2959 u123 123) u125 125),Z4005,(R u96 Z1427 96)⟩⟩,⟨⟨Z249,(R (R Z1900 u103 103) u109 109),Z3495,(R Z4130 u109 109)⟩,⟨Z950,(R (R (R Z2377 u78 78) u109 109) u112 112),Z3787,Z950⟩,⟨Z1188,Z2733,(R Z3916 u72 72),Z1188⟩,⟨Z1519,Z2997,(R Z4024 u109 109),Z1519⟩⟩,⟨⟨Z406,Z2011,Z3578,Z4156⟩,⟨(R u82 Z1000 82),Z2541,Z3827,(R u82 Z1000 82)⟩,⟨Z1273,Z2782,(R Z3938 u76 76),Z1273⟩,⟨Z1659,(R (R Z3118 u123 123) u128 128),Z4044,Z1659⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z2077,Z3641,(R (R Z590 u16 16) u44 44)⟩,⟨Z1065,(R (R Z2642 u119 119) u123 123),Z3860,Z1065⟩,⟨(R Z1365 u59 59),(R Z2883 u55 55),(R Z3959 u78 78),(R Z1365 u59 59)⟩,⟨(R u98 Z1737 98),(R (R Z3226 u125 125) u128 128),Z4064,(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1746,(R u63 Z3266 63),Z4088⟩,⟨Z628,(R u34 Z2125 34),Z3680,Z628⟩,⟨Z1076,Z2652,Z3873,Z1076⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2906 u119 119) u128 128),Z3984,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1837 98),Z3339,(R Z4117 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2297 u47 47) u61 61),Z3758,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1152 u55 55),Z2693,(R Z3901 u72 72),(R Z1152 u55 55)⟩,⟨(R Z1469 u61 61),Z2966,Z4010,(R Z1469 u61 61)⟩⟩,⟨⟨Z306,(R u98 Z1932 98),Z3536,Z4143⟩,⟨Z961,(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3799,Z961⟩,⟨Z1212,Z2753,(R Z3922 u76 76),Z1212⟩,⟨(R u96 Z1541 96),(R Z3017 u90 90),Z4030,(R u96 Z1541 96)⟩⟩,⟨⟨Z471,(R u48 (R u39 Z2020 39) 48),Z3593,Z4161⟩,⟨Z1032,(R u98 (R u82 Z2577 82) 98),Z3833,Z1032⟩,⟨(R Z1283 u90 90),Z2793,(R Z3944 u78 78),(R Z1283 u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3177,Z4049,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u39 Z1764 39),(R u63 (R u48 Z3272 48) 63),Z4093⟩,⟨(R Z693 u16 16),(R u98 Z2148 98),Z3708,(R Z693 u16 16)⟩,⟨(R u18 Z1089 18),Z2657,Z3880,(R u18 Z1089 18)⟩,⟨Z1397,(R Z2911 u128 128),Z3992,Z1397⟩⟩,⟨⟨Z194,(R u39 Z1855 39),Z3399,(R Z4121 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u48 Z2331 48),Z3762,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2700,(R (R Z3907 u72 72) u107 107),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1478,Z2977,Z4015,Z1478⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1943 98),Z3542,Z4148⟩,⟨Z966,Z2511,Z3806,Z966⟩,⟨(R u96 Z1223 96),Z2762,(R (R Z3929 u76 76) u107 107),(R u96 Z1223 96)⟩,⟨(R u63 Z1571 63),(R (R Z3092 u44 44) u59 59),Z4034,(R u63 Z1571 63)⟩⟩,⟨⟨Z520,(R u48 Z2031 48),Z3606,Z4165⟩,⟨Z1051,Z2594,Z3840,Z1051⟩,⟨Z1341,Z2804,(R (R Z3950 u78 78) u107 107),Z1341⟩,⟨(R u34 Z1724 34),(R Z3200 u61 61),Z4057,(R u34 Z1724 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1799,Z3321,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3719,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2671,Z3884,(R u82 Z1109 82)⟩,⟨Z1414,(R (R Z2935 u59 59) u61 61),(R Z3998 u109 109),Z1414⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1867 39),Z3458,(R Z4127 u109 109)⟩,⟨Z938,(R u48 Z2342 48),Z3773,Z938⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R Z3913 u72 72),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z2991,Z4020,(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨Z365,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3574,Z4153⟩,⟨(R u18 Z983 18),Z2537,Z3817,(R u18 Z983 18)⟩,⟨Z1239,Z2778,(R Z3935 u76 76),Z1239⟩,⟨(R u96 (R u80 Z1646 80) 96),Z3112,(R Z4040 u109 109),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨Z532,Z2071,Z3620,Z532⟩,⟨Z1059,(R (R Z2620 u55 55) u59 59),Z3854,Z1059⟩,⟨Z1358,Z2872,(R Z3956 u78 78),Z1358⟩,⟨(R u98 Z1732 98),Z3223,Z4061,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1826 98),Z3328,Z4101⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3733,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1126,Z2681,(R (R Z3896 u72 72) u78 78),Z1126⟩,⟨Z1429,(R (R Z2960 u123 123) u125 125),Z4006,Z1429⟩⟩,⟨⟨Z261,Z1905,Z3496,(R Z4131 u109 109)⟩,⟨Z951,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3789,Z951⟩,⟨Z1192,(R (R Z2747 u119 119) u125 125),(R Z3917 u72 72),Z1192⟩,⟨Z1520,Z3003,Z4026,Z1520⟩⟩,⟨⟨(R u1 Z421 1),(R u48 (R u39 Z2013 39) 48),Z3579,Z4157⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2551 18) 34),Z3828,(R u82 Z1007 82)⟩,⟨Z1274,Z2783,(R Z3939 u76 76),Z1274⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z4045,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z2080,Z3654,(R (R Z591 u16 16) u44 44)⟩,⟨Z1069,(R Z2643 u119 119),Z3861,Z1069⟩,⟨(R Z1366 u59 59),(R Z2884 u55 55),(R Z3960 u78 78),(R Z1366 u59 59)⟩,⟨(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),(R Z4081 u107 107),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u39 Z1751 39),(R u63 (R u48 Z3267 48) 63),Z4089⟩,⟨(R Z639 u15 15),(R u34 Z2126 34),Z3683,(R Z639 u15 15)⟩,⟨(R u18 Z1077 18),Z2653,Z3874,(R u18 Z1077 18)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2907 u119 119) u128 128),Z3985,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z146,(R u98 Z1839 98),Z3341,(R Z4118 u107 107)⟩,⟨(R u82 Z906 82),(R (R Z2299 u47 47) u61 61),Z3759,(R u82 Z906 82)⟩,⟨(R Z1154 u55 55),Z2696,(R Z3902 u72 72),(R Z1154 u55 55)⟩,⟨(R Z1470 u61 61),Z2968,Z4012,(R Z1470 u61 61)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1936 98),Z3538,Z4144⟩,⟨Z962,(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3801,Z962⟩,⟨(R u96 Z1213 96),Z2755,(R Z3923 u76 76),(R u96 Z1213 96)⟩,⟨(R (R Z1551 u78 78) u90 90),Z3071,Z4031,(R (R Z1551 u78 78) u90 90)⟩⟩,⟨⟨Z472,(R u39 Z2021 39),Z3594,Z4162⟩,⟨Z1038,(R u98 (R u82 Z2583 82) 98),Z3835,Z1038⟩,⟨(R Z1285 u90 90),Z2794,(R Z3945 u78 78),(R Z1285 u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3194,Z4052,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u39 Z1765 39),Z3317,Z4094⟩,⟨(R Z694 u16 16),(R u98 Z2151 98),Z3710,(R Z694 u16 16)⟩,⟨(R u18 Z1094 18),Z2664,Z3881,(R u18 Z1094 18)⟩,⟨Z1402,Z2912,(R Z3995 u107 107),Z1402⟩⟩,⟨⟨(R u1 Z205 1),(R u39 Z1856 39),Z3437,(R Z4122 u107 107)⟩,⟨Z917,(R u48 Z2332 48),Z3763,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2706,(R (R Z3908 u72 72) u109 109),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2978,Z4016,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z321 u15 15),(R u98 Z1944 98),Z3543,Z4150⟩,⟨Z967,Z2512,Z3808,Z967⟩,⟨(R u96 Z1226 96),Z2767,(R (R Z3930 u76 76) u109 109),(R u96 Z1226 96)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z3094 u44 44) u59 59),Z4036,(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨Z521,(R (R (R Z2059 u72 72) u103 103) u112 112),Z3608,Z4166⟩,⟨Z1052,(R (R Z2615 u55 55) u59 59),Z3841,Z1052⟩,⟨Z1342,Z2805,(R (R Z3951 u78 78) u109 109),Z1342⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3201 u61 61),Z4058,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 Z1802 34),Z3323,Z4098⟩,⟨(R u18 (R u1 Z838 1) 18),Z2185,Z3721,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),Z2673,Z3885,(R u82 Z1113 82)⟩,⟨(R Z1415 u32 32),(R (R Z2938 u59 59) u61 61),Z4003,(R Z1415 u32 32)⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R u39 Z1868 39),Z3488,(R Z4128 u109 109)⟩,⟨Z948,(R u48 Z2344 48),Z3774,Z948⟩,⟨Z1182,(R (R Z2726 u55 55) u61 61),(R Z3914 u72 72),Z1182⟩,⟨Z1500,Z2992,Z4021,Z1500⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3575,Z4154⟩,⟨(R u82 Z997 82),Z2538,Z3823,(R u82 Z997 82)⟩,⟨Z1248,Z2779,(R Z3936 u76 76),Z1248⟩,⟨(R u96 (R u80 Z1649 80) 96),Z3113,Z4042,(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z2074,Z3632,(R (R Z587 u16 16) u44 44)⟩,⟨Z1063,Z2624,Z3858,Z1063⟩,⟨(R Z1363 u59 59),Z2878,(R Z3957 u78 78),(R Z1363 u59 59)⟩,⟨(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),Z4062,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1827 98),Z3333,Z4102⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2270 u107 107) u112 112),Z3735,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,Z2682,(R Z3898 u72 72),Z1129⟩,⟨(R u96 Z1438 96),(R (R Z2961 u123 123) u125 125),Z4007,(R u96 Z1438 96)⟩⟩,⟨⟨Z262,(R u34 Z1911 34),Z3500,(R Z4132 u109 109)⟩,⟨Z952,(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3791,Z952⟩,⟨Z1201,(R (R Z2748 u119 119) u125 125),(R (R Z3918 u76 76) u78 78),Z1201⟩,⟨(R u96 Z1528 96),(R Z3013 u90 90),Z4027,(R u96 Z1528 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u39 Z2014 39),Z3582,Z4158⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2557 18) 34),Z3829,(R u82 Z1009 82)⟩,⟨Z1277,Z2787,(R Z3941 u78 78),Z1277⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z4046,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z624,Z2083,Z3656,Z624⟩,⟨Z1070,(R (R Z2645 u119 119) u123 123),Z3863,Z1070⟩,⟨(R Z1367 u59 59),Z2897,Z3981,(R Z1367 u59 59)⟩,⟨(R u98 Z1740 98),(R u63 Z3236 63),(R Z4082 u107 107),(R u98 Z1740 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
