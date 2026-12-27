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
private def s2576655 : Store4 := (node (node (node (node (node (lf 90119) (lf 103366643761306) (lf 131407546245323) (lf 3309941)) (node (lf 14161191059) (lf 14564270217) (lf 134706483716275) (lf 11677319203)) (node (lf 417827) (lf 8929206034056162730178) (lf 3195139) (lf 126458199326806)) (node (lf 62125695639569) (lf 1827035) (lf 3457353) (lf 62125695639569))) (node (node (lf 13355835527) (lf 1548465) (lf 68726792478797) (lf 3441023)) (node (lf 47832447000599) (lf 1679437) (lf 136905641320661) (lf 11677769774)) (node (lf 126456052375686) (lf 1761367) (lf 3522841) (lf 16643981413)) (node (lf 133603213598867) (lf 133056343859394) (lf 3424599) (lf 133603213598867))) (node (node (lf 10403045515) (lf 1646787) (lf 16040943847) (lf 16107044880)) (node (lf 1261038683667202056) (lf 183623811153934) (lf 136905641107641) (lf 133053121708086)) (node (lf 129205167022219) (lf 136903762043081) (lf 3326251) (lf 138555109113976)) (node (lf 11437260579666835947542) (lf 1071984270166999238) (lf 3162467) (lf 11437260579666835947542))) (node (node (lf 9961448974183116652550) (lf 127008023044231) (lf 132507057856721) (lf 16643981336)) (node (lf 981886983751221386) (lf 50033618231379) (lf 139104597410012) (lf 14630469699)) (node (lf 11142112670088899641358) (lf 999920078253801626) (lf 3359035) (lf 11142112670088899641358)) (node (lf 1515703) (lf 108807751488355205353373736) (lf 3506539) (lf 1515703)))) (node (node (node (lf 1138823) (lf 68723570860061) (lf 130307900137643) (lf 3424633)) (node (lf 12013756563) (lf 7181279307) (lf 134156727763122) (lf 14630469667)) (node (lf 1368103) (lf 1744981) (lf 3326211) (lf 136353804124246)) (node (lf 1466419) (lf 23623073872) (lf 3457357) (lf 1466419))) (node (node (lf 7305658333200028598407) (lf 614467) (lf 68726792233005) (lf 196624)) (node (lf 14429642899) (lf 6241787981) (lf 16443662549) (lf 133052584837166)) (node (lf 7046832169) (lf 188022327394326) (lf 3490077) (lf 133056342933606)) (node (lf 2007219) (lf 893029) (lf 3359067) (lf 2007219))) (node (node (lf 13624369291) (lf 1745097) (lf 1974385) (lf 229400)) (node (lf 32437539397643) (lf 7583965261) (lf 136905573990584) (lf 13087752250)) (node (lf 128655344099466) (lf 136354006221000) (lf 3457327) (lf 128655344099466)) (node (lf 101717107957911) (lf 1071984270166769830) (lf 3408231) (lf 101717107957911))) (node (node (lf 9346855575561) (lf 1646665) (lf 1085498367919587504) (lf 12214255644)) (node (lf 10478164980977407000588) (lf 63227623530515) (lf 1056831) (lf 15704342595)) (node (lf 131403519221931) (lf 6241869853) (lf 3522875) (lf 131403519221931)) (node (lf 1531963) (lf 136355549880550) (lf 3285391) (lf 1531963)))) (node (node (node (lf 1597579) (lf 16980091067) (lf 1071986469458690218) (lf 3219847)) (node (lf 15944596496403) (lf 6107521035) (lf 2007157) (lf 16643981347)) (node (lf 88858040197222780681601030) (lf 14564368595) (lf 3514795) (lf 128657491050586)) (node (lf 12550856883) (lf 193522637176912) (lf 3457359) (lf 12550856883))) (node (node (lf 1122438) (lf 1663171) (lf 139104127639757) (lf 12214255632)) (node (lf 118209782145159) (lf 14832738507) (lf 16980549845) (lf 12214362166)) (node (lf 58827831877675) (lf 119311441748119) (lf 3227941) (lf 133056611369066)) (node (lf 2007229) (lf 1612345848116297798) (lf 3318163) (lf 2007229))) (node (node (lf 15944059559947) (lf 5839069255) (lf 13577380161132188991536) (lf 12482723864)) (node (lf 10404369013426299748362) (lf 7583965201) (lf 68727329366109) (lf 126456320278586)) (node (lf 7315267629) (lf 1558296054712647706) (lf 3162419) (lf 7315267629)) (node (lf 101167352135830) (lf 62129454243913) (lf 3539303) (lf 101167352135830))) (node (node (lf 10035389090457605750792) (lf 7047028745) (lf 1990771) (lf 14362001436)) (node (lf 1269903) (lf 63228026183699) (lf 8658067577) (lf 16241279043)) (node (lf 792729753094504590) (lf 8389369885) (lf 3309887) (lf 792729753094504590)) (node (lf 11584834533905444192282) (lf 1925227) (lf 3482023) (lf 11584834533905444192282)))) (node (node (node (lf 4764852231) (lf 4228309039) (lf 1941613) (lf 3506557)) (node (lf 30238247673875) (lf 120410282221707) (lf 68727597867093) (lf 11677491246)) (node (lf 127005338427527) (lf 16443449557) (lf 3211535) (lf 138553095848026)) (node (lf 16308986035) (lf 106994141352965631956762658) (lf 3391829) (lf 16308986035))) (node (node (lf 2885804043) (lf 696393) (lf 138554573168844) (lf 14362001424)) (node (lf 31337759301641) (lf 15906611405) (lf 1693423836756607032) (lf 12214640694)) (node (lf 90068884532267570048622626) (lf 999917878962176150) (lf 3211559) (lf 136355548954736)) (node (lf 31339772796951) (lf 128108608643271) (lf 3473761) (lf 31339772796951))) (node (node (lf 1171471) (lf 6912794631) (lf 132507192107217) (lf 15435874328)) (node (lf 14698111115) (lf 14027423944) (lf 14020102025498824769596) (lf 136351925076026)) (node (lf 34637904994319) (lf 121510733373595) (lf 3473719) (lf 34637904994319)) (node (lf 31339772715033) (lf 66528037642313) (lf 3342697) (lf 31339772715033))) (node (node (lf 5570224147) (lf 15638012103) (lf 1666395641519816754) (lf 16107044892)) (node (lf 1826959) (lf 133605361361107) (lf 1056889) (lf 16912449603)) (node (lf 1071952929991475342) (lf 138553297944788) (lf 3293509) (lf 1071952929991475342)) (node (lf 102816351084699) (lf 1630362445917470762) (lf 3424627) (lf 102816351084699))))) (node (node (node (node (lf 286727) (lf 102816283967642) (lf 131407546245291) (lf 3342709)) (node (lf 10403111059) (lf 8560262142083443769480) (lf 134706483585203) (lf 12214255651)) (node (lf 811043) (lf 8043744303020015894674) (lf 3227907) (lf 128657222615126)) (node (lf 11215841098488869093392) (lf 1827031) (lf 3539273) (lf 11215841098488869093392))) (node (node (lf 11208417415) (lf 1515697) (lf 68726792478765) (lf 3473791)) (node (lf 47832446984211) (lf 6241755211) (lf 16712114419) (lf 126455514972206)) (node (lf 3825541159) (lf 47834326425623) (lf 3244315) (lf 16912449637)) (node (lf 1089973376620322962) (lf 133056612294850) (lf 3473751) (lf 1089973376620322962))) (node (node (lf 11476787339) (lf 1679555) (lf 16040943791) (lf 16241278992)) (node (lf 1269787) (lf 183623811121166) (lf 136904835801273) (lf 136351656640566)) (node (lf 102266259726474) (lf 1117012018962530504) (lf 3359023) (lf 102266259726474)) (node (lf 11437260579666835849238) (lf 1071984270166999206) (lf 3309923) (lf 11437260579666835849238))) (node (node (lf 11745222795) (lf 963880284776317062) (lf 132507057856689) (lf 16912449560)) (node (lf 33537051025429) (lf 63227757764691) (lf 139104597409980) (lf 14631329882)) (node (lf 11142112669538808283150) (lf 999919527894007962) (lf 3391803) (lf 11142112669538808283150)) (node (lf 16711622839) (lf 136905372803303) (lf 3539307) (lf 16711622839)))) (node (node (node (lf 1204359) (lf 68723570745373) (lf 131407411962059) (lf 3449251)) (node (lf 14161240211) (lf 5167996939) (lf 1099011914909499570) (lf 15435874339)) (node (lf 30239724216359) (lf 7852433491) (lf 3350935) (lf 138552827412566)) (node (lf 63225878470707) (lf 23623368796) (lf 3359055) (lf 63225878470707))) (node (node (lf 13745036271623) (lf 680003) (lf 110016824868412175078228012) (lf 229392)) (node (lf 12282159239) (lf 7315496973) (lf 139104933028053) (lf 136351119769646)) (node (lf 7046897705) (lf 1540278906820018198) (lf 3522845) (lf 136354877866086)) (node (lf 1548473) (lf 958565) (lf 3391835) (lf 1548473))) (node (node (lf 13624500363) (lf 1745101) (lf 62129722695729) (lf 286744)) (node (lf 50029725442059) (lf 663625) (lf 136904768684216) (lf 117660227125306)) (node (lf 3288703019) (lf 136354006204616) (lf 3506479) (lf 3288703019)) (node (lf 100617327796375) (lf 1071983720075411622) (lf 3424615) (lf 100617327796375))) (node (node (lf 26939175854093) (lf 5436416071) (lf 1085498367919390896) (lf 12482723868)) (node (lf 10478164998020038606868) (lf 63228026216531) (lf 25636634686) (lf 15705071722)) (node (lf 131403519221927) (lf 68725718605853) (lf 3162431) (lf 131403519221927)) (node (lf 11584834534455804051498) (lf 131957033582792) (lf 3375473) (lf 11584834534455804051498)))) (node (node (node (lf 1597587) (lf 2072765) (lf 1071986469458493610) (lf 3375485)) (node (lf 46731190542357) (lf 7181262859) (lf 68727597867123) (lf 16912449571)) (node (lf 88859811120682653817520134) (lf 14832804051) (lf 3547567) (lf 131956025983066)) (node (lf 12282388627) (lf 1859683) (lf 3490127) (lf 12282388627))) (node (node (lf 1638537) (lf 1728707) (lf 139104396091597) (lf 12482723856)) (node (lf 963870385950048390) (lf 15906480331) (lf 2039929) (lf 13087719478)) (node (lf 58827831894059) (lf 119311441649815) (lf 3309861) (lf 136355146301546)) (node (lf 1098981675520901268) (lf 1612345848116297766) (lf 3375457) (lf 1098981675520901268))) (node (node (lf 24740957921293) (lf 6912811079) (lf 13577380161132188794928) (lf 548888)) (node (lf 12550627475) (lf 7583965257) (lf 68727329366077) (lf 128655343566906)) (node (lf 7315365933) (lf 1558296054712582170) (lf 3309875) (lf 7315365933)) (node (lf 101167352037526) (lf 66527500755017) (lf 3178857) (lf 101167352037526))) (node (node (lf 10035389090457605734408) (lf 12101532530700077023240) (lf 64329148555347) (lf 14630469660)) (node (lf 1826971) (lf 102158438002440724053245970) (lf 8658067569) (lf 16241942642)) (node (lf 1071953480082866342) (lf 139103053766869) (lf 3350935) (lf 1071953480082866342)) (node (lf 103916399648939) (lf 59930565173323) (lf 3506545) (lf 103916399648939)))) (node (node (node (lf 2617434119) (lf 1432179320012849198) (lf 68727060930667) (lf 3359103)) (node (lf 47830433718291) (lf 129207314768011) (lf 13724918087124272316500) (lf 13087653934)) (node (lf 127005875298439) (lf 14564368533) (lf 3375377) (lf 15435874405)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 3424597) (lf 102816619585683))) (node (node (lf 5033287691) (lf 696397) (lf 16175194347) (lf 14630469648)) (node (lf 1261021641035644936) (lf 8707854109071898132620) (lf 1693423836756508728) (lf 126456051843126)) (node (lf 102816082649227) (lf 999917878962077846) (lf 3162411) (lf 138554572243056)) (node (lf 34638441930791) (lf 128108608643239) (lf 3490145) (lf 34638441930791))) (node (node (lf 1140973579) (lf 98531217821732469624815622) (lf 132507192107185) (lf 15704342552)) (node (lf 14698373275) (lf 16107839692) (lf 14020102025498287898684) (lf 138550948364346)) (node (lf 11142112670088899674150) (lf 122610245066907) (lf 3506487) (lf 11142112670088899674150)) (node (lf 66524279136281) (lf 66528037642281) (lf 3359083) (lf 66524279136281))) (node (node (lf 5570256915) (lf 14564335817) (lf 1666395641519685682) (lf 16241279004)) (node (lf 122056126677134) (lf 133605361377491) (lf 1056881) (lf 16913031292)) (node (lf 1450033) (lf 138553297944780) (lf 3342661) (lf 1450033)) (node (lf 846779546229620890) (lf 1630362445917274154) (lf 3473779) (lf 846779546229620890))))) (node (node (node (node (lf 548871) (lf 1548349) (lf 130307900334283) (lf 3252619)) (node (lf 12013723795) (lf 1663051) (lf 134156727894226) (lf 12482723875)) (node (lf 335907) (lf 8929188018558074372242) (lf 3260675) (lf 131955757547606)) (node (lf 16174686383) (lf 8657805393) (lf 3342667) (lf 16174686383))) (node (node (lf 13355901063) (lf 12617973936) (lf 68727060930637) (lf 3506559)) (node (lf 47832446984199) (lf 7315497035) (lf 139104664576213) (lf 128654538260526)) (node (lf 7046766631) (lf 188022327492678) (lf 3277083) (lf 128658296356966)) (node (lf 1515699) (lf 827491) (lf 3490135) (lf 1515699))) (node (node (lf 13624270987) (lf 1745091) (lf 16040911023) (lf 16643981328)) (node (lf 32437539397651) (lf 183623408467982) (lf 136905574121688) (lf 138550679928886)) (node (lf 128655344124075) (lf 119311374647496) (lf 3408175) (lf 128655344124075)) (node (lf 11437260579116744491030) (lf 8781695141208057757862) (lf 3342691) (lf 11437260579116744491030))) (node (node (lf 11745222791) (lf 1035937878814244998) (lf 132507057660081) (lf 286748)) (node (lf 51131384569883) (lf 63228026200147) (lf 139104597278908) (lf 15435874371)) (node (lf 97318524510375) (lf 1810525) (lf 3473723) (lf 97318524510375)) (node (lf 16711622839) (lf 132506789404873) (lf 3178861) (lf 16711622839)))) (node (node (node (lf 1597575) (lf 1548475) (lf 131407411962027) (lf 3506553)) (node (lf 14161436819) (lf 58829040082955) (lf 1099011914909499570) (lf 15704342563)) (node (lf 30239724199943) (lf 7852499029) (lf 3449251) (lf 14630559834)) (node (lf 63225610002451) (lf 193522637176912) (lf 3408207) (lf 63225610002451))) (node (node (lf 22541666230281) (lf 811075) (lf 139104396091627) (lf 286736)) (node (lf 14429642887) (lf 100344827939109294114947084) (lf 16980582645) (lf 138550143057966)) (node (lf 1400875) (lf 122610110882003) (lf 3178789) (lf 138553901154406)) (node (lf 2007225) (lf 1892455) (lf 3473755) (lf 2007225))) (node (node (lf 7453250302387237781643) (lf 116561924391106) (lf 62129454063665) (lf 11677319192)) (node (lf 50031738724379) (lf 925777) (lf 1121530463204868280) (lf 119859250413626)) (node (lf 4094009387) (lf 1794139) (lf 3522863) (lf 4094009387)) (node (lf 828762948696850582) (lf 1908841) (lf 3457383) (lf 828762948696850582))) (node (node (lf 10035244958226898321416) (lf 7047028807) (lf 1085498367650955440) (lf 548892)) (node (lf 10478164998020038606860) (lf 50033618214931) (lf 1958111) (lf 16107044931)) (node (lf 131403384971431) (lf 6241820701) (lf 3211583) (lf 131403384971431)) (node (lf 11584834534455804051482) (lf 136355080093896) (lf 3441009) (lf 11584834534455804051482)))) (node (node (node (lf 106662426919046) (lf 4228341815) (lf 1062978719843958954) (lf 3391869)) (node (lf 14228299922) (lf 99740291233316286277107722) (lf 66528306159701) (lf 100067235512366)) (node (lf 100617059360903) (lf 16443416787) (lf 3383707) (lf 133055537627226)) (node (lf 16308953267) (lf 63229100089443) (lf 3162451) (lf 16308953267))) (node (node (lf 1138699) (lf 1859779) (lf 131957302051020) (lf 548880)) (node (lf 13745439023113) (lf 14832771277) (lf 1693423836756607080) (lf 117659958689846)) (node (lf 58827026554891) (lf 122609976631495) (lf 3326245) (lf 138554169589866)) (node (lf 1499191) (lf 1612345848116068390) (lf 3408225) (lf 1499191))) (node (node (lf 42333143965709) (lf 6912925767) (lf 13577380161131920359472) (lf 14362001432)) (node (lf 14698111123) (lf 5436416017) (lf 14020102025498824900700) (lf 131953878499386)) (node (lf 1433647) (lf 1558295504352788506) (lf 3359031) (lf 1433647)) (node (lf 100617260679318) (lf 66527500754985) (lf 3211625) (lf 100617260679318))) (node (node (lf 1204243) (lf 14027399367) (lf 64329148424243) (lf 15435874332)) (node (lf 1237135) (lf 102158438020455122562727954) (lf 1056893) (lf 16643981379)) (node (lf 1071953480082866318) (lf 139103053766861) (lf 3547567) (lf 1071953480082866318)) (node (lf 103916399648923) (lf 59930564976683) (lf 3359091) (lf 103916399648923)))) (node (node (node (lf 10134610055) (lf 12685090993) (lf 62129722712141) (lf 3383707)) (node (lf 30238247673863) (lf 981896882577490058) (lf 13724936101522781798484) (lf 117659421818926)) (node (lf 100067236438150) (lf 16443482325) (lf 3490065) (lf 15704342629)) (node (lf 133603213631667) (lf 133606435250403) (lf 3359063) (lf 133603213631667))) (node (node (lf 5033385995) (lf 827469) (lf 16175194343) (lf 15435874320)) (node (lf 1261038683667218452) (lf 5436432455) (lf 136905641238745) (lf 128655075131446)) (node (lf 129205167055019) (lf 999917328870719638) (lf 3244331) (lf 136355683172466)) (node (lf 34638307581975) (lf 131407143526599) (lf 3514795) (lf 34638307581975))) (node (node (lf 1140973575) (lf 127008023060679) (lf 132507192074417) (lf 16107044888)) (node (lf 120409073868947) (lf 16107839688) (lf 139104664527069) (lf 14362001475)) (node (lf 11142049619144025096206) (lf 999920078253867210) (lf 3522871) (lf 11142049619144025096206)) (node (lf 66524279021593) (lf 62129453998121) (lf 3391851) (lf 66524279021593))) (node (node (lf 10134659219) (lf 15638077641) (lf 1666395090623021106) (lf 16643981340)) (node (lf 319523) (lf 120410953375891) (lf 3162371) (lf 119861129461846)) (node (lf 62125695688721) (lf 138553297895628) (lf 3342663) (lf 62125695688721)) (node (lf 103366643826858) (lf 1630361895557480490) (lf 3506547) (lf 103366643826858))))) (node (node (node (node (lf 9518817198302440800262) (lf 33539064438813) (lf 130307900334251) (lf 3375481)) (node (lf 14161207443) (lf 6107537483) (lf 134156727894194) (lf 14362001443)) (node (lf 1315106069726691362) (lf 8929206032956583854226) (lf 3293443) (lf 133055269191766)) (node (lf 16107577518) (lf 193522637176912) (lf 3391821) (lf 16107577518))) (node (node (lf 13356032135) (lf 581699) (lf 68727060930605) (lf 3539327)) (node (lf 12282159251) (lf 5167996941) (lf 16980549875) (lf 131953073193006)) (node (lf 3825606697) (lf 188022327492630) (lf 3391773) (lf 131956831289446)) (node (lf 1548467) (lf 860261) (lf 3539287) (lf 1548467))) (node (node (lf 11476885643) (lf 1679561) (lf 1080995317913796782) (lf 16912449552)) (node (lf 50029725442067) (lf 1712209) (lf 136905574121656) (lf 12482797626)) (node (lf 128654538793098) (lf 136354006221012) (lf 3440943) (lf 128654538793098)) (node (lf 101717107957927) (lf 1044962122311188646) (lf 3359079) (lf 101717107957927))) (node (node (lf 95667109314694) (lf 1035945575395639430) (lf 1085498367919587536) (lf 11677319196)) (node (lf 10478020865789331144716) (lf 50033483997203) (lf 139104060407996) (lf 15436636262)) (node (lf 97318524510351) (lf 8389369947) (lf 3506491) (lf 97318524510351)) (node (lf 2039993) (lf 136905372803273) (lf 3342701) (lf 2039993)))) (node (node (node (lf 1204363) (lf 16980091067) (lf 1071986469458690250) (lf 3187075)) (node (lf 7748434236364146507923) (lf 7181393995) (lf 133605831098546) (lf 16107044899)) (node (lf 56628540203047) (lf 12544308438262509879316) (lf 3482023) (lf 126458467762266)) (node (lf 11289668611578869858322) (lf 23623368784) (lf 3440975) (lf 11289668611578869858322))) (node (node (lf 40133852274697) (lf 1630403) (lf 132507057873101) (lf 11677319184)) (node (lf 14429905047) (lf 14027432139) (lf 16712114389) (lf 102266795671606)) (node (lf 58827026571307) (lf 119311441748167) (lf 3195173) (lf 131957099724906)) (node (lf 1548437) (lf 57731273252903) (lf 3490139) (lf 1548437))) (node (node (lf 1155085) (lf 1630279) (lf 13577380161132188991568) (lf 12214255640)) (node (lf 10404224881745549475850) (lf 663569) (lf 2072701) (lf 12483076154)) (node (lf 4094042157) (lf 1558296054712647754) (lf 3211569) (lf 4094042157)) (node (lf 101167352135846) (lf 66528037642343) (lf 3506535) (lf 101167352135846))) (node (node (lf 10035389090457605750796) (lf 7047094345) (lf 1085497268139327664) (lf 1597468)) (node (lf 1269911) (lf 63227757748243) (lf 1949918) (lf 16107724912)) (node (lf 131403384971407) (lf 6241755165) (lf 3277119) (lf 131403384971407)) (node (lf 11584834534455803985946) (lf 136355549880520) (lf 3457393) (lf 11584834534455803985946)))) (node (node (node (lf 1543626759) (lf 4228341807) (lf 1071985919098699946) (lf 3416479)) (node (lf 1237015) (lf 129207314784459) (lf 68727329415253) (lf 102266258800686)) (node (lf 127005875364007) (lf 14832836821) (lf 3358987) (lf 136354072559706)) (node (lf 12550824083) (lf 106993846205060452603936802) (lf 3342675) (lf 12550824083))) (node (node (lf 1812062219) (lf 630857) (lf 138554371817676) (lf 1597456)) (node (lf 31337759301653) (lf 15906513101) (lf 13872528070710125199416) (lf 119858981978166)) (node (lf 90067113590792198824411146) (lf 999917878962176198) (lf 3162407) (lf 133057014022256)) (node (lf 34638441930803) (lf 1612345298024710182) (lf 3440993) (lf 34638441930803))) (node (node (lf 1671309) (lf 5839052807) (lf 132507192107241) (lf 14630469656)) (node (lf 12550627467) (lf 7583965201) (lf 14020102025498824900668) (lf 133053390143546)) (node (lf 26941189349391) (lf 121510733439131) (lf 3424567) (lf 26941189349391)) (node (lf 1515577) (lf 57731273269289) (lf 3309929) (lf 1515577))) (node (node (lf 1812127763) (lf 14564270279) (lf 1666395641519816786) (lf 15704342556)) (node (lf 1826967) (lf 133605092925651) (lf 8658034801) (lf 16644595832)) (node (lf 1071953480082833550) (lf 121510666338508) (lf 3178821) (lf 1071953480082833550)) (node (lf 103916399583387) (lf 1630362445917470794) (lf 3391859) (lf 103916399583387)))) (node (node (node (lf 11208351879) (lf 1548473) (lf 62129722712109) (lf 3408255)) (node (lf 47830433718279) (lf 1053954476615417994) (lf 139104933028083) (lf 119858445107246)) (node (lf 126455515504774) (lf 14832803989) (lf 3522833) (lf 16107044965)) (node (lf 133602945163411) (lf 128658297348290) (lf 3408215) (lf 133602945163411))) (node (node (lf 80396297311661228071944203) (lf 11953940565911115726914) (lf 16175194287) (lf 15704342544)) (node (lf 1261038683667218440) (lf 183623811153990) (lf 136905641238713) (lf 131953610063926)) (node (lf 129204361715851) (lf 136903762043093) (lf 3309867) (lf 138554706460786)) (node (lf 11437260579666835947558) (lf 131407143526567) (lf 3539297) (lf 11437260579666835947558))) (node (node (lf 3154255887) (lf 118210990497927) (lf 132507191877809) (lf 16241279000)) (node (lf 120409073868939) (lf 1728595) (lf 139104664527037) (lf 14362894422)) (node (lf 11142112670088899674126) (lf 999920078253867162) (lf 3211577) (lf 11142112670088899674126)) (node (lf 1405154423445192728) (lf 108807751456828358694338600) (lf 3457387) (lf 1405154423445192728))) (node (node (lf 10403094675) (lf 15638143177) (lf 134706483716307) (lf 16912449564)) (node (lf 352291) (lf 133605092909203) (lf 3187075) (lf 14362124374)) (node (lf 62125695672337) (lf 14967070935) (lf 3424585) (lf 62125695672337)) (node (lf 103366643826842) (lf 131407546245347) (lf 3539315) (lf 103366643826842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa3a1c2fb066d 0xb3415f47458752 0x89c11683b08e8f 0x3f408183b28e93) (w 0x1d3613d824c8e97 0x151a3a7c61d0b8d 0x1d4e2e587518c16 0x17b23aac60b0c11)) (q (w 0xd2a3abc6090c16 0xe741e0475984f6 0x150e30e85428eb7 0x18243aec60b0b6d) (w 0x12e43b0c38f0ebf 0x1d961e784b48ec7 0x1d9e28a861b09d5 0x16ca3b4c61d0c0d))) (q (q (w 0x187430d476b8c3a 0x1dbe27585b30edb 0x1d3c3034771871e 0x1dce1e787650762) (w 0x18f22b0c61d0ac1 0x17323bac72705ae 0x1dde1db85cd8a1e 0x17aa3b6c76d0c0d)) (q (w 0x1dee30d87798c3a 0x14723bec5b3071d 0x4f40bc451d8b7a 0x1e06087815a8eff) (w 0x19e22a1c5430bd5 0x13aa3c1c71306d2 0x144c31347858c4a 0x8d4207478789d6)))) (q (q (q (w 0xb5c1c747898462 0x1e36099815e8f17 0x15423c7c1a10029 0x2bc07d45518c1e) (w 0x9d413d833a8f23 0x1de63bc85c68f27 0x103a3cac42d08cd 0x185c2da4797885a)) (q (w 0x1b7c00a47998c2a 0x1e762de85ba8f37 0x164a2c8c5f10b21 0x1e7e2a585938b7a) (w 0x16a2286c50d0aad 0x1e862d985a98c3a 0x158a3d1c5110acd 0x1e8c2d747a58c2e))) (q (q (w 0x1e9e37180148f47 0x523d4c6fb0029 0x142c2bd47ab8d92 0x13aa3d6c535047e) (w 0x1e1c2ae47af8c42 0x35406c80148f0f 0x8c4119835c8f63 0x155630e85548f67)) (q (w 0x16822adc5110ab5 0x18742ce47b58c16 0x523dcc6070f6f 0x17c431147bb8d66) (w 0x5842a4c4eb0a92 0x1536289854c8f7b 0x16ca3dfc3750499 0x185c30a47c18f6e))))) (q (q (q (q (w 0x14442dd838c8f87 0x1f1610686ca8a23 0x14d23e3c577047d 0x1322285c1070a16) (w 0x83c0ff4535893e 0x35c06987a68f93 0x18c07d47cb81b6 0xcf23e7c0d70f9b)) (q (w 0x523e8c22f0466 0x8923e9c0d701a6 0x1e641c847d5830a 0x1f6606a80148faf) (w 0x16cc3edc61d0b15 0x16aa3efc2c30fbb 0x167e2cf85ab8c2e 0xf8c39d47e186a2))) (q (q (w 0x61439d47e38e5a 0xf8c38047e58d5a 0x13e436147e78e0a 0x155e3a885568fd3) (w 0x1d460b581a7039d 0x1fae08b84450791 0x1fb639482eb0e1d 0x1fbe11782350795)) (q (w 0x523f8c3cf0769 0x1f4400a47f38d36 0x1fde27c872a8feb 0xfb23fcc13b02e9) (w 0x1fee235846904fa 0x1ce23fec5bd0c49 0x7f23ffc4fb09f2 0x11b2400c20d0322)))) (q (q (q (w 0x17ba401c27b04fe 0x18742ed450f8a1e 0x17be30585f88bb7 0x11a22fcc61d0be9) (w 0x43c38748058832 0x17e42f548078d6e 0xe463af83909013 0x52405c6070975)) (q (w 0x7fa406c0ad0152 0x13f2407c1a50356 0x1c29688118c1e 0x4bc09a8813820e) (w 0x205630b85f6826b 0x62428a85f508f1 0x17dc30b85c88a2b 0x1a2e4c47d076e))) (q (q (w 0x5227ec4ff09fa 0x17d605584ff814e 0x151240bc49308f5 0x206e2b188198c2e) (w 0x207636c81330d55 0x1362289c5130ad1 0x12e22b4c3710412 0xe461c8881f83b6)) (q (w 0x105a410c09701f5 0x12ea411c0470092 0x10b420848258ebe 0x20a624884e0904f) (w 0x1382415c2d708a9 0xdcc3df482d885a 0x20be0d484e48f7f 0x13922fbc8190bed)))))) (q (q (q (q (q (w 0x177a418c3650922 0x6c427045df8be2 0x4cc1fd483389ce 0x20de30b85dc906b) (w 0x7aa41cc1db0ca9 0xf94233483b8a26 0xf1608483c4907b 0xd8a2eec8190bb9)) (q (w 0x165240cc2310466 0x1bdc3ec45958c1e 0x5ec0bb47d98e2e 0x210610784e4907f) (w 0x17aa421c41b09b5 0xbec1b148458f6e 0x212620d8452908f 0xcf2425c60b0b95))) (q (q (w 0x932426c023004e 0x9dc19c484f862e 0x1da63b4858a90a3 0x119a429c2b106bd) (w 0x155c0ad485587da 0x215e13b824c8aaf 0x216626281ad0995 0x131242dc3cd0995)) (q (w 0x4fc0bc485d87d6 0x17b62f6845490bf 0x8fc00388110aed 0x244017802b0aef) (w 0x204605e80bf0126 0x21862228443073d 0x41a431c3cd098d 0xc6427047ad8f5a)))) (q (q (q (w 0x219e24f84e090cb 0x21a637e80cd0ce1 0x98a2abc5570389 0x92c1bd486b84ee) (w 0x16f42f9437986f2 0x21b617d833886f7 0x1a8a437c00b00cd 0x214419e487184aa)) (q (w 0x214e429836290a3 0x12e20c9c19303a1 0x124c3b6c4eb0eda 0x21d63b7838a90e7) (w 0x13ac1a785ab0c3d 0xb40ee80be90ef 0xa1c148857690f3 0x21f61ce848490f7))) (q (q (w 0xd7c1ae8049053d 0x22060d584c890ff 0x1abc441c0db03fd 0x1f741c34885842e) (w 0xb34444c2c1110f 0x22363e0838e9117 0xb842bb488f8652 0xf34236489185da)) (q (w 0x225625184849127 0x225e0d481b103f9 0xf3c3b0c7610975 0x226e1b383529133) (w 0x22761a887a10715 0x114a1bdc37b0b75 0xb341c6489f859a 0x228e0d4848e9143))))) (q (q (q (q (w 0x65424348a5890a 0xe742548484914f 0x22a63c381c08953 0xe3c455c7dd057d) (w 0x7042ad85a4915b 0x188e31184ea8ab7 0x1ab2457c2cf0c5d 0x69426448b1885a)) (q (w 0x22d60d284c69167 0x22c435348b7879a 0x22e627b84f11163 0x1d762d0875d0715) (w 0x22ee27d84f51161 0x10b41c782cd0d4d 0xd9c30e86ad0b66 0x22f627588750c36))) (q (q (w 0x1a7a45fc36510e9 0xe6c1d848c18702 0x1ff42d248c38b86 0x95419487fd89d6) (w 0x231e30f84ea918b 0x199a464c37110e9 0xd9c43a48cb86d2 0x185430b861e919b)) (q (w 0x15ec11f461f89d6 0x185c2da838a8af7 0xd9c26a88cf8c2a 0x124425286ad11a3) (w 0xd9c16688b091a7 0x16cc458c38b071e 0x65424448d58c3a 0x1a5420c869f11a6)))) (q (q (q (w 0x6f419448d78702 0x18742e7859d076e 0x23662dd85b30b7a 0xe4c12a88bd1162) (w 0x106434f88d3090a 0xe0c46b83810d3a 0x9c1e148b18d46 0x12a445d88b0917b)) (q (w 0x12141ff84ee8953 0x186c3b583869163 0x113c3bc83b08ed7 0x16923bcc3cf059a) (w 0x234c45845a58b7a 0x144c31348d78832 0xcda46dc4eb03e2 0x100427748dd84ca))) (q (q (w 0x1d943ab844e8803 0x237e35186a7079e 0x13ac10a820f0d2d 0x15d42ae48e18d2a) (w 0xcdc01283388abb 0x1a7c25488d691c7 0xd7418e88b091af 0x237a458c8d70952)) (q (w 0x22c246bc6a7059a 0xe1a200c4a90802 0x22c622784a986f6 0x7f434b48df859a) (w 0x712472c2050412 0x13ec35348e78aba 0x23ae27a86ac91d3 0x2372200c8bb0801))))))) (q (q (q (q (q (q (w 0x16d445048bb91c6 0x124426a86150c2e 0x2376057833c8c2b 0x22c2476c1a90909) (w 0x22c245bc6a7116e 0xb3445b86ab079e 0x1a9c27988ed0902 0x106435683670d46)) (q (w 0x10041268431085e 0x185424448ed8d36 0x13cc20c836711da 0x10c4356842f0d4e) (w 0x23b634d8401049a 0x73c0e88023023d 0x1a7c1c0835c91df 0x93415c82b311da))) (q (q (w 0x2292200c69b0802 0x100620088ed873a 0x1a9c27d8483116d 0x185627d8614916f) (w 0x13bc1ff88b7090d 0x100420c82cd0c2a 0x1e841c646158d4e 0x1ab41b38614916f)) (q (w 0xc5442e46158862 0x1a6c30a824d0622 0x13ec46f46158802 0x10c4356836711e3) (w 0x185435583cf0832 0xc92479c6a30d4e 0xb3412a844f108a 0x93417b869d09f6)))) (q (q (q (w 0x185435583cf11e6 0xb7c20c869b0d4e 0x132230ac6a30802 0x23542ce484583ce) (w 0x1a7446ac255064a 0x1ab412684f505ee 0x1a6c30a842d085e 0x1856351840105be)) (q (w 0xc92479c2550649 0x954446c2cd111a 0x23d6351840105be 0x10c435684f50d4e) (w 0x1a6c17c824d085e 0x185434f82fb0d3a 0x36c34b46158802 0x1dee3bd84ea91ef))) (q (q (w 0x185247cc43b09dd 0x13ec47a46158706 0x185630a869d0d4e 0xc9a47ac3cf0761) (w 0x235247dc5b70f6a 0x1a7417c869f05be 0x1854217824d05ee 0x235635184010d36)) (q (w 0x235445c88450d55 0x10bc1268311062a 0x1856200869b0c2a 0x237a46ac143082d) (w 0x237e19a83c1079a 0x1392453c4a3114d 0x93418883131102 0x10e2440c431093e))))) (q (q (q (q (w 0x110427748fd8496 0x2342480c61511ff 0x220435684190922 0xc0a468c69b0802) (w 0x121c04688df11fa 0x11041ce841911a2 0xd3448086a70c2a 0x100444086ad06ce)) (q (w 0xdc433348d18d36 0xf041e688b111bf 0xb7c20c888d049e 0x1ab430a8441073a) (w 0xb3434d84011102 0x234434f82fb0d3a 0x98a446c6a70802 0x23461e083c3004e))) (q (q (w 0x113a47ec3ef0781 0x17ac46882cd079a 0x1a74192859d0c3a 0x106434d8901066a) (w 0x93c353840105be 0xe74220888d11fa 0x185c46343358c2a 0x13122b1c1ef0ac6)) (q (w 0xa7446a488d87c6 0x23f608e83ca91ab 0x66446a800904c6 0x121c220839d032a) (w 0x93417c82f7062a 0x100434d8335085e 0x23aa19ac615073a 0xcd445c86ab1102)))) (q (q (q (w 0x74a19ac4010d36 0x2044317440183ca 0x8540cc86968c2b 0x189427588dd0d2a) (w 0xd9c1c385bb0b7a 0x136447286669103 0x186444084890922 0xd9c1c385bb0b7a)) (q (w 0x189446e88e09103 0xd941c385bb0b7a 0x1ab424f84e109c6 0x103419a82651102) (w 0x1a9c166869b112a 0xa4430a86669103 0xedc3a381bd0376 0x1a54406833d049e))) (q (q (w 0x1a6c35086810d32 0x2c420041bb8012 0x162c27581bb0163 0x187431285cf0a42) (w 0x16fc2d985bd0aea 0xb341b383870b76 0x2c447041bb909a 0xe1c2dd85bd0c4a)) (q (w 0x127c27084e306ca 0x220442681bb0d5a 0xe4c15086a3066a 0x1a9c166824d112a) (w 0x6ee277869b0c9a 0x2c2200c21511ed 0x100434a87b1109a 0x16f4312869b09d6)))))) (q (q (q (q (q (w 0xd9416683870b76 0x1a7c429829706ba 0x1a9c34d824d0376 0xb343b540b18706) (w 0xbb400b80068377 0xc9419485070522 0x16742d887470586 0xe6c30e85c30b16)) (q (w 0x9541c388d90b66 0x1a640dd84eb059a 0x1a9c1f886a10d02 0xd9c34e86950d46) (w 0x18963b584ea8c2b 0xd741b2876b859a 0x1a7c42982970802 0x1a9c34d824d0c2a))) (q (q (w 0x13ec05884710d2a 0x6ec47044018d4e 0x127c43384e306ca 0x1a9c27d84010d5a) (w 0x16c446141bb866a 0x224428383d10803 0xa441768017000e 0x1d1c16183250652)) (q (w 0x18742e7858b0b3a 0xe1c2dd85b30b7a 0x132a30ac2cd04aa 0x2c40f283eb068a) (w 0x6ee0dd86a709f6 0xd943df86150d3d 0x1852406c6ad10ce 0x1a84340869906ce)))) (q (q (q (w 0x220634e86a70d46 0x93415083f108e2 0x1a9c27d80b10d36 0xca43e08386912b) (w 0x6ec44a88c09173 0x13ec058869d101a 0x11c435086810d32 0xa84351833507e2)) (q (w 0x2c6353869b049a 0x94c0ddc579047d 0xe4c29983b10b62 0x12640938485020e) (w 0x1d9425d84550922 0x16f430685cf0be6 0x22c41c384270b76 0x203616683cf09ee))) (q (q (w 0xd9c34f829706b9 0x1a0434c880d06ca 0x93415086a30d42 0x2c435586a70d36) (w 0x1a641b3880c912b 0x1aac15086a10d02 0x5442f648c38d46 0x1794304842b0c16)) (q (w 0x124430784b511ae 0xe4c1cd84850b82 0x11c435086810d32 0x1a8c1e784f707e2) (w 0x1382215c6a7059a 0x18742d9838706ca 0xec43b985c70922 0xb3435183cf09ee))))) (q (q (q (q (w 0xd9441445e58d4e 0x16cc30383870eca 0xd2c45d45ed89ee 0x20a6058869b0c13) (w 0x10ae12a842b0bc9 0x1aac15086a3066a 0x225441486ad0d3a 0x20a6058869b049a)) (q (w 0x12d22f6c5ed0d59 0x10ac35648958ebe 0x1a9c15086a31186 0x20a41c1869d0d56) (w 0xcd434d824d0162 0x17b426883868857 0x1dcc2e3861d0b66 0x95416683b10ef2))) (q (q (w 0x1a7c14b840f0726 0x13b41c1869d0856 0x1aac27b83cf1052 0x1a8c19a86a70162) (w 0xf82058c69b049a 0x4961d883b7024a 0x138a215c8f90161 0x127c24485ed834e)) (q (w 0x230e1c1842a9053 0x8fc1e684010af1 0xb1c16582e108ce 0x16842e58387064a) (w 0x188430e860b0b66 0x74a11fc2550c36 0x6f42428695097e 0xca41c98109012e)))) (q (q (q (w 0x173c2ce83b1076a 0x16ec2d985bd0c3a 0x22bc1c341bd879a 0x100612a8467037a) (w 0xe1c0de834510b1 0x8fc2758401058e 0x11c435086810d32 0x13d421d82a107e2)) (q (w 0x93441486ad06ce 0x1a7412a83350d36 0x6f605886a31186 0x6c17682e110f5) (w 0xedc15f832507a6 0x173c2c5859d0762 0x16ec2d985bd0c3a 0x95427c83871172))) (q (q (w 0xe0c34e88cb0037 0xb1c157840f0726 0x10ac0de86ab10aa 0xcd435086810d32) (w 0x10ec34d824d0d46 0xe0427740b18162 0xe3a11fc43b037b 0xe0421542af8fbe)) (q (w 0x22ea058c0b10d3e 0x1d1a215c69b067e 0x16cc143861d0b16 0x1ab41b383870c2a) (w 0x954166831710ce 0x10ec35388e910ba 0x11c435086810d32 0x1284351833507e2)))))))) (q (q (q (q (q (q (q (w 0x162e2de85ae8af3 0x10ac34e857909dd 0xc5c1ae442b8162 0x15e621d840b10ba) (w 0x13ba2cec0df06c5 0x1214215869f0af2 0xe0c215c0b10942 0xa1c44387468af3)) (q (w 0x1a9c4408255059a 0xd9c34e86a308e2 0x119c16383868b43 0x16cc2e583b1079a) (w 0x186c310861d0c16 0x13b416c84008b5f 0xe4c12a85af09d6 0xd9c35184ed090a))) (q (q (w 0x16be45583868803 0xcd41f884010b41 0x10ac05884a10496 0x1ab2200c5790d3a) (w 0xcd420085798bda 0x100605884a10912 0x128424484f50af1 0x128420088c08943)) (q (w 0x100605883350856 0x10ae1b384250c29 0x234c21588f90d4d 0x1a0434c88bb0d3a) (w 0xfc4238869b0d42 0x129435683190d46 0x10ec42a44a18162 0x1d1c3b487648af3)))) (q (q (q (w 0x215416388ac8b43 0x9542d086a70876 0xd7414288bb0d3a 0xcd434d84a10d3e) (w 0x124435184010d56 0x1286058831d0632 0x20342d0c4251161 0xb341e7869f06ce)) (q (w 0x10ec20586a706ba 0x13bc35086810d32 0x121435184010d56 0x2c418b84e10d5a) (w 0x1de22ddc3350942 0x1a8434086990856 0x10ae34e82550d56 0x10aa2e5c2150d2d))) (q (q (w 0x10ae35186a708e2 0x10ac2e7c5e50d59 0x12141c986ab07e2 0x1a8c34e82550876) (w 0xd741b288a08857 0x18742d9842b0d3e 0xf3c12a83b10b8e 0x102c45d86a70d3a)) (q (w 0x1a8c19a869b0876 0x12141c984010d56 0x10ae27785bb0942 0x1044207804b0539) (w 0xe4c457801a8943 0x1a8434086990942 0x16ee1b3834d0d36 0xf3c40682cd0b41))))) (q (q (q (q (w 0x1de426887728b43 0x1a9c2e782550b42 0x13e435086810d32 0x1a8c12a84850726) (w 0xd9c27086ac89a3 0x1a0434c801b06ca 0x215416388c10d42 0x13b435586a309a2)) (q (w 0x10ac24283930d3a 0xcd420086ab09f2 0x1ab412585ba8037 0x13b435188c1094a) (w 0x13e4215869d0036 0x100419a80b10d56 0x2c61b286248037 0x13e421583830035))) (q (q (w 0x6e47684010d56 0xeca200c3e308cd 0x19c07d442b8212 0x16860f284c889a3) (w 0xc0a1d0c2350741 0x8bc13343038466 0x98e117826284cf 0xa72183c233060d)) (q (w 0x8cc180429d8462 0xc1611983048603 0xa7a132c22f04c9 0xdfc423429f8462) (w 0x171e117886a8b77 0x1d9209cc0ff0271 0xeac24e45cf89ee 0x96e113825a893b)))) (q (q (q (w 0xf7a14ac2290529 0xe9c1f043df874e 0x126e1d5849a87c3 0x442080c101031d) (w 0x8ac17a411181fa 0xbce11582f2831f 0x44a09bc0ff026d 0x40c1cc40fd81fa)) (q (w 0xbd608183968227 0x207a1cbc1030735 0x18c42f439989f2 0x179627d878a8737) (w 0x222a30dc8390e11 0x13e41c8462189f6 0x4d607f81348723 0x22423b2c22910f5))) (q (q (w 0x13ec45847698456 0x1de627c88988ee7 0x1a283c507000d 0x140400345098a12) (w 0x140e28180068a03 0xfa003c505000d 0x14b4083403f8a2e 0x145e29781068a0b)) (q (w 0x41a296c531020d 0x15bc10d41078a66 0x14c62b6821a8a5f 0x86a299c5710435) (w 0x1604139421b8ad6 0x15b62bf82728ad7 0xab2139c58304e5 0x161c156456f8b12)))))) (q (q (q (q (q (w 0x15c62cc830e855b 0x13aa187c59b061d 0x185c29344eb8c4e 0xab630b82ac8a4f) (w 0x15b22b8c6170ae1 0x182c187456d8c16 0x15ae2f8856a861f 0xfa2b7c5f10add)) (q (w 0x16f4294403f8c3a 0x147e2ba851e8a53 0x14aa290c5750a41 0x183c2e0452b8aea) (w 0x14de30785368aeb 0x86a29dc60f0a75 0x1844280421b8c1e 0x145e30885168a03))) (q (q (w 0x14b2281c6050a05 0x17a4003452d8c0a 0x141e2d88506800f 0x15020ddc5b10375) (w 0x15cc28445418ae6 0x44e11681128a13 0xe5a17ac22d05e9 0xe940894397845a)) (q (w 0xbd61d282f48227 0xe7a1cbc3a5072d 0x8d400a439f846a 0xe6e221839a8ae7) (w 0x522bfc6e70029 0x1bbc00a45818de6 0x161e33780148b07 0x522c4c6f70029)))) (q (q (q (w 0x18dc00a45998dd6 0x87610e87508b37 0xe3a2d8c2191109 0x13d446645bd89f2) (w 0x17a62d5858c8b83 0x1214181808d090d 0x181614788768be3 0xf561e983d50f59)) (q (w 0x51a25fc4bf0449 0x51c101460b808e 0x114a307c00f0116 0x141c2a946118ef6) (w 0x185e14c83608aa7 0x187625c87b9064d 0x189e2438315091d 0x1a9c31bc43d09dd))) (q (q (w 0x1bce21b84668dcf 0x17123a8c393091d 0x10c0a3477b8a12 0x62416f84888f17) (w 0x207e00580e0901b 0x7423a8c2df0ea1 0x139a414c19f014e 0x106c3084839841e)) (q (w 0x211e16f83268c23 0x96602e82590585 0xc9a42fc2f10ec9 0x1872433c3510b3e) (w 0xa3c1a7461d8142 0x21de18a84e490d7 0x5243dc0a1064d 0x76c30e4881803e))))) (q (q (q (q (w 0x22160dd85d68c3b 0x1a8a3bdc77b05e9 0x36c1b0488791fe 0x1eb2448c2851117) (w 0x113a44cc427084a 0xbac34e48ab8836 0x230e1f188d09163 0x7fa465c1b109cd)) (q (w 0x8e417948cd8312 0x234e158840e85e7 0x96a46ac79d071d 0xe0c27748d78032) (w 0x236246ec43d11b3 0xb7c1a748e18876 0x103c142834e91cb 0x6c1ce844105be))) (q (q (w 0x219618b886491d3 0xcda475c41b09a9 0x23de1a7824f05be 0xf941e049018e8e) (w 0x1282481c25d087a 0x9d42334905848e 0x9f4234490784f2 0x235c15f490988d6)) (q (w 0xaf41d848d78582 0x1d6e220875a9217 0x11041ce890511d1 0x103a474c34d0d36) (w 0xbdc2424905873a 0x129c243490d894a 0xaa415182be921f 0x44608883b68547)))) (q (q (q (w 0xafc01d80170a11 0x1e40c740178586 0x165a488c3250652 0xca403c818f002e) (w 0xb343b84913864a 0x10bc14b840e922b 0x24661bf84ee922f 0xb0c15f803b0529)) (q (w 0x1e74457838e8077 0xb341c742958f0a 0x1e5621d87949237 0x13622ecc50b0bb1) (w 0x124c47548cf919e 0xcd4123843891d7 0xf0a19ac441120a 0x80248ec3cb04f2))) (q (q (w 0x23ec1c5491f841e 0x241415884a091f7 0x69c10044a1873a 0xcda490c203120b) (w 0x9fc3ca4907920e 0x10b4483879584f6 0x22c18249078876 0xa14472492386c2)) (q (w 0x11ba472c33511da 0x23430748ed8832 0x249612a83288c1f 0x113a493c60b03fd) (w 0x1bca164c2c9084a 0x1bce123843d07ca 0x22c494c29f06c1 0x24ae43f8305001e))))))) (q (q (q (q (q (q (w 0x23fa496c19d039d 0x1244263492f8702 0x221644283de9263 0x136a499c1e50449) (w 0x8241c687998f32 0x9c08e493586e2 0x74a08ec3c30782 0x46c49bc1d5034a)) (q (w 0xcfc12649398156 0x9dc468433f8682 0xad43a6493b8782 0xf9c42c474d862e) (w 0x248e491835c927b 0x24fe25681e3098d 0xe824a0c4ad1081 0x9f442c49438882))) (q (q (w 0x141429d8136928b 0x25261e683c0928f 0x1a524a5c38311fd 0x217a4a6c64d0142) (w 0xbac479485f85ca 0x6a3fec7fd129f 0x110413b893b065e 0x254634d875b073a)) (q (w 0x1dce166841b0ee5 0x2402379c27b0de5 0x132a480c7db0b52 0x1e742f0495383ca) (w 0x235646a85f292ab 0x22aa4abc2b50499 0x66424448ab859a 0x79c26349598946)))) (q (q (q (w 0x25760ce88ee92b7 0x13224afc42f0499 0xf8c08f4961895e 0x12ae255824c92c7) (w 0x114a4b2c2d70719 0x21941a1496786f6 0x13624b4c42d0f2a 0x1d7c1c5496b8926)) (q (w 0x25b612483768ebf 0x139223ac4750381 0xac4427496f8426 0x211e04b884692e3) (w 0x10b43ca88650499 0x91c12583428f2b 0x219646a844e8687 0xe3a46ac311060d))) (q (q (w 0xb4c1ec8895912a 0x25ce01580ba85a7 0x11524bac4331065 0xb5c2f2897786f6) (w 0x25ee175832692f3 0x18724bec2eb0649 0x25fe249861d85d6 0x13220f7c7a303dd)) (q (w 0x12b427247a3895a 0xae427149818426 0x9fc25e824d0426 0x256a4c1c3170d36) (w 0x26044c1846709ba 0x13ec35384f90d56 0x12aa26ec4f50d5a 0x84c27384e50866))))) (q (q (q (q (w 0x1332255c69b07ce 0x138a4c0c1e7095a 0x8924c1c213095a 0x84c4c1846303ce) (w 0x13e435584dd1302 0x13d435684fb0d4e 0x2606109822489bb 0x9340f38319098d)) (q (w 0x1d3425588330866 0x13e4355869b04f6 0x13d435684fb0d4e 0xc74126474d89ba) (w 0x12ac10982b509c6 0x9f634d827d08c2 0x79c26684df0449 0x1d3413e898308ca))) (q (q (w 0x1a9c27c86ab09ba 0x9f627a86ad09f6 0x117410984bf09c5 0x12b4263445788ae) (w 0x1ab413e845703ce 0x13ec27a86ab0d4e 0x129c272427d89f2 0x118625384e288af)) (q (w 0xa52232c5930bc1 0x12f4233427d84fa 0x89214ac43309c2 0xfaa233c20502f6) (w 0x143c45586a50882 0x13a4166838f0b72 0x13bc13f83cd0d4e 0x1e641c544ab84fa)))) (q (q (q (w 0x12ac35644bf86e2 0xe0c458889c8957 0x8342748697019a 0x5ec112866706e2) (w 0xe3c2dc850f08aa 0x9f41e684e9059a 0x137630a869c899b 0x6c474832d0d46)) (q (w 0x1a6435084cd0d52 0x16cc2d4827f0d02 0x106445586a50592 0x143c3338371089e) (w 0x13a4166838f0b72 0x230413e84c3079a 0xb2635686a70956 0xb26164827f07dd))) (q (q (w 0x12ae16b89670bc9 0x1362261c1870449 0x16d41b887c31262 0x9f4274838f0cce) (w 0x6c426344cd840a 0x1ab416684cc89bf 0xdc446744cd8d4e 0x9f4274866709c3)) (q (w 0x13342614615840a 0xa4c28344cd8592 0x2fc4568091013a 0x13a4138826d0182) (w 0xa2402a82ac8527 0x1332149c2930af6 0x137434f44cd83ce 0x254435183810706)))))) (q (q (q (q (q (w 0x1d542e7888689bb 0x199c1b8838b0b6e 0xe3a3a6c27d09d2 0xb341e7879992ee) (w 0x124c35489510d46 0x1d3613e84e90e9a 0x9f427484ab0c5d 0x1d34352488782f6)) (q (w 0x8940bd88870836 0xe5c1d848b18d56 0x226428582530b8a 0x112c35184bb024e) (w 0x1a64350874d12a2 0x1aa413e84e90d02 0x136c20d86a5084e 0x16dc3a787c30eaa))) (q (q (w 0xdc41c585b30b6a 0x185433384930932 0x9f427488b1040a 0x6dc08043b18d56) (w 0xbd423b847905d2 0x142c28285c50aa2 0x8241ed82e99132 0x136425a85cf0972)) (q (w 0x16dc2fc87c30eaa 0xdc41c585b30b6a 0x1a8424982d30cce 0x9f427486810d32) (w 0x18ba169c4270836 0x1a8c1e7845505ae 0xe2c2dc850f12a2 0xb4c354866706e2)))) (q (q (q (w 0x5ec443841b0d4a 0x1a9c13e84e9044a 0x1d3627484e08aa3 0x106c21284dd0d49) (w 0xe2c2da87c309b6 0x199c24983710d52 0xec42a882050c2a 0x13a434086990d42)) (q (w 0xec635586a704fa 0xa361fc828d026d 0xf6424c8899113d 0x1d5425d84b907b6) (w 0x1a842dc85b70a1e 0x9f427486810d32 0x9f427488a089bb 0x136c22584ba8aa3))) (q (q (w 0x16dc3e1875509ba 0xa4c35248878b6a 0x15bc14283350a62 0x153c2bd818300aa) (w 0x82428b850b020e 0x137426d844d029e 0x126435186a91132 0xf3c1ed83d90926)) (q (w 0x1f0c3aa84bb0972 0x16e42da85b70a42 0x199c1b885510b7e 0x1aac1d881d70c9a) (w 0x1a6435082c9099a 0x1a9c13e84e90d02 0x126444c42938d5a 0xf6c1ec82e88593))))) (q (q (q (q (w 0x12d42e7820b0412 0x136447584d50972 0x16cc2fc84e90926 0x16dc3aa85b50f86) (w 0x124c16984d485d3 0x12ea169c27d09d2 0xec627483db03ba 0xa1419a828d0d49)) (q (w 0xa360c180550ade 0x18bc16b885b08a9 0x13a41c585b90a1e 0xcd613e822502f6) (w 0x1a8c47f88e51181 0x1aac16983cf0d52 0x115420d86a5066a 0x5ec31782d70956))) (q (q (w 0x16cc2d486a7044a 0x16d43e185b90a1e 0xa4c13e84e90716 0x94c35143358d5a) (w 0x3341a843db91fe 0xf6c1c0869f099b 0x15ac16f81db0436 0xf64017801b0976)) (q (w 0xb5c164850504d2 0x1aa4326862f0762 0x1a9426486ab05a6 0x199c248841b084e) (w 0xcd4102861509b6 0x16dc2d487c30eaa 0xe2c2d985b90b6a 0x13a434086990d42)))) (q (q (q (w 0x1ab414986a704fa 0x221a149c6ad11be 0xa32169c27d09d2 0x15ec2a7853b0226) (w 0x145c28286a30b8a 0xf6422684990a16 0x1aa4094844b079e 0x82417484bb0972)) (q (w 0x199c2ed8755029e 0x16cc2dc85b709ba 0x1a64350838b05a6 0x1a9c13e84e90d02) (w 0x79c35581d70d5a 0x53e35688df0526 0xa3601180870029 0x19a149c13b0401))) (q (q (w 0x4f410142d382aa 0xf6e10484da866b 0xe32226c28f06a5 0x5041014499859e) (w 0x14c606d836289bb 0x18c229dc49308ed 0xda444e4551859e 0xc6418884848ad7)) (q (w 0x216e09e82008c2b 0xc0a443c39d0c29 0xbac3f0489f8622 0x5240bc47e192fa) (w 0x230614783fc9163 0x1da246fc7b71015 0x1e841a748e580b6 0x167c19248e98716))))))))) (q (q (q (q (q (q (q (q (w 0xacc14e435586aa 0xb024a8c4170822 0x9241a447dd8fba 0x15b42db4347868e) (w 0x7fa1a4c02f071e 0x9fc12649778342 0x66425184869307 0x1adc0d485b0930b)) (q (w 0xb04107828f09c6 0x1af420d805f0d8a 0x11541e786bb0882 0x12ac3ed850f0832) (w 0xb5c0be85b30b72 0x85c35786c30bca 0x83c2d849878c62 0x11f424981890d8a))) (q (q (w 0xb7c360839508ee 0x1adc06d83630b76 0x954142828f0d6a 0x1f6c2fc82c30582) (w 0xb3c02f838f0b66 0x10ec21e86bd0d76 0x1b0c31889870d7e 0x16c610b86af09da)) (q (w 0x261e100808903f9 0x210a4c4c7bf06bd 0x114a3ebc2d70fae 0xa3419d498b8832) (w 0x15340af428d866e 0x263e0428014931b 0xd8c1b0831312ad 0xce413b826492af)))) (q (q (q (w 0xbec2474991867a 0x265617d88a49327 0x74a4cbc13b1241 0x2a43d34999822e) (w 0x206c0f5499b815a 0x97612e824c9037 0x212208fc11f126d 0xae41bb499d8952)) (q (w 0x18ca4cfc4e509c6 0x205423d49a182fa 0x26962a6815a9347 0x204a4d3c1a909c5) (w 0xcea1d2c22d074a 0x58213cc27f04f2 0x7c49b49a980be 0x206c0b1411f823e))) (q (q (w 0x7fc20189a69037 0x21c07d44038402 0x29c3cd408781aa 0xc4c1b049ab8156) (w 0x2ca4d6c59d060a 0x138a4d7c009001e 0x2ac4c749b1886a 0xc124c7c1d3039e)) (q (w 0xbe44c449b38626 0x21dc4c442f9849a 0x21de40c824906e6 0x257a449c2c71125) (w 0x14c409495f9006 0x244075405180a2 0xe5423c49b5818e 0x6944c184c6936f))))) (q (q (q (q (w 0x17b621885ec9307 0x12142f682331305 0x22cc30a849f090e 0x105a2f6c49f090e) (w 0x17c24dcc4110566 0xb0a4ddc32d0702 0x15240b149bd84aa 0x26fe13f83ea8a93)) (q (w 0x219627d82cd10c9 0x19e23dec10f0f79 0x22d24e0c73b1192 0x246a45ac487137e) (w 0xdc41c549c389f6 0x12144dd88fe938b 0x260a45ac8b50c2a 0x10ec19685f1122e))) (q (q (w 0x8cc30a88b511f2 0x113a196c487090a 0xb3416048b589e6 0x26ee06d82009307) (w 0xcb6243832d1165 0xd4a41dc83b09d5 0x22ce2748369116e 0x4de09b85070a7d)) (q (w 0x1eaa29fc0db0405 0x1ada4e3c7bb042a 0x172a4e4c6cd042a 0x111409045cb8432) (w 0xb024e5c17502e2 0x27361a985e98bd2 0x22024e7c79d0bf9 0x1060ba81730082)))) (q (q (q (w 0x802440c2eb1139 0x261c02049d181ae 0x6b424349d38402 0x275e21f817293ab) (w 0x11a423682b7086d 0xa3c16788b293b3 0x12e24eec0cd13b7 0xb3c444475f8ebe)) (q (w 0x2786046836293bf 0x13a4167828f1111 0x279648e826293c7 0x12224f3c1ab03f9) (w 0x1644f149e98116 0x27b6189830293d7 0x27be1b18853053d 0x51c15c843f0869))) (q (q (w 0x12624f8c4e509c6 0xda44f144998f3a 0xabe16782ae93e7 0x27d635e89e30c61) (w 0x279a4fbc44309dd 0xda433f49e7834a 0x276c36649f986ce 0x27ee36986330cd6)) (q (w 0x27f606180d701b2 0x30c06980d513f5 0x1eac4ed87ca93f7 0x27ec2cd85990b0e) (w 0x11523e5c0c313fa 0x13a448d44a98952 0x13a40be84aa93f7 0x27fe430848693fb)))))) (q (q (q (q (q (w 0x199c500c4e90ad5 0x45c4c84a038d3e 0x1a92502c0af0706 0x1a7c333862f13b6) (w 0x28261688778940f 0xaba505c27907d9 0x111427742af89d2 0x1a8c50486a6941b)) (q (w 0x271a507c6ab0c5e 0x18ca508c06500c6 0x27d410a86d313c6 0x284e1b4866a93eb) (w 0xb0250ac16f09dd 0x282435f4a178fb6 0x2364222843f0d76 0x1b0c10b86950c62))) (q (q (w 0x75c0f0821503ce 0x286e04e88109433 0x44e28585c50225 0xb0250ec28f057d) (w 0xbfc4c84a1f851e 0x1b4450486d49443 0x75c46c8445087e 0x1abc2e581e70db2)) (q (w 0x286431981e11432 0x194031859a9433 0x4ec11189ca9447 0x286405680af0b36) (w 0xb3445949cb9446 0x13bc21f828f0c82 0x4f4512c63f0706 0x36c31d862b0186)))) (q (q (q (w 0x5d42218a24944f 0x88c31d862b144e 0x272c07d80db0186 0x272e50c8a230706) (w 0xa3c1c5895507f9 0x8024aac4e906d2 0x2a407d821f142a 0x28641c189cb01a6)) (q (w 0x2b403280fa9397 0x27ba513c383144b 0x2064513801505fa 0x4f409d838301b6) (w 0x2a450a80fa9453 0x286409d8a27002a 0x28243974a278706 0xe42515c7250e66))) (q (q (w 0xdc41c84a2d8926 0x10fc2354a2f859e 0x20e437d841b0dde 0x16cc2ed83fb0832) (w 0xddc1678369071a 0x904274822305b2 0xa3c3378243048a 0x2bc3fa466f8dc6)) (q (w 0x289c33786ea8dc7 0x28a409e812d1396 0xa0401946eb9432 0x22b2019c33b0052) (w 0x1c5a513c4e9051e 0x1c3c38981e71412 0xb3c5134a3183ae 0x289c0f38a2a944f))))) (q (q (q (q (w 0x5b4019824f1462 0x75c2778445087e 0xb3c1c74033827a 0x272c1c18032944f) (w 0x1662019ca191452 0x34c01980150cde 0x272c37580f101de 0x28a409e813b025a)) (q (w 0x110c4a840339432 0xcc4f38a188cdf 0x1bae22083c88067 0x3ea268c0a909a1) (w 0x861c180ad0042 0x254634f82190d6d 0x1eea4e5c2190b61 0x13ba3f9c7f30432))) (q (q (w 0x16c627482190b62 0x203a4e5c4e91395 0x28640f087f301ae 0x34c2684a2b8066) (w 0x28641c18a2b001e 0x21ac4a844d18066 0x121c16f82fb033a 0x10ec352839f090a)) (q (w 0x124c354863709de 0x16a43aa84b90922 0xdc41c585b30b6e 0x199c35686ab029e) (w 0x28641c181d709d2 0x1c62435c1e70066 0x27e64fc867306e2 0x79c43581e10b61)))) (q (q (q (w 0x124c39845b18706 0x191c249864290d7 0x1d7e274875e9457 0x30c1008403028d) (w 0xdda501c2df1406 0x139447182b9062e 0x1d7c2488a0309c6 0x272c33386ab06d2)) (q (w 0x75c27781e112a2 0x87c0f380330706 0x28642d884d10012 0x100c0d489f09397) (w 0x36c4dd81ff09de 0x134400485b11396 0x134650c8383043e 0x1fca2d8c45b09c5))) (q (q (w 0xe7a371c3830dc6 0x25fa3f9c43b087a 0x864353497f89d2 0x86434e49cb8d7e) (w 0x127c27149f18d6a 0x286612a888e9407 0x21c23aec75d12f5 0x36c40748718c6e)) (q (w 0x28ce1ca86ba9463 0x115251ac4e911f5 0x1f6c2f982c304da 0xbc038851b0a3a) (w 0x18c228dc2d109d2 0x1da251bc62f0432 0x10d251cc291050e 0x138c09e84358572))))))) (q (q (q (q (q (q (w 0x4f43374a3b89ca 0x1dfe221877e8cdf 0x25da51ec13d082d 0x10d427249e993d2) (w 0xd5c4f6443589c6 0xad43df837686af 0x26fc26449ed863a 0xb72520c4c7147f)) (q (w 0x49216dc2db048e 0xf3c228412584aa 0x290e107822485bb 0x20b621688cb1059) (w 0x139a41ec43d1079 0xfb2465c4e313da 0x27b6235846f087a 0x12b4522c21109c5))) (q (q (w 0x182e305880e948f 0xfe2524c42d09c5 0x9dc3ad4a4b8266 0xb43d64a4d84fe) (w 0x13e43a04a4f805e 0x7940e74a5189ea 0xe543bb862294a7 0x295621f84ee8eef)) (q (w 0x133252bc2550769 0x19f41b482d7116e 0x3cc27748b789d2 0x296e147873494b3) (w 0x1e6a52ec1a9039d 0x7943844a5f8fea 0x297c08a81d30066 0x3bc07980d501b2)))) (q (q (q (w 0x10e02181728067 0x5da132c2650675 0xc644af40438086 0x257e26589d9098e) (w 0x7fa3fcc0630ff1 0xa4a0cbc0d3032e 0x5941004a5f81ae 0x19bc3e54a61844a)) (q (w 0x15cc5308a6381b6 0x7a4106819714be 0x29860f48a62832f 0x298e19482550fd9) (w 0x3ec11084ed0ff1 0x203a52fc0d714be 0x15cc5304a6581e6 0x65c53280fb01a6))) (q (q (w 0xd7c4fc419794be 0x9444424a5f86ca 0x1afa442c3a7044e 0x12c41264a61859a) (w 0x91c125834494cf 0xe8e11a83a294d3 0x1d0a430c23510c1 0x10ec48b474386fe)) (q (w 0x100621e8400922f 0x1e424d5c0af1355 0x8c44b847918706 0x2126279884892e3) (w 0x25aa043c381010d 0x13cc421496b89e2 0xe9608183a49087 0x21fa535c4fb1141))))) (q (q (q (q (w 0x13ec455487f8f66 0x255e40c89569157 0x221209bc0ff026d 0x13c4439488584aa) (w 0x1dae27d876a90e7 0x12aa44cc3a91131 0x13d42704a6d89f6 0xb261d482c889c3)) (q (w 0x1f5a16ac2d50691 0xe9c1ea434989f6 0xf56279899c8753 0x12aa3ebc4f91129) (w 0x1ecc49544ab89f2 0x1044025829c912b 0x6844f4492b881e 0x23ae27b88ea93d3))) (q (q (w 0x24d2250c4410941 0x249435d493589ea 0x17c1614a6f888a 0x154a538c255059e) (w 0x1dc04f8101007a 0x25ec23e8351069e 0xe3a01ec39505d6 0x5240b8407789d2)) (q (w 0x4062d98076813f 0x13ba2a9c2eb1401 0xb843b24a6f94de 0x17412b82c294e7) (w 0x1aec1eb811094eb 0xe5c1e6875b14ef 0x14e42e182630ada 0x141c134802f04a2)))) (q (q (q (w 0xa443608a730a02 0x1af444e835305d6 0x13a44ee8369019a 0x1ae434186b1042e) (w 0x19a4327874f0b52 0x29d419080770b6e 0x4043ed82150c62 0x20822e1c0750016)) (q (w 0x13a4157888f00b2 0x29ce22281bc9043 0x85410b86950d76 0xe0406a882104aa) (w 0x85431885c31392 0x23fc45845c383d2 0x11144e388b18232 0x95407d86bb01b2))) (q (q (w 0x1edc1938325012e 0x1a542e18a110202 0x7a41c08215042e 0x1a5422288b094f3) (w 0x7a41c08215042e 0x60421686be9163 0xe842828073081e 0x11c410380b50d8a)) (q (w 0x63c07680e9126a 0x8ec15182a5054e 0x1a541f884430076 0x18c432786b9042e) (w 0x16fc295851f0cd2 0xafc142834d00ee 0x1f6c00b85970b0a 0x85435886830202)))))) (q (q (q (q (q (w 0x48c09583b4816b 0x14c03485050182 0x1f1c1b6809301d2 0x13f405a86bd0512) (w 0xabc44782bf00b6 0x271c45886bb04aa 0x1ac427480c301b2 0x193c3a786b90d06)) (q (w 0x16fc29585210cd2 0x1f6c3188a7500ee 0x7a42e18a110202 0x29e410a82170d2a) (w 0x26bc45886ba80a7 0x208407d82550166 0x2844318832100a6 0x85410b86950b86))) (q (q (w 0x29ba029c1e90702 0x1a541c080530136 0x193c08087b7042e 0x28e41a94053842a) (w 0xda4066889d00d3 0x1a0c27480530d6e 0x29d433485a90d72 0x4043ed82150c62)) (q (w 0xe7445e826280a7 0xe5c2218a770eb6 0x27744be86bd0d82 0x1d3c3db82170d2a) (w 0xf3413483210cd2 0xbc03b85b70ada 0x140429c80170b8a 0x18c453a82af00b6)))) (q (q (q (w 0x1a0c35881010fb6 0x14c128888f0136 0x2ce10a864f09d2 0x1aec1eb83950221) (w 0x208406c89c71162 0x2724489803b0702 0x14042c285390166 0x15b402d809b002e)) (q (w 0xbc12882af111e 0x284402982370472 0x1a542748a750b86 0x1f6c34186b1042e) (w 0x193c080874f0f6e 0x1dc2db82150c62 0xadc16c403b83d2 0x10fc0c2846d08d2))) (q (q (w 0x15b41e683d10d7e 0x1b12029c26904a6 0x1ad2059c4ad0ad2 0x2d6222803b11b2) (w 0x193c01780530d76 0x1a5403b85b70c62 0x2362017c215042e 0x85c34a8053888a)) (q (w 0x54c3d64101842a 0x3a4073836d06de 0x1a52073c0c50122 0x2d610a8217016a) (w 0x1b0c26384910165 0xf3405a86bb079e 0x5ec0c286bf08aa 0x19a410b869509d2))))) (q (q (q (q (w 0x16d43e185b90a1e 0xec35a84d100ee 0x137c36140b3842a 0x2cc11283cd079e) (w 0x85401d86b509a2 0x13440598980816b 0x44610a803b0d6a 0x12441648a410d85)) (q (w 0x444362837109b2 0x2d441588650302 0x1a0c35884e90d76 0x16e428786690c62) (w 0xbc03b85b50f86 0x13440598225040a 0x85401d86b50892 0x85401d86b50202))) (q (q (w 0xbc52a86be805f 0x1a5401d86b50706 0x2202017c215042e 0xeca01dc4e9019a) (w 0x2440f40b3872a 0x8542a840b581f6 0x10fc457402f805e 0x44627484be8203)) (q (w 0x191a091c1e11301 0xb3c3154153859e 0x8de1048110831f 0x13ba11cc153031e) (w 0x48c11c423b81f2 0x85c080846b0832 0x89211cc2c7005e 0x91c21b426383c2)))) (q (q (q (w 0x64e05381928547 0x253c1db85c5072d 0x1f6c3db874f002e 0x13a41c388b90b66) (w 0xe043d880fa854f 0xb6607b84ee856f 0x27743874387887e 0xed6392863d0cea)) (q (w 0x8941ebc1a703a1 0xe1c25fc1e1086f 0x3dc25f4387805e 0x1aa4134801a897f) (w 0xa1c14882df0ed2 0xd4c44e803b14ea 0xda43ed85a9140e 0x18bc33385b3019a))) (q (q (w 0x3ec1c0838f0d3e 0x1a74350868109d2 0x6e0178791042e 0x1a6066836900d1) (w 0x3dc31788711041 0x85c1c3869d0036 0x9a601787910472 0x52401784bf11f1)) (q (w 0x26421c3c1e9008e 0x13440e887f5011a 0x10fc1c38174897f 0x71c4c0438784d2) (w 0x1aa449a848f0d5a 0xedc16f839507e6 0x1a9412a88ad064a 0x10f43f9843b0d46)))))))) (q (q (q (q (q (q (q (w 0x1d3c3db8667005e 0x8e4274838f0b66 0x15ea0e3c109042e 0xa2404d80170616) (w 0xc943b184bb07a6 0x95435588ad111e 0x1a8c35281d703ca 0x10f421d81c703a6)) (q (w 0x1f6c3db875514b2 0xe3c32685b30b6e 0x8e401784e901de 0x1a7434c86a10d02) (w 0x69c1124017842e 0x5c2688436838f 0x9a41c3802f01de 0x9a612a872c802f))) (q (q (w 0x74a144c23b002d 0x3d41eb438781ea 0xf4e0178017044a 0x1ed41948097023d) (w 0x1a7412a82c30b1e 0x10fc35183d309a2 0x5c02c8289087a 0x5e11c802f042e)) (q (w 0x290208fc2a307d9 0xe1c0bb4239822e 0x84c0a742898472 0x6c40f282890547) (w 0x24cc0178017042e 0x9544104289805e 0xf4e0d481d0870f 0x1a7c01dc3690075)))) (q (q (q (w 0x85c33386a90d3a 0xfb6167864087af 0x131c13f844507d5 0x6c42d082a3086f) (w 0x24cc01781e5042e 0xa26144802f002e 0xe2a151c23903a5 0x11c3fa453986ca)) (q (w 0x74c04481150082 0x13441c187d103a2 0xf0c48e83ee8113 0xfbe49b802e8787) (w 0x10c1f7801d09fd 0xbc22287ef02ee 0x8ee11d817689ff 0x15461b087bf0e59))) (q (q (w 0x3bc05783870e09 0x24dc1c3c2cf005e 0x1c9c276802f0c82 0x15a600b823b09fe) (w 0x9541e788df0651 0x16242bf856d89d2 0xbc04b80ab1356 0x18343ce89fa8b0b)) (q (w 0x163e27483cf0976 0x75c1f780a70b09 0x15a427f8289005e 0x74c07a809e87df) (w 0x110c01781e907de 0x13a450c409f8476 0x107e20f850487df 0x28d22c2c2cd07dd))))) (q (q (q (q (w 0xd8c1b082df06ca 0x1c222e1c701076a 0x163e2c782cd07de 0x163c0eb81c7039d) (w 0x3ec3c880970b86 0x18c0b880470096 0xa240178569013e 0x8ec22184ed09fe)) (q (w 0x1cb41e78740813f 0x8ee4de8704838f 0xfb227fc3690c75 0x15a600b83ed859a) (w 0x28143828255054d 0x334500836905be 0x1a3c08a810913ba 0xbc08b87270dda))) (q (q (w 0x12fc02c823a854f 0x1c4c1c080d501f6 0x3c03a80a7054e 0x27c08b8727022a) (w 0x1f6c3208679005e 0x13a400b838f0b66 0xe1c07d423b8ad2 0x1a3e1c087b10b1f)) (q (w 0xb7c1768a050e09 0x1c4c0668a01054e 0x45c39381150d1e 0x18c176c641005e) (w 0x19e411d85830022 0xbc04f8115002e 0xe0c25f423b8ad2 0x1eb6053800f0d1f)))) (q (q (q (w 0x1fb41c080d51041 0x1edc19287f10c7a 0x13a41c785b30e9e 0x207e24984e08feb) (w 0xa142a888718412 0x35407d80590582 0x1ca401d870f0702 0x1f6c01780a70026)) (q (w 0x954274838f0b66 0xe0441045518fea 0x9544a787170fb2 0x154439586450e7a) (w 0xb6c1338283001e 0xd1c018801707d2 0x1eb41c785b30f6e 0xbc08b823b022a))) (q (q (w 0x13a4144809f0212 0x1d441db45518ad2 0xc963958255064a 0x1c3c06680691401) (w 0x18f44ff8a75037a 0xf3c1ec84910d16 0xc9425d8763074e 0x1544414819f03ae)) (q (w 0x16a43db87db0026 0x16dc3aa85b30e9e 0xbc08b823b071e 0x13a4144809f0212) (w 0xa2c3a2419f8ad2 0x16c2f383950582 0x20a41d2850b0e0e 0x113c0eb81510592)))))) (q (q (q (q (q (w 0x94c12c83b308aa 0x173c1e787f10ef2 0x1c0438486390762 0x1a1c36e86ff0caa) (w 0x1d3c2878755033e 0x16cc2dc85b70fb6 0x13a403a87ad071e 0x45c08a81090512)) (q (w 0x8ec2b4802f013e 0x15ec15580e680eb 0x1c1c01a84950a0e 0x1e420cfc3ab0f36) (w 0xc4403183070f62 0x1f444c8833b097e 0x45c08a8383015e 0x94c12c819e8517))) (q (q (w 0x157c0c181df0516 0x41c28585170a9e 0x12ec1278151024e 0x1d243a58455089e) (w 0x1d3c28787550fe2 0x16dc1d5852b0fb6 0x1f5c2df85b30b72 0x85410b84e9071e)) (q (w 0xf3c01781150212 0x1ec422183b4824f 0x18c05787910112 0x4542bf87010022) (w 0x226017809f022e 0x60e16f88b70e2d 0x2bc4c887910066 0x1c2432280630706)))) (q (q (q (w 0xa2404481270b12 0xbc04f8117022a 0xce03a823b0ad2 0xec04b82b70e2d) (w 0x1cf4008806307de 0x45c08a872b0b12 0x9543f84127805e 0x77e2d9874f033f)) (q (w 0x1ec407d88471311 0x21c4387872d0702 0x1ca400880630076 0x16cc3db81df0afe) (w 0x45408484e9071e 0xa0c093802f022e 0xcc1908267068e 0xc4144811707d2))) (q (q (w 0x15a4017809f022a 0x1d400b82db0476 0xda403484cc8067 0xbe43df861680d3) (w 0xb2411b41278022 0x49c396820909c2 0x1a438783810f62 0x4434586e50e36)) (q (w 0xf6412882d480d3 0x18f41d88a7500d2 0x1d540cf857f0cb2 0x16dc3ed85a90e9e) (w 0x424274838f0b66 0xcc03a823b0ad2 0xfa416d83470506 0x99c0188289002e))))) (q (q (q (q (w 0x27c08a81170642 0x6541924031805e 0xe3c2d987b70e9e 0x42414484e90062) (w 0x15a4017809f022e 0xbec0c140318066 0x19141c180af1322 0x742034c02f0e12)) (q (w 0x1344093c0af032a 0xb020c1c02f0066 0x39c1cb806b07e6 0x54428583a50b8a) (w 0x1fc41d9845504a6 0x1f6c3a7850f04b2 0x16cc2dc81dd0a56 0xe3c43287790b7e))) (q (q (w 0x1b7437f86550c72 0x13a401a81830d0e 0xf3c23885690212 0x45408b803300d2) (w 0x224144802f013e 0xce11d80750062 0xcc3cd89ab0d1d 0x45c08a80750062)) (q (w 0xa2a018c02f013e 0x2bc0e887ad032a 0x1fc412782550ce2 0xe3c0eb85b30e9e) (w 0xc433e86750ef2 0xa2427485690476 0x27c08b81150212 0x9544884031805e)))) (q (q (q (w 0x53a019c7c70b2a 0x133c10b8031002e 0xfe41d88112802f 0x16cc2db85db0eaa) (w 0x1ae0f0802e80d3 0xc400b86ad1302 0x16c2834017842e 0x1d60eb89808063)) (q (w 0x1044207804b0285 0xac02e80708113 0x5c22481868057 0x39e1d183c0813f) (w 0x27e10b809f0dcd 0x3dc07c80f30035 0xf8c263401b813e 0x18bc167801a813f))) (q (q (w 0x6a4477401b842e 0x13bc22d811389c6 0x88401781e10036 0x11742774143802e) (w 0x21c43558151898e 0x23bc24881950d52 0x50c35682090e9a 0xbc0f086670036)) (q (w 0xf5a0a1c217002e 0xe0c1c081d1032a 0xbc0f0814301ee 0xf3c49f86aa8287) (w 0x16e42878455079a 0x53c31782d70bca 0x5c0bd802f09d2 0x50c353801b0d46))))))) (q (q (q (q (q (w 0x45400a401b842e 0xf4c2634143931e 0x128c11c81ce8307 0x26e421c419f832a) (w 0xf3c39e41df8822 0x27941e542158e52 0x8de287898a842f 0x8ee005800d0285)) (q (w 0x1c94133c41b14d9 0x5c0bd863d0e5a 0x6a421b85a08507 0x11240de816b039e) (w 0x1ac00b801b005e 0x1fac1f7872a8513 0x16e42878455079a 0x1c24447838f049e))) (q (q (w 0x1e4407d80970512 0xbc274806301b2 0xb3400d801702f6 0x342c442898702) (w 0x74a145c1930286 0x110c4f782ab81de 0x50c11981bd02d6 0xbc1c082890326)) (q (w 0xa2600b801b00d6 0x1e6c4d583830fa1 0xfac0c142b7801a 0xda443342c99332) (w 0xadc17582c9012e 0x67c2c08587019a 0x50c00682410f4e 0x1124017828b0326)))) (q (q (q (w 0x906144801b00d6 0x254c26383190689 0xf343cc428b815e 0xb340bd84e90516) (w 0xa2e017806b002e 0x1bf215bca63064d 0xadc33888691166 0x73c0b2804d050a)) (q (w 0x131c13b81a90fd6 0x143c22a83cd12a6 0xe3c2d985b90f6e 0xa24166817b09d2) (w 0x67c057809700c6 0x91c02b802f0892 0x6c03582410516 0x221202bc0ef002e))) (q (q (w 0x143c40884550256 0x16fc2dc82a50a42 0x223c53680cd1166 0x22dc33e82e10bca) (w 0x191438b86610e12 0x15c34886f50e42 0xbc2748097015e 0xa2400b82cd02f6)) (q (w 0x1c2202bc241006a 0x22dc16f82eb140a 0x1c5c32281d30012 0x9040ca873d0512) (w 0xbc02b81d10036 0x6a411c419f80d6 0x15c0e981d1033e 0x112400d802f00d6))))) (q (q (q (q (w 0x19d401d870e80af 0x11541e782150e02 0x13a42de85b90a1e 0x12cc166801702f6) (w 0x13bc1c0838300ae 0x74c0e8816b032a 0x5c01781e11332 0x5ac16c403b8036)) (q (w 0x1ae01d801b002e 0x67e38384930e15 0x11542f9879d00ed 0xb3400b817b09d2) (w 0xed414c89b080ef 0x6a407785c30506 0x7842bf81cf043a 0x112427684450886))) (q (q (w 0x2bc05580a7012e 0x5c00d802f0076 0x15c03b83cf00d6 0x85a01dc03b05b2) (w 0x73c3c881950746 0xe6c0bc81e1008e 0x15e08b800900c6 0x263a035c1e10285)) (q (w 0x45c3f7805703c2 0xfba02bc01b005e 0x163c3204077859e 0x6c0c280570e4e) (w 0xe6a10ac03b002e 0x22e43978079054e 0xda416789dd113a 0xe043898679019a)))) (q (q (q (w 0x1e443828255042a 0x190401784e900c6 0x6c0c280570e4e 0x160a03cc03b002e) (w 0x7840c9806b001a 0x5c00d8185005e 0x1f82035c0790076 0x19e439b825506d2)) (q (w 0x35441487050e26 0x15c39385830f5a 0x61403581e10186 0xbc00b801b0076) (w 0x6c01781e10476 0x190416782ec80af 0x18c02381790022 0x61403580570cf2))) (q (q (w 0x15e01d80170036 0x111439384ed070d 0x15c21f803b0c82 0x88c0e9403b8036) (w 0xbc02b816b0076 0x1d8200bc01b002e 0x200200dc4e9059e 0x20e2017c20d124e)) (w 0x6744ea403b885a 0x1ae1b8875e80af 0x1cda03cc20b020d 0x10ac73b0926))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(11,516155),(13,544992733744791569),(16,118210855911559),(21,10035389090458142646279),(23,1053945129424273582),(24,122406174359331217676034054),(25,56826809269545844416150576792108335170),(29,1139543212648267963),(30,276898478962457506218146157910980544885236035007823897),(31,124824321182498850242396171),(32,71938244396500788295458962),(33,1071953480082833547),(40,2028404380540865417948601748922374),(41,15503909039),(43,1094498966815842487),(52,32245729223885093587722448002847586514528903643161),(53,4612231017758202462237),(58,16979984441),(59,463918594603008017),(60,122106119917489474559557661),(67,120410684416142),(68,8781713157805590397102),(79,1121530463808970936),(88,121504625459262),(89,13208386729564038815782),(90,8191336255710456561799),(115,8929296117045168758982),(126,10847144912192706764806),(128,132507190829102),(131,1819509227992186914),(136,563009331277561885),(137,76473265989759366946283694),(142,8781695141208057626798),(143,9298276036165035172070),(145,16980041904),(146,7302553858654636807934968194588744),(147,133605092688055),(154,264949393987743655112111964166),(155,163425616307353245215308726278),(156,10994736881380318609451),(161,7158165463547801387146),(167,138554572652590),(168,9187577559522485928113),(169,16912449617),(193,1121523862913605782),(199,663580),(201,12349530259),(203,56523739179593322934091839),(207,9298249001915302977622),(221,14942313105852063088706),(222,1949915),(227,9298276032309361516649),(239,9298240007917839073450),(247,12802319643320634392602),(266,9298249016208954138736),(269,1751934893556154414),(283,15680799886141133815856),(284,75264635363083714307678375),(287,16175161563),(300,1504258905759424519),(301,12027736550504451858438),(302,8523364152535621886146),(305,12617965744),(306,69521425955105635021537414),(307,563012083009323025),(308,1135033558256771143),(313,15938455298031663759368),(316,1049460773398061206),(318,11677450286),(326,67103352950434546278785162),(329,846779546028163211),(330,626472924403076050965243756749),(334,119860459298954),(335,128656552321162),(337,75264635363083714307678358),(341,101167352037531),(342,126034501605920164077453324),(343,38487134969870),(361,78624343506991),(365,1966289),(366,111225898316026438285582384),(372,480499473734255572127530993735287724851229),(377,12470512451469747757074),(378,194620672491619),(384,1089990970954121427),(385,981902380739747986),(386,1089988771796639890),(387,1089990970819895442),(391,15532680978203457241108),(406,1121530463943221474),(410,1058448728716075162),(415,1121515618656944322),(417,136354006221005),(419,16644776150),(420,4612194984015327363089),(426,3357699279667662995482),(427,995413179554291858),(444,16913244378),(445,3023201),(456,4464634533977390506009),(460,1693419988129865753),(463,15705358563),(464,16242229475),(465,16242262243),(466,3652653506969536118790),(468,299613227610234533880162254882),(481,9150666055327894225062),(482,8781695141208057757735),(490,4612194984015327526960),(493,114852675792881974466011165),(495,13282196222757367775272),(496,13282196226605859799080),(502,1966161),(503,463918595744194582),(512,1121528814205984976),(513,9335128990813208928410),(527,117269973957730878271848482),(533,1612380482799722594),(538,1139544862251368636),(550,1558304301117038618),(555,139104530170044),(560,139104530301116),(562,2974031),(563,12348530737),(570,767558189680284468151704805398),(588,235853834846225),(589,1675405039932162132),(590,1675407238955417684),(592,73450951463264434129682626),(596,4722875446808317394992),(597,544997684566949905),(609,131954013307054),(614,12765561280206010277917),(616,14429921343),(622,1058448728715903115),(623,136904768463032),(624,68727261855773),(629,28992077886),(638,14351864145614343323654),(639,119853008789520),(640,14499438098204019736582),(641,14647012050793696149510),(642,1747451633954258978),(643,14942159955973048975366),(644,15089733908562725388294),(645,1842027226129039394),(646,3449143),(647,3481969),(648,235853834846288),(649,3547451),(650,1860085060180271202),(653,34154847912501202261254158),(654,3514641),(655,3547409),(656,3547417),(659,3416349),(660,3514653),(661,3547421),(662,1787984030600593442),(663,1801474489457229870),(664,999919527894007995),(665,1819488887966711854),(666,1139547611231617208),(667,3186983),(668,23624130688),(669,13651153631026661310546),(671,120409074057386),(672,3350827),(673,3023151),(676,4722645731887884320782),(678,3547439),(681,4243161012352271491098),(682,3383607),(683,153521189446297461233054695446),(685,12654745688531666354198),(686,3547447),(688,3383611),(689,4722645739035850784794),(693,576510785585651738),(694,36574175471421785496813590),(695,128452353245149422426865676),(696,15385107025613780828180),(697,124804368777350),(698,3187043),(699,2028448957264014187361744988487686),(700,74962293209729256948105416),(701,15052993570294320398402),(704,1089951383434608754),(705,1080944184179867760),(706,508963388580683798),(707,80273610948636),(708,1116972981198831736),(709,3514715),(712,3481935),(713,3514703),(716,1053922586415644778),(717,80273610948624),(718,8191340772507713495179),(719,2842967),(720,136905573990583),(722,3514711),(724,3383643),(725,3416411),(727,576511335207616582),(728,9335151512113303224497),(733,1094495120404332698),(734,23623311440),(736,8389353534),(739,119311374540934),(740,34760417784597621097512998),(741,102266258841655),(742,3481959),(743,1693419988130340967),(748,1625854444015255586),(749,3383659),(750,2973999),(751,3481963),(754,23623245841),(756,190770636734478),(758,1139547611231772898),(759,3449203),(760,9003105606939157643476),(762,106664910053514),(763,3039535),(764,3383667),(770,4722848418613416312894),(772,614087780911499216736763838658),(773,1053945129558458539),(775,1053958323832209555),(776,38690238422652148112670768),(778,133605831155925),(781,1117010361103884343),(782,316949224343263281998092230681),(783,25569525822),(784,62128581591054),(785,28455206974),(786,70374918848574),(787,133605831123122),(795,16175128798),(823,8670987648018593210506),(881,7932883658303880609855),(885,1058473471284658342),(889,9298244509318174679241),(929,1094495120471548102),(931,183626025746502),(933,196819561537571),(934,563013729324072989),(935,3383655),(937,2941231),(938,3449209),(939,3088753),(940,136354006204625),(941,1094503917638443206),(942,4722884447410435317782),(943,544999332760772664),(945,576527280542187576),(946,247615514018863101733507317766),(947,27717009470),(948,2028466291749516060052333485178886),(949,7584055358),(950,576527280542040120),(951,23690477630),(952,8590590014),(953,563012083009781852),(954,131956831207505),(955,38689869460746876463071270),(956,544997684231667768),(957,262474119589653374185372729350),(958,27649900624),(959,1058448728514674830),(960,91277699689437103546294314),(961,131956025983069),(962,28723642430),(963,20871905342),(964,130857723322563),(965,128654538793103),(966,91277847263391892245962766),(967,8965991420966902775942),(969,999917328803635350),(970,9335137998014409965762),(971,9335137999664885547210),(972,576522881690370096),(974,3514721),(975,2744623),(976,2892123),(977,139104932790456),(978,3416379),(979,981864992377716826),(980,1134987379708313724),(981,837749804301860922),(983,28186771518),(984,120409543630982),(985,122060556427459),(986,3449175),(987,3383639),(988,3088727),(989,819735405792378934),(990,38689426536200734446575630),(991,1139532216458084546),(992,2892119),(993,3416445),(994,117660428451898),(995,14315123807345938333762),(996,139100771729562),(997,1053927533948952634),(998,999895334879674507),(999,999901933358727307),(1000,122060220686486),(1001,106665178521734),(1002,132503769120943),(1005,3383631),(1006,194069171617806),(1007,194069171585038),(1009,9298280537558256320614),(1010,1135004421198839854),(1011,9187528005075795230806),(1012,136351656714294),(1014,8929260079443331440723),(1017,16175194339),(1019,136354877939814),(1020,1071959527463968907),(1021,9150670558927857172656),(1022,4722884453457749270590),(1023,16644964481),(1024,12550856874),(1025,1085498366644265136),(1026,1085498367650693229),(1027,8486484158686758821927),(1028,3039601),(1029,1855553423341846584),(1030,134156726722611),(1031,12550873242),(1032,381132867843024945416319464148066944294922),(1033,247607956756593337525648572422),(1034,3416435),(1035,13651153631026661179442),(1036,122060489121946),(1037,153522700935622380045549748238),(1038,9150422825756194070571),(1039,563016481592803357),(1041,1071985919098314891),(1042,1589841045326987320),(1043,9335137999664885547178),(1045,13577380161131920097297),(1046,139104396075228),(1047,139102986404019),(1048,139100838338653),(1049,16980476124),(1050,13355929156954310008879),(1051,3416427),(1052,139104060407995),(1053,4722645739035850850346),(1054,1085497268072218825),(1055,1071952929722843185),(1056,139104597278907),(1057,14020088508102268911676),(1058,16712106200),(1060,13577366650333239574576),(1061,3449191),(1062,999917328870465671),(1063,995414828352340162),(1064,999917328870744214),(1065,999919527894032538),(1066,74962293218737005958660296),(1067,977397681063780546),(1068,16712007896),(1069,1058449279075868826),(1070,9187577558973267247304),(1071,284756435538809090376894529542),(1072,16040878255),(1073,136905573728361),(1074,7584186472),(1077,8929278042715825545322),(1078,8966117539351138853014),(1079,95667377791114),(1081,563016481592819768),(1082,8590688318),(1083,9335052420825128337562),(1084,10330721639373927006225),(1085,1540278906819895321),(1086,1099011915513651410),(1087,8634076146574324023500),(1088,4722884447410435317786),(1089,120409141239986),(1091,1094503917571219669),(1092,576511335207616526),(1093,999920078253801659),(1094,1121530463808970968),(1095,576508586428514326),(1096,999920078253678667),(1097,1085498363892015185),(1098,599233709365916789913845137612),(1099,16443203754),(1100,309519165997517732023195992098),(1101,1558314196654440474),(1102,576511335945879578),(1103,981904030141407378),(1104,193522637348956),(1105,134706483708114),(1106,16309305554),(1107,136905506963639),(1108,4722645736836559159318),(1109,1657393389933256808),(1110,70374113493062),(1113,3357667750071486357530),(1114,13577366650333306880080),(1116,4722780861869488390166),(1117,69521425955105635693035714),(1119,14832107582),(1120,1630361895557619754),(1121,616566986126441793166385938626),(1122,576517382991233046),(1123,27918336062),(1124,70377133293597),(1125,9335115465721481019580),(1126,103366643630131),(1127,576529479565541436),(1128,71939646596776410226426050),(1129,8781713157805590683853),(1130,1089990971155439762),(1131,100957333674372041076719688),(1132,1949911),(1133,4722645738485490991130),(1134,16175128791),(1136,16175161559),(1137,999917878962176135),(1138,16617195862012035563948715911055269894),(1139,15975159621249294188566),(1140,576511335945879626),(1141,114852565094406983399596124),(1142,1085495067505197165),(1143,1035929081647349934),(1144,62129655578716),(1145,188023401275474),(1146,13208413754460270772294),(1147,856721610538433526495443501127),(1148,16175161566),(1149,576511335677444118),(1150,71939609680754869359984774),(1151,15772475614),(1152,1022605575802674494876865486922),(1153,1085494518957662409),(1154,102816351076506),(1155,76473450479736795956920521),(1156,1085498367919333552),(1157,13208337187768711651403),(1158,1139544311555875029),(1159,139104530219186),(1162,8590860350),(1163,1085496717980950733),(1164,15973703895),(1165,23623368817),(1167,139100771664026),(1168,12550750362),(1169,73148203431966121018425546),(1170,188023401275414),(1171,8633923006042299809963),(1172,70730351792736861997449354),(1173,8781713157805590659276),(1174,1094477526137757862),(1175,15772475611),(1176,136904768422005),(1177,136901815623856),(1179,12282282134),(1180,15503646855),(1181,71939646596776410427867330),(1182,136905372664009),(1183,139104932921527),(1184,139104932823227),(1185,133056947904739),(1186,136903694885065),(1187,247605538978759103909925765130),(1188,1071983720075411561),(1189,15772475607),(1190,819750795531894807),(1192,981884786002575423),(1193,136904768684215),(1194,3948044634569333620765),(1195,8191340771957957787802),(1196,136905506832571),(1197,16712106216),(1198,8966153550553824026798),(1199,5111783787106347415652768666812592),(1200,136903694917816),(1201,9187564044322335940742),(1202,1585337445162647569),(1203,13023977838920902246448),(1204,9335169526511544508630),(1205,14020088512500852293692),(1206,121510666272969),(1207,16980541660),(1208,121510599155912),(1209,10330289283364003389447),(1210,139104395952333),(1211,1094478076094660755),(1212,576522881690107921),(1213,1540294300586926102),(1214,1540294300586926150),(1215,309521584070549423609587621913),(1216,16980050096),(1217,183626025746446),(1218,136905506963643),(1219,103366643761299),(1222,15975159617400802197518),(1223,873799495061913738),(1224,8486502191235264069766),(1225,1094498968963571890),(1226,133605831172311),(1227,102816082509963),(1228,1040432681274695830),(1229,981902926401323098),(1230,38690238422652148918124592),(1231,1139544860774793404),(1232,837731656990597167),(1233,1878064824006098994),(1234,15975159617400802197542),(1235,139104060145843),(1236,11142112670088899641361),(1237,100615448510550),(1238,4908892835657731691631724427624587),(1239,117659959222411),(1241,1089992620221554834),(1242,85837127803408787347546131),(1243,13651113095330943262770),(1245,120409141239978),(1247,131957033582809),(1248,1135039056083550270),(1249,2883697),(1250,193522637447197),(1252,981886985562701887),(1253,1080963977804906559),(1254,3394610781114079592462),(1255,3039585),(1256,103366643761291),(1257,71938244450550581296488618),(1258,133605830893746),(1259,1085464278964977830),(1260,9298244511517399384240),(1261,3948013093976497405969),(1263,576511334804496398),(1264,8191340768108123209875),(1265,3948017612971569192974),(1267,12550873258),(1268,1099011912359174291),(1269,5276250740824702705681),(1270,9150670557826466250928),(1271,8634076146023963771018),(1272,963870387493060671),(1273,3948013093976497332238),(1274,70729023455956942497243150),(1275,15772401839),(1276,16913219677),(1278,508966135749009425),(1280,409872650295549978),(1281,1139547611231781052),(1284,544997684231471121),(1285,9150634525731852050582),(1286,15503966383),(1287,9150666050926021115950),(1288,6863008546769201127487),(1289,102260823253050),(1290,122057536135311),(1291,227054520451086),(1293,3122240453370060352856836095339397995703648263),(1294,1504261105521393734),(1295,1504261105521393678),(1296,73450730043779953600913542),(1297,96217066496016),(1298,999917326521548935),(1299,23623368721),(1300,986406528444915883),(1301,1135040155125456912),(1302,37783396492987539472703513),(1303,37783396497470794712162321),(1304,14698373305),(1305,8486321992267675230262),(1306,414378999977336854),(1307,100067235586064),(1308,247615514129579596624601300998),(1309,76473561182700542774075563),(1310,8781708649256550097071),(1311,9187577558973468688568),(1312,1121530463741853880),(1313,139100771778736),(1314,139104597409979),(1315,139104932954299),(1316,1139544862318485692),(1317,13355929156955920621615),(1318,1094503917571219657),(1319,2028448957263792727353669141536777),(1320,16913465473),(1321,136901480038566),(1322,16175055023),(1323,1612345848116207654),(1324,1949851),(1325,1135035757280059467),(1326,134702523932838),(1327,1135029165982171229),(1328,131953609809974),(1330,14966808761),(1331,1139545409590984898),(1332,14564376781),(1333,23623245916),(1334,62129655119889),(1336,1504258906229432337),(1337,15503941807),(1338,1504250109666402311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576655,get4 s2576655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e33e836b0e2d 0x83440081650449 0x11e44048450843b 0x8ee2748395079e) (w 0x1b0a0a6c14d128d 0x27840ff42418926 0x110c4e9428381ba 0x2440284289827a)) (q (w 0x1492075c0ed01d6 0x1212068c0d1000e 0xbec471428b85f6 0xa9627489648533) (w 0x212214dc29b0b39 0x250c20a42a78a1e 0xb2614282b78826 0x74216ac19d03f9))) (q (q (w 0x8e01182d98322 0x13f2170c2d71339 0x13a41c542ed85e2 0x1f4413b884e85f3) (w 0x1d8a192c339067a 0x7421c3c4e905ae 0xe5e0cd81fb0106 0x73a08fc11f13b1)) (q (w 0x12c2dd439b822e 0x118c26343b1808e 0xa3c3ee8388876b 0xed427143d380be) (w 0x9f400b8696876b 0xfa6057834487af 0x56a1dac3b50449 0xed2209c4790bee)))) (q (q (q (w 0x131a1dac213095a 0xda41e94415893e 0x1b4c33586cd0c66 0x5c10c86ae87a7) (w 0x47621e811c886f 0xed221cc20f03f9 0x10ec41343b583ce 0x145e1f1811c897f)) (q (w 0x2844bd87c10711 0x149627c86248713 0x1e9a2a7c4f910e9 0x1dc22a8c58706d2) (w 0x5c3b8455f89f2 0x15fe50f86bc8ad3 0x163e0af879f0581 0xf4a2cac9a509d5))) (q (q (w 0xd7a1e9c633059e 0xdfc17d8853064a 0x16760328178864b 0x50a2e1c199121d) (w 0x3dc0e845e7814e 0x7fa30bc1a90bef 0xb44308468781e6 0x7bc1a9461189e6)) (q (w 0x1a2e09e89d283df 0x9d61e0827511a1 0x11da347c19f096d 0x6440e7447785be) (w 0x1a9e2ef83f88d2f 0x96a373c9cf08f1 0x19c212dc5090afa 0x814421871b86e2))))) (q (q (q (q (w 0x1d161e688048e53 0x1d2624786270605 0x1d461b882cf0c49 0x1d8626d83f506a5) (w 0xb5c3c8c3710c49 0x1e7e2af87088f37 0x1e6a3d6c4a31089 0x1f5e338879b89e6)) (q (w 0x1d423cfc2cf0f3d 0x5c31c867109ea 0x1e7c31c47518d96 0x69c0d287d48f3f) (w 0x1f7624f84e48fb3 0x1e7a3bcc2cd0ef1 0x29b23cfc6cb002e 0xb5c31247e18832))) (q (q (w 0x18e416b85688fd7 0x1e7c1da870509f6 0x1d4636587510e16 0xecc1db826d07c1) (w 0x1fbe1c0835e8f3f 0x1fc600b81331075 0x17b23fac93b1119 0x5f431c45ed873a)) (q (w 0x20163df84e49003 0x2026216843b08d5 0xf1e37583a3078d 0x2902375c13303d5) (w 0x6ac27148218352 0x26fc20a4827835a 0x12b451f44158a6a 0x17c1604535927e)))) (q (q (q (w 0x20ee0ca890e9053 0xff2423c05f0c71 0x73a427c8c7106e 0x20d2433c1a70356) (w 0x257c2344835851e 0xf8c0c288ee90d3 0x170435b487183ca 0x221616787708b83)) (q (w 0x1cea3bec2cf0ef9 0xb2c447488d85ae 0x63c1c748af84a2 0xdc40a9838e9163) (w 0xa92458c38b1162 0xd1245bc37105d2 0x1324263831704fe 0x17062e086c4917b))) (q (q (w 0x1dc246fc92703f9 0xfb4312491187da 0x20c641888749227 0x18ea254c2cd0951) (w 0x29c248ec64706ce 0xe9c25a49278fb6 0xf8c26543ab8756 0x8d411783c0896b)) (q (w 0x250e0cc88de926b 0x1f224a3c19111dd 0x2074399494f8322 0x14662808518903b) (w 0x1ec2818523019d 0x140e1c086b6819f 0xd42291ca710e55 0x295a4afc35310be)))))) (q (q (q (q (q (w 0x6640ff4989821e 0x267616587709317 0x269639a83670e21 0x27a4d8c4ed0111) (w 0xe7449549b98946 0x9541ca85c8937b 0x271e25184c68b93 0x2342171c2e30aed)) (q (w 0x273e27685f10492 0x1c5a4eec10f0165 0xed439949e18702 0x18ca4f2c7350e5e) (w 0x10d24fdc6d114e2 0x6c424349ff8426 0x63a502c1a7090f 0x281e3b881531192))) (q (q (w 0x286627d84f50e75 0x28fe36a81330e5d 0x1b5240dc1331035 0x1e6c31c49a19342) (w 0x269a3cdc6710e16 0xe545254a57885a 0x1392537c67514c7 0x9543934a77917a)) (q (w 0x64452b83d294f3 0x98c07b81d1030e 0x55400b81e10426 0x13fc0c74a578702) (w 0x1dbc1c5838f059e 0x1dbe52b838109ff 0x19f252bc9f910e9 0xd9c0a94a7b86e2)))) (q (q (q (w 0x23ba53ec38f0716 0x229e4538195073a 0x29fe39d83710cf1 0x1cca53dca7b0e81) (w 0x2a0632287390692 0x2a0e39c83d50e65 0x27c542c1a711dd 0x8140f284d90922)) (q (w 0x295e1c08a56950f 0x582544c05f0c75 0x1c4c31d8a8902fa 0x2a2e07b82d89513) (w 0x13c02681930f55 0x5740378285025a 0x46c167805f0582 0x74c31989fb0212))) (q (q (w 0x3dc07c80f302f6 0x1b2c0f289330237 0xeec4334a8d8706 0x1b4c13f89b107d6) (w 0x106420d85a1098e 0x1d3408886d50922 0x1f0c5468205150e 0x16d42a6851f0fb6)) (q (w 0x19ac1c585bf0b66 0x79400b81550db6 0xeee52b838113f2 0xeee1dd81e51515) (w 0xe0c365811b0449 0x27ec1ce89b08237 0x25ac20c86d707a6 0x1b2c08d820509b6))))) (q (q (q (q (w 0x16fc28f854d0706 0x16d43e185b30fb6 0x1b3436d836705f2 0x5c36c81550702) (w 0x1b4a08dc3bb14ae 0x17c4e789e3073a 0x1b2c364863313f6 0xe0400b86cd0706)) (q (w 0x124424983cd0dae 0x46c0eb84b90976 0x16cc2db87db0eaa 0x1b3436c836705f2) (w 0xeec1c080170db6 0xba438a411b94ae 0x19cc38c86890e26 0x1c22174c6e10e2e))) (q (q (w 0x2a2a1ddc6450a46 0x1dbc08d84b983c2 0x1c4c0be82668237 0x133c1b3891d134a) (w 0x22f410987dc8a47 0x10b40444689893e 0x18dc1d0876f8876 0x22f60d6828a8fbb)) (q (w 0x25ae1c58a271239 0x9963c9875904c9 0xe2c48e85231119 0x92c1a54523871e) (w 0xefe1df839e8f27 0x223636d81330e69 0xba48ec1e5128d 0x269647f802f8322)))) (q (q (q (w 0x1dd43208a2b0b9d 0xb3c50b49b18c8a 0x1d9c40549cf8b66 0x20be109882e9017) (w 0xce419e82770695 0x278e1e7880a84ef 0x1b4436a8a090c65 0x284c3664a098db2)) (q (w 0x111c206883a942f 0x171a223c20f05aa 0x254a012c0250666 0x6c4499433387c6) (w 0x1fac32245c7830e 0x11523f5c73914f6 0x254e1e782d702fa 0x18fc320841b05b9))) (q (q (w 0x8544db4a278c8e 0x21aa4dbc7370e5e 0x5f44bc486b8836 0x16cc48d89c09457) (w 0xb5c53f491b8ece 0x181c43a87711362 0x295e25989c18ece 0x2122493c9270b65)) (q (w 0x46c31b4a7f8eea 0x1f6c4fd86ca950f 0x2a2e0ca88ee93f7 0x23e2546c155150e) (w 0xdc40c74a8f8236 0x46c0a84a9182a6 0x23bc0d382250352 0x1b9c17c4a9382aa))))))) (q (q (q (q (q (q (w 0x1b641ca83710926 0x1b4c368866b0dae 0x2a4c50380170db6 0x2a340aa88ef0312) (w 0x19e2373ca87151e 0x1c4a546c62b05ae 0xdc417048439086 0x1b4c33586d502fa)) (q (w 0x281c00b86db0c66 0x1b9c547c11b11fe 0x2a32545c1551516 0x131a546c7711192) (w 0x22dc36c4a938b8e 0x5c36386cf0d0a 0x143c22a83cd1526 0xb5c0be82a50b72))) (q (q (w 0x19ac36b86d506e2 0x55400b86db0c66 0x18ac5158678952b 0x191c515873a952f) (w 0xf3454b88c91457 0x1b9c54a81551526 0xb5c2af4a939516 0x2a3432387410e76)) (q (w 0x1b9c5458a951526 0x1cec0e38a2a8abf 0x28ae00b8a088dcf 0x23e4543839f13a9) (w 0x2a324eac55f0236 0x2a3c515c6e71456 0x7940eb81c913aa 0x5c1e949d58abe)))) (q (q (q (w 0x2a2e1c585b30ece 0xdc41c589fb0b65 0x281c00b86db0cd6 0x19da549ca87151b) (w 0x1c6254ac673106a 0x2a541ed8735106a 0x16d43e185b30bb6 0x23e41cf88bc906b)) (q (w 0x1064132846e952b 0x26444b5883505ee 0x23e411189f91416 0x2a4c5438a9513aa) (w 0x99608d855f03ca 0x9942a7c54f0db1 0x13445438a9513f2 0x157c0f2811b1526))) (q (q (w 0x9945158a8f04cb 0x9962af81e503ae 0x20d24eaca87151d 0xbdc1e9875911da) (w 0x25ac010833b067a 0x2a5450589f901c2 0x2c00488f9151a 0x282400b8a068043)) (q (w 0x99405589d50042 0x7940eb811b0446 0x124c03540218abe 0x1b6c36b86d90cd6) (w 0x840eb8a07002e 0xba010c55f03ca 0x1d743d340e191f2 0x29c04b85811356))))) (q (q (q (q (w 0xbde02f864484cb 0x1edc1608327108d 0xe3c14285b30fb6 0x297c548836105be) (w 0x38401043d386ca 0xa62070c11b02aa 0x5c0f6429986fe 0x7c600b81f083db)) (q (w 0x14ca0f5c01703d5 0x5c2974533802e 0x86e00b821a8a5f 0x60a2afc0170f19) (w 0x13dc16e418383c6 0x1d6627b895285bb 0x7ba0a6c0ff0299 0x8643de41ef802e))) (q (q (w 0x1ef600b88da8f1b 0x25e23b1c4f90ec5 0x5c2b1483589f6 0x1f2e00b87ca8ac7) (w 0xf2174c70d05d1 0x5c375403d802e 0x9ee13d89448dd7 0x872254c4fb0951)) (q (w 0x207c3d4421d83c2 0x16062c085870b12 0x26b22c3c2cf0581 0x8340ff4045808a) (w 0x7840ce81d101de 0x99605582648e1b 0x46c01089a51239 0xf5431f481f82aa)))) (q (q (q (w 0x17c0ac86470c82 0x544d682850582 0x281c1f6881907a6 0x46c01080e10e1a) (w 0x25c45885b30fb6 0x820acc0a70156 0xf4e0aa811b134a 0x5041eac1910405)) (q (w 0x29c26182050b02 0x3840aa870d0156 0x8416c881f0042 0x136c43582148b03) (w 0x1c9a10aca8109b2 0x2a0a393c739136e 0x26c2435c64505ae 0xf3c39248b185ae))) (q (q (w 0x21ac458884908aa 0x7fc0bd81890e4e 0x1d5410a8205044a 0x16dc2fc850f0f86) (w 0x148c2d985b90b6a 0x56410ac6e713f2 0x1c3440f83d30b02 0x24a20acc02101c2)) (q (w 0x27bc18283130496 0x19a022c0450a47 0x3ec022800b001e 0x1c342c0821502b2) (w 0x55408d802101c2 0x130a022c3d3103e 0x11407781d103ea 0x1160aa802101c2)))))) (q (q (q (q (q (w 0x114416b841b0c7d 0x784022406788aa 0x1bc44be86dc808b 0x2bc16c40e1844e) (w 0x5642688a0682b3 0x253c010c0450042 0x18ec1b4862a808b 0x11407782d882b3)) (q (w 0x3342b5404583c2 0x19ec5378676842b 0x1c54531871087a7 0x20dc1e983690e1e) (w 0x2a2c50b8017118e 0x61c31b81130832 0x5c4fd411382aa 0xf4e1c588750b66))) (q (q (w 0x2252228c4e706ca 0x114421983d306ca 0x61c31b811310ee 0x84112811b02aa) (w 0x29b43194113808a 0x1f740c343d38daa 0x46c0aa82250226 0x20d2089c0450042)) (q (w 0x18cc0be8451879e 0x115636a86d10db2 0x1edc2d485f90079 0x1b3450b82f90b66) (w 0x1b4436b86850ca2 0x5c36986cb0d8e 0x18cc4fd877c807b 0x84109811285f3)))) (q (q (q (w 0x1ec4366411383c2 0x19ac22a85531272 0x5c36586c90dae 0x44c02289110186) (w 0x20bc1b28a8a88ab 0x1f7408980ef03a2 0x115402281550236 0x25d453341138042)) (q (w 0x22522b5c7bf09ca 0xd9427289750962 0x84c17c801710ea 0x46c3ee81130c6e) (w 0x8422a804502aa 0x61c131404583c2 0x11560aa81138426 0x1160108045076a))) (q (q (w 0x7543a4840d077d 0x7fc07780db01a6 0xb56107819d05aa 0x18d431e899d0065) (w 0x21d43b882a90c72 0xeac16787850b4a 0x164c1b4836d0776 0x1e1443a818f0c0e)) (q (w 0x5c23887710ece 0x13bc16a863705f2 0x44c01080450236 0x1a22019c02102aa) (w 0x84022803303ca 0x1c5c3ac87128067 0x82022c70f0c76 0x116c4d342d588aa))))) (q (q (q (q (w 0x784109826303a2 0xcc05782d509de 0x19fa019c11b0042 0xdac335411b819a) (w 0xadc39842d58d9a 0x25ec12a870e856f 0x1d5c2e742f98652 0x72c0fd43bb85ba)) (q (w 0x7340fc80fa877f 0x59409d816704ca 0x996155820082cf 0x4540cb80ef077d) (w 0x27ac2cc426584ca 0x18c51180650f4e 0x88c0b3839704ca 0x27e44e081b5007a))) (q (q (w 0xf6019814f04c6 0x1ce439982e10c89 0x106c36a41678e82 0x9961e986d30db6) (w 0x20640b2813b131d 0x5c13280db1376 0x89401e817b14ae 0x59a01ec033029e)) (q (w 0x8940bd803d14f6 0x11141e1403d83c2 0x53c1d1803d022e 0x1144319403d8066) (w 0x59e00b86d50da2 0xcc0a789f70079 0x18cc45b866a807b 0x1b5436786c70d0a)))) (q (q (q (w 0x295c00b86db0dae 0x106c0884265841a 0x1ce4399867d1382 0x99610282650e82) (w 0x1b5c33584930e99 0x81400b820d0db6 0x110c09e81de8557 0xaae1558a0685c3)) (q (w 0xaac36c80170fd5 0x28341d0826505c2 0xf601e8033029e 0x1aa132c20d07ad) (w 0x1a04249850503ba 0x1ae10586a90d42 0x1aa0eec1e10fa9 0x124c270827d0436))) (q (q (w 0x1aa4356864d0cce 0x77435581b503ba 0x8340eec033007a 0x47e08f87fa8557) (w 0x1b6c1cbc1110cd5 0x1fec20c8a07002e 0xf5c21f8221040a 0xf40ee82ab0066)) (q (w 0x24b201ec03d0c6e 0x53c4308057043a 0x1dd43b841dd89de 0x1b6c20d88648557) (w 0xf3c00b86d30daa 0x5c36c86d50da2 0xcc0ee83d713ee 0xf5c506891b007a)))))))) (q (q (q (q (q (q (q (w 0x77601e803303ba 0x67402b843f11dd 0x15e47c839f09de 0x15c1dfca5507ad) (w 0x18dc01e81dd0066 0x10ac0e7403d83ba 0x73e2f581890e9e 0xb620eec033029d)) (q (w 0xb6601e80af03c2 0x106c11d81cf05b9 0x1b442498395079e 0x1b6c36b86d50da6) (w 0xf3c03341cf802e 0x19e3b385eb0556 0x1cd439681c70165 0x24dc08480670e7e))) (q (q (w 0xf40c48727015e 0x212c463881502f6 0x2bc0e840678f5e 0x5ec0e78067038f) (w 0x1842033c2d9007a 0x1b643998645002e 0x5ec03387410e72 0x69c0e3406785b2)) (q (w 0x19e033803d044a 0x19a0e3c03307ad 0xb5c288406783c2 0xf20e7c61906e2) (w 0xa2a093c067024e 0x75c504423b8922 0x278a16ec2d9024e 0x49c0eb82dd002e)))) (q (q (q (w 0x1b4400b82aa85bb 0x158a155c2d905ba 0x1c4c1b580cd0ec2 0x1cbc39d8209117a) (w 0x231c2d587670c26 0xaac36a8679002e 0xb641cf803d024e 0x8ec10b412780ce)) (q (w 0x19f410483db09ae 0x5c01e87670c26 0x1ce4399841b0db2 0xe7c03381270e82) (w 0x2034266403d85b2 0x19e2b085a903da 0xf416c89f7038d 0x49e01986ac807b))) (q (q (w 0x23fc2778445005d 0x8ee17d835c842f 0x283401e8217038d 0xcc355403d807a) (w 0x124c03584e0842f 0x199c354864d0436 0x49c0da803304fa 0x15c0e3406b842e)) (q (w 0xf431b806b007a 0x251a01ec03d14aa 0x83c131405783c2 0x87407781cc80d7) (w 0x1ac11181910f92 0x1ef201ec057007a 0xf40e340578266 0x5c0b386d880d7))))) (q (q (q (q (w 0x5fc0c08504824f 0x1b5436786850c66 0x244400b821b024e 0xf40358155036a) (w 0x49e0bd8166807b 0x11320b3c3690e2d 0x3341b48a6b0f42 0xf452a806a839b)) (q (w 0x28340e389a5007b 0x20ac513406b807a 0x29fc3924217879e 0x122210bc2170e5a) (w 0x1ba444c421d863a 0xda43ae42ab8d1a 0x7fc0cd801485b3 0x35c069858285bb))) (q (q (w 0xb7c1b288fa863b 0x16221aec36306c2 0xa721b5c0d301ae 0xa4c16e429d8562) (w 0xac604589908527 0x1e1216ec3171175 0xbbc17143d3802e 0xf6e09d820285c7)) (q (w 0x37e00780df1359 0x8be119822f066d 0xace12582b31245 0x10ae06080930af5) (w 0x286a155c41b0555 0x28a410140018002 0x1d0c117825c88ab 0x144652780be84bb)))) (q (q (q (w 0x158611a82331149 0x1cea2c0c42d1255 0x1c6227bc4f709e2 0x1c622f5c735089a) (w 0x210c388411b8236 0x13c427987388c23 0xf4e3ce83d28c33 0xb3c02f89cf0719)) (q (w 0x54c41486468c77 0x152608785488d13 0x1b2615a82b90af1 0x1212373ca0d07ad) (w 0xee619b84c50772 0x1c4a242c4f70e81 0x10ec48444c5859a 0x24341bb44f7885a))) (q (q (w 0x1286250839d0572 0x19e2378c24712d9 0x1e142c584cd0ed6 0x84c4cf470d802e) (w 0x18dc1cf890d0e4b 0x1ffc489474986f2 0xd943abc0170e9b 0x1d261bc84a70e92)) (q (w 0x20723b0c3650e99 0x1df60f4876b89f2 0x1c323d0c4f90e2d 0x150c544470d8ffe) (w 0x1adc387810f008a 0x128445d82df0e1a 0x5c1b288f90de2 0xde43a489f707ae)))))) (q (q (q (q (q (w 0x23e43ff404583d2 0xe0c3a4804500d6 0x11424f8844808b 0x1284364404586f2) (w 0x1bc41a545438de2 0x19a364c045062e 0xed44ff4067819a 0x27da386c379093e)) (q (w 0xc5c39247498706 0x1b241bc849f0e4b 0x1212022c561008a 0x43c31844858c32) (w 0xe0c52a45618c7a 0x934189821c8c33 0xdc02e80ce843b 0x16a4160834f089a))) (q (q (w 0xb3c1c685b30fb6 0xb3439740cf851e 0x1b2616282c3051e 0x153a16ec31305b9) (w 0x153e3578a0d0b96 0x16cc52a88a10da9 0xd3c30285a90b96 0x153c16e860905be)) (q (w 0x1b34369828f06ca 0x11436c84f90d5e 0x153e38683830de2 0xf3c36a89a10951) (w 0xddc1eb85430daa 0x1b641b282dd13ee 0xde425086d10de2 0xb762a78383008a)))) (q (q (q (w 0x127c378872510b9 0x153c16e85ed076a 0xd2c48042dd86f2 0xa3c1c18a6b0b66) (w 0x150e10784348943 0x170a2a7c6370ec1 0x153c2e5c379073e 0x1204522454f85ba)) (q (w 0xffe20683ff0872 0x1ffc1c583ed0fbd 0xfb41c88630881b 0x103402f82f70c52) (w 0x100c077833b049e 0x100e47c820f0696 0x2434378899f0922 0x153c4fb827d07fe))) (q (q (w 0xb74277820f06ca 0x15e2206c38306f2 0x290a240c42d1196 0x120c268843902d2) (w 0x2434378834b1176 0x283452a88610a86 0xde416e84ef081a 0x1af410c86a48a9f)) (q (w 0x150c4e584a50942 0x254437885cb0c6e 0x10341bc83650a9e 0x76c355440d85ba) (w 0x100c34a8a0f0c9a 0x24344cf86f10922 0x11044fb88f907fe 0x83c1b284ef081a))))) (q (q (q (q (w 0xffe1c182dd06f2 0x217418983830771 0xae419f86f1133e 0xb741da820f148a) (w 0xb761bc83ff093e 0xee614785e9069d 0xe0c36c84f900d5 0x172a022c04505ba)) (q (w 0x11403587ff0c6e 0x111a1ffc38305ba 0x4f427788f911fe 0xffc1c1819d0872) (w 0x11616e8379008a 0xcfc15c82131405 0xb74022849f0b42 0x9141bb404586f2))) (q (q (w 0x5e2022c0450486 0x66c0e58015003a 0x1cdc1da873e803b 0x25820cec4fb09ea) (w 0x156c193424383ce 0x61413e42dd89d2 0xffe52a827c86ef 0x4820f7c0cd03dd)) (q (w 0x79c5214403803e 0x2974264440d8e16 0xe8c1e5444783c6 0x9e613c83ea8943) (w 0xfae0f18a5d013d 0x1d8a252c0d709b9 0x67439e44dd85ae 0x20c101419d89f2)))) (q (q (q (w 0x13a44ef419b8336 0x65e08c81968a9f 0x37a2adc0870609 0x104a2d0c1470096) (w 0x104e274810f0316 0x172e1f1843d1269 0xf2e1e5824f0589 0x113216ec18b05b9)) (q (w 0x10b443f45e986ca 0x16840a246058866 0x10b43c488ca828b 0xf0e27683c28b43) (w 0x231a304c5a50655 0x69c244470d9346 0xd9c1c547258362 0x1d8e14785868ec3))) (q (q (w 0x19c226fc1ab09bd 0x79c4e3478986d2 0x22c1ad889e8f4f 0x28344c589590f5a) (w 0x7f40238147041a 0x26141ce819903fe 0x11e3a8820d0ea2 0x20fa3d8c7d70c71)) (q (w 0x3dc07c84ab032e 0x27c42228a0d0c72 0x1d44385841b0f62 0x12ae38180470e12) (w 0x150c31c849109b9 0x1c243a886b50c36 0x11e22484ab008e 0x189c045835b0605))))))) (q (q (q (q (q (q (w 0x66450281ff091e 0x11c1ce88ff0117 0x100c0b940478ea2 0x8340fe417382ea) (w 0x173431143038332 0xb22201c3b306b7 0x61c52142c9825a 0x1e6c3a884490957)) (q (w 0x2c441c44dd93e2 0x13ec16b87e10ea2 0x1a744f888010c72 0x1e1e3c381be8c4f) (w 0x1a744f888010b29 0x1e6e313870b09e6 0x1ec631c805f0f19 0x1c1c26e81d710e5))) (q (q (w 0x1c2c4f88701008e 0x79c38440478c4e 0x1ad408780470f7b 0x1e6c023c4dd0d3a) (w 0x7f40c487868f37 0x13740eb89f10d6a 0x1d44313870b09e6 0x87c3cd812d008e)) (q (w 0x83c441404789ba 0xdc41b4870b0dfa 0x1e742f28638843f 0x186c3af44dd8f0a) (w 0x6a4256821f0e12 0x87e33884350922 0xdc4424837b12c9 0x5ec3e2821f0e16)))) (q (q (q (w 0x19c4381844903d2 0x1ef210fc63905ae 0x25942da87c311d6 0xdee11284fb06e2) (w 0x1c242a18491070d 0x75c1bd870b081a 0x19c43818449044a 0x1ad427d821f0c72)) (q (w 0x73c394421f8ea2 0x87c0e7c20f0e16 0x13ec26e86710c72 0x1bf210fc7030ea2) (w 0x262c06180db13b6 0x13a43388639039e 0x73e3a887070e06 0x36c37e87890c49))) (q (q (w 0x18e416b84fb1316 0x87c0e787510e0e 0x1c2c30f872885af 0x1d4427d82d7041e) (w 0x73e10f81cf0e06 0x87e42d80f313ed 0x87a16bc19702f1 0x1d4402381cf041a)) (q (w 0x73e1ac829c808f 0x10d210fc1a90869 0x225c271429d895a 0x4f425f42118422) (w 0x19c44aa86fc86f7 0xfe441b88c70702 0x1c1c380839509de 0x1c0c0238705087e))))) (q (q (q (q (w 0xf3413a846c870f 0x8940eb86390036 0x1b7c0c2843f041e 0x1dc4449880a881b) (w 0x89421f81d7081a 0x10641c3820f030a 0x8944e9812d104e 0x10fc36f8185041e)) (q (w 0x1d44023870506f6 0xed4384437b89f2 0xdee023870506f6 0xf8c21f86df0fe9) (w 0x24f446143878e12 0x1c2421f86df0982 0x103449d84b4881b 0xf8c21f86df070e))) (q (q (w 0xe1e02387050e12 0x1c1421f818508d9 0x8344e9440d808e 0x1b7c3a8846309bb) (w 0x13ce0238705087e 0x10fc36f82750819 0x1c1213ac0470e0a 0x9d2206c047030a)) (q (w 0x1d4409e841109e6 0x9d60238705087e 0x1372279c43f13b1 0x10226ec6df081a) (w 0x65c0bb404181a6 0x181c3b380f101de 0x1f540ff81d7096e 0x27641e6820d0fb2)))) (q (q (q (w 0x13c40cf8275081a 0x1c1421f8751070e 0x9d61bd870b008e 0x12cc21f813d023d) (w 0x10fc0b94387830a 0x1c143a88387030a 0x9d613a837b008e 0x79c1bdc20d0449)) (q (w 0x9d43848185070f 0x9d602387050ea2 0x11c382843f09b9 0x1d4413a83a3027a) (w 0x1f2407988fe84eb 0x1d442168a450352 0xe8402387050746 0x7f428a8612896f))) (q (q (w 0xe4c20c840709aa 0x14560ed876c89bb 0x1c240cf84f10caa 0x9d44f886b50802) (w 0x1c2c1d080470e0a 0x26ec4fc4613896e 0x1c240cf84f109ba 0x101c4f38897013e)) (q (w 0xe8438380470e0a 0x1d4425b870b0746 0x1c6c1c88654880f 0x67e163870b033e) (w 0x256c25a84af0689 0x1c241f1827b03ce 0x1ad42038613033e 0x12dc1d080470e0a)))))) (q (q (q (q (q (w 0x18920cfc751041a 0x1c0213dc2c70e36 0x27c43b84391878a 0x57a1e2c2c704ea) (w 0x4b4203c17b108e 0x11c38284bf1012 0x9d434e819f13e2 0x79c3478708895f)) (q (w 0xf34106822503ae 0x101c26ec46d096f 0x13ac2a687670c0e 0x11c3828751025a) (w 0x27c4275854d095e 0x184e1e282750d3a 0xe4225bc463096d 0xb1412781610f1a))) (q (q (w 0x12dc236817b108e 0x184c20b8411050a 0x181c2a68593095e 0x1d443b384eb0f0a) (w 0x27c402387050d6a 0x9d434e83c5033e 0xbc44dd86fc8723 0x145c0c68709102e)) (q (w 0x42c0868701026a 0x4b402f81610f1a 0x5ec2038639041a 0x1ad436e86ff0ea2) (w 0x67c38380470e0a 0x1ebc2f784eb0a9a 0x137413a869d13e2 0xf1402387050e16)))) (q (q (q (w 0xe443b386070e06 0x67e3a8827513e2 0xf16521860b13cd 0x36c1b2844d0df9) (w 0x225c48f88410186 0x67c1e28407025a 0x13ac2a687030ea2 0x27c41c887850b16)) (q (w 0x27720cfc2750d3a 0xd6e383870306b6 0x10f4380817b0f61 0x1bf4058888a8723) (w 0xfdc142828f057a 0x1d441c8846f0832 0x1c0c3bb839509da 0xd6c1e68707021e))) (q (q (w 0x1ad434e843d0e02 0x1c1421d86230bbe 0x67c13a89f1008e 0x247c124837c8163) (w 0x222c06d82b512ae 0x4b4142828f0dfa 0x18e402f85490582 0x1e142c980b1058e)) (q (w 0x10f421d87010e06 0x1ad43a8819f09da 0x1a744f880470e0a 0x13e438440b184ea) (w 0x1c1427a870b076a 0xd5a058c0b1008e 0x1f24420848913d2 0x83c0cc84a7033f))))) (q (q (q (q (w 0x9d63a880b10493 0x283215ac20d0ea1 0x4f44c5811f01e6 0x1f5421f89d303ce) (w 0x1c1436f89f1030a 0x9d43a880b1008e 0x20944e242bd856a 0x75c384867106af)) (q (w 0x9d438584f5044a 0x100a1adc2b5079a 0x2c4251832d0726 0xf3413a870b09ea) (w 0x1f9c35a810f057a 0x26121c8c04706b6 0x2c41c883c5873e 0xd6c38283e30ea2))) (q (q (w 0x1a2c1e24391808e 0xf8c1c8827d087e 0x11c38286df06b6 0xaf415a87510162) (w 0xe46087859486b7 0x1c0431b839d0115 0x7f446f812d0722 0x2c435a81550332)) (q (w 0x1c1413a870b09ea 0xaf415a8751008e 0xd6c1bb835b02f6 0xad60238705057a) (w 0x1d44058820d1285 0xe7408e42bd881a 0x7f409683910e02 0x2c435a820d0332)))) (q (q (q (w 0x1c1413a870b09ea 0x5ec15a8751008e 0xaf4206869d13e2 0x161c44886fc83fb) (w 0x18942c9836506ce 0x13b402f82cf0f0a 0x18e413d84f508da 0x1c1413a870b09ea)) (q (w 0x7f415a8751008e 0x237a13dc6b50432 0x66421d87f3090e 0xcd43fc878e8333) (w 0x10fc0ba801f0082 0xad4279813d13ae 0x1c1436f80b104ea 0x9ec34e81fd008e))) (q (q (w 0xed4362401f8ea2 0xe3c3e0897a8083 0x2c627a8790808f 0x14120fec12102f1) (w 0x6ac0e842758416 0x45414941ab8322 0x45418e81ab0dde 0x6ac0c881d48357)) (q (w 0x160c18e83da8357 0x29e0d580a70156 0x1212055c1ab0392 0x13b4222803d041e) (w 0x5e4031801c807b 0x1bbc05381cb007a 0x27440a1401d8356 0x6ac377819b003a))))))))) (q (q (q (q (q (q (q (q (w 0x4ec2fa401d8156 0x760d586ef003a 0x2ac0d586ef0bcd 0x7ec0d88238807b) (w 0x7405581ab0396 0xf409d8009063a 0x241200ec0ab0d2e 0x262201ec4a50282)) (q (w 0x76c32240a78b9a 0x28402340ab8c52 0x50e36686510dae 0x3c06e860f13dd) (w 0x5e6096858e81bb 0x28f20cdc9670719 0xc5418341ab8886 0x75627d80328393))) (q (q (w 0x8e646a81c90991 0x49a010ca510041 0x1f540d484b90736 0x9ee27188270246) (w 0x209c3ea83ed0a49 0x84c13d84e706ca 0x66e1f6819a84f7 0x66a149c75d0e25)) (q (w 0x13e42fb882f06ca 0x78409187d502f6 0x66e13d82130832 0x17dc41783651225) (w 0x1f540cd86d5002e 0x12e410984f903c2 0x19141e989648337 0x7843ea87ff0e72)))) (q (q (q (w 0x66e25c819b0db2 0x66c1b2882f0bed 0x1cf20cdc21303c2 0x16cc175849100ce) (w 0x1c2453e821509c2 0x29444f083670706 0x12e436c867d0412 0x1c9a033c19b0e82)) (q (w 0x1ebc28785ef042e 0x5940ef81270c46 0x66c03387ff02f6 0x65415182630742) (w 0x6243ec81a9034e 0x13b40e981d11332 0x1b2a093c1e10972 0x1dc400b86d50b0a))) (q (q (w 0x49e07b812682cb 0x12e4093802107ad 0x16b42c886888043 0x1cd408d828f0bd6) (w 0xcc27a86db0e32 0x12e409383d713f2 0x1c2417585c88237 0x6743fb87170e66)) (q (w 0x914468803309f2 0x267c1d186f108c6 0x6a40ca882f09c6 0x74c0e881090312) (w 0x48c1da80f70706 0xf5c276811b0426 0x46e0f081270972 0x78410986171491))))) (q (q (q (q (w 0x22423182628337 0x27c26383a1150a 0x185c0f084ed114e 0x12e408d819b0042) (w 0x861c081e1024e 0x8409381131431 0x46e0f189b88227 0x12d418c88030689)) (q (w 0x113a0cdc43d013e 0xca210ac26b04da 0x65c3bf42178142 0x30c2a98666848b) (w 0x9ae24f843484c7 0x6cc18d807d0129 0x1f625682130f46 0x9ee3d689bf0f4d))) (q (q (w 0x1912151ca5100d5 0x23fc47742b589f2 0x6440f084b9005e 0xc1e0c88a52857b) (w 0x148a18ac0db08a9 0xdfc11d431d9452 0xd6e1c0888a8477 0x27120ccc43f0331)) (q (w 0x8643c0437789ea 0xe6e27d89648723 0x14c21e2c4f50ec1 0x8bc14643d38702) (w 0xa3600b881a845f 0xc02159c2b90565 0x13ec3cc43018ab6 0x100e27a88ce87b7)))) (q (q (q (w 0x2322203c3331239 0x13e41ab440d89ea 0xb8e11582e286af 0x203ec1e700f9) (w 0x4f410f40018006 0x4f422181748007 0x113e21d8580882f 0x24520f1c1e30a69)) (q (w 0xdfc12e445589f6 0x6002800084bb 0x21a2002c5b30a71 0x83c0cf446387c6) (w 0x11be2488840833f 0x12161fd85dd02c5 0x1ac25c8127038d 0x8452a448789f2))) (q (q (w 0x8409182a2894b 0x23bc20c89a6895f 0x20dc39e83951496 0x88c0af85451076) (w 0xbdc257817b0442 0x1df4355872b09d2 0xe7c399806b0db2 0x18dc15184a511f2)) (q (w 0xd6437844af8042 0x20b42168481081e 0xbc3e483a10876 0x83c0f0819112ba) (w 0xa8c31b84a5095e 0x1aaa017c6f70042 0x1ffc0ea806b00ce 0xbe243802f0e72)))))) (q (q (q (q (q (w 0x19e0bd855f0fc9 0xa72035c21308ad 0x9f44fb81d58426 0x44c320802f00be) (w 0xfb44e641e189d2 0x1c4c3c180cd051e 0x9fc47f880513ca 0x24fc3d1821303c6)) (q (w 0x7942598113095a 0x78426786ef005e 0xaf2089c4fb0daa 0x286427d8113003a) (w 0x7427d8678803b 0x9422284a0803b 0x294c3d181e3032a 0x44e01781e503a6))) (q (q (w 0xba0f0c2a70da5 0x27dc08941e383c6 0x71c0f18117024e 0x5ac15e4113803a) (w 0x44c18384b909de 0x772089c02f0246 0x131a091c113003a 0x7940d48447137e)) (q (w 0x294c0918127141a 0x99c2cd416b805e 0x64c3d485830b32 0x44c0d8822502f6) (w 0x49c50681e51482 0x48c0b58115005e 0x456091812713ee 0x141c17880c706a1)))) (q (q (q (w 0x1b343ed85a904b2 0x1a1436386330dae 0x5c29985b30cd6 0xcc1f68625071a) (w 0x45401a801d036a 0x2c201ac11313f2 0x1cb43688775002e 0xd608980350cea)) (q (w 0x794057882103a1 0x9ec01a40b1805e 0x5943684035805e 0x53c3e680970ad2) (w 0x44c00e803307da 0xe04058811501b2 0x4ec1ea4035806a 0x29042e3811501ae))) (q (q (w 0xd601781e5006a 0xd40b5811703b9 0x23ba00ec01d0226 0x741da81e50de6) (w 0x8343ea4035805e 0xbc0f2801d0163 0xd418c83e88227 0x44c2038963098e)) (q (w 0x8c47c819103a2 0x8401781e5060e 0x17c3234023803a 0x23bc057819a806b) (w 0xbc0f2801d03a2 0xa3447c89e48227 0x112425981130312 0x24cc10281550042))))) (q (q (q (q (w 0xed401a80230db6 0xca089c02f003a 0x424089811589ea 0x7401088f88227) (w 0x46c01280e6822f 0x23bc438843d0666 0x7401781e503a2 0xf3405987e2804b)) (q (w 0x72c0ca8183033a 0x5542248735004a 0xd40b085471096 0xbc00e83b5022a) (w 0xcc274810902f6 0x74010811311f2 0x164c538870a804b 0x1cb4323854b015e))) (q (q (w 0x8941f5803500ce 0x7940e9844910ce 0xed408a87350db6 0x8c08b802f003a) (w 0x8401183bf004a 0x10f4231401d803a 0x296c38c40218b96 0x260a012c4f50047)) (q (w 0x13f2017c73b0046 0x119416040338032 0x2be0ed877880cf 0x26cc1b140b38e2e) (w 0x7400f40e786c2 0x1aec05086588227 0xb1208ac8f3064e 0x1f04479411780b2)))) (q (q (q (w 0x2140d1411b9386 0xa1414782b6810b 0x49e02f89cc8247 0x158a09dc41b1169) (w 0x7433441658266 0x167c266416b83b6 0x1120c1c2eb12f6 0xe0c51041918b76)) (q (w 0x55c09b41938016 0x6406580c70296 0x287422683fb1092 0x1f6c2d485db0a1e) (w 0x106c53585b30b72 0xdc431a864107da 0x1f6c50f4137851e 0x29ac0e685b3026e))) (q (q (w 0x4de1b8864107da 0x287400c851900c1 0x31c2d987db0582 0xa3c459838d0196) (w 0x190c4bb8a2280c3 0x4b4239820502ea 0xfec26a84db0186 0x1f0c1a7844d07ee)) (q (w 0x16cc2da85a90bb6 0x13443ea414b851e 0x10640a58a7c82af 0x61403082c708d6) (w 0x86451b8633087e 0x74318840d002e 0x13d4267862d0c6a 0xc9a030c13706e2))))))) (q (q (q (q (q (q (w 0x4de3db855508ea 0xe420a5ca330d79 0x1e3c19a41958266 0x10b4469844e8347) (w 0x8344c541b58876 0xbac178825a838f 0x11341a78019006e 0x1f6c2d48a1f057e)) (q (w 0x293412641cb851e 0x13d44f241cd910e 0x48402141d189f2 0x10e0b981490012) (w 0x52621f8121830a 0x15f42cb82f311ad 0x226c1a7807b0a12 0x74e17582dc82e7))) (q (q (w 0x27dc07c80f705ad 0xf5a0eec445027a 0xe742f841e3886e 0x15c424884970d82) (w 0x31c3b283090126 0x94435d87691402 0x16d4190825514ea 0x19a432786830d72)) (q (w 0xb0c31d8291050e 0x1f6c10c805f0afe 0xd344fc838d0b66 0x133c51b82cf09d2) (w 0xaec19f41e5803a 0x1bc3618419009e 0xb6c0be875913fa 0x23e419d86bb0d7e)))) (q (q (q (w 0x1acc02f82cf11fe 0x96e00e801f0432 0x1d9404984970ae1 0x94c4af885f018e) (w 0x132133c2cf04b2 0x5f40a0806f009e 0x2a405686bf0dc6 0x96c47c80ef01ea)) (q (w 0x93c0f2801f0706 0x17c142857f0586 0x147c1bc82190c76 0x143c2d987db0b7e) (w 0x28dc167838d0b72 0x133c274834d13f2 0x15ba026c01d03c6 0x21e440880510842))) (q (q (w 0x1e426c404f83b6 0x15ec408830b03b2 0x13c355833f0542 0x142407d8337012e) (w 0x93c12982df0a0e 0x30c06580c700b2 0x113450f8a1d069e 0x53c47c86a5051e)) (q (w 0x16fc29085b904b2 0x1f0c2d985a90fb6 0x1a64350869b0b6a 0x19341c186670d02) (w 0xb3c1c6804d0d2a 0x13a41a689f9146e 0x272a037c4cf003a 0x9b447e88ab087a))))) (q (q (q (q (w 0x11c40e580ad0746 0x174127817301f6 0x287406180cb00b2 0x1a94147844d143e) (w 0x143c2d985a90fb6 0x199c34086990b72 0x28dc167838d0706 0x133c274834d13f2)) (q (w 0x7400f806f0d46 0x1bc35188ff009a 0x74026801f0706 0x1a9422089bc80df) (w 0x1542b784190842 0x22cc06587690542 0x94435486a31472 0x85c43d838904aa))) (q (q (w 0x1934333806f14ea 0x13434a86a10d02 0x16cc2dc87db0f6e 0x27e451b82cf071a) (w 0x7426784e9069a 0xb7c451887c809b 0x1be1ce80a1146a 0x1abc03780170ca1)) (q (w 0x13400e801703ba 0x28451a406f86ce 0x3d6175865100f3 0x7400b86af0dae) (w 0x13403781dd06ce 0x1e418187ec80df 0x1aec368813d0cb2 0x7400b834d00de)))) (q (q (q (w 0x132037c367009a 0x74037801f0e92 0xe0c05680b480df 0x7f409f87aa816b) (w 0x7400b8a11016a 0xac407d413f8886 0x506054800b0706 0x16a416182670ca1)) (q (w 0xe342d985b50fb6 0x1a141b384e913be 0x19ac16780170d9e 0x16431981930dae) (w 0xd3409f80a90282 0x1bc1d6804d002e 0x194405088b8827f 0x18cc16784e9002e))) (q (q (w 0x95400b86af06ce 0x1bc00e813f003e 0x77c18183a0827f 0x4f42218417030a) (w 0x3c411a81a28283 0x18c032866f0742 0x1bc1d6813f0282 0x1be02684cf069a)) (q (w 0xa9209fc4df0449 0x212403085f30f3a 0x1b4c166813f02f6 0x5c0f3866b00de) (w 0x4fe00b834d05aa 0x1b540b9c18509e5 0x13400b84cf027e 0xf8c0a4413f80de)))))) (q (q (q (q (q (w 0xb544784193803a 0xf340c986d50836 0x1b4c026834d027e 0xe5a09fc01700de) (w 0x64e00b8225040a 0x5c03786d30836 0x1e7416a82a48347 0x18cc16888490be6)) (q (w 0x1b4c1a681a302f6 0x6a0d1c01700de 0x194423481db079a 0x10fc0c986330832) (w 0x1340d186d5030a 0x4fc36c801d0d5e 0x12643194193802e 0xf3425d860d05aa))) (q (q (w 0x133c0c2843f13b2 0xdc0a641a383ae 0x4440bf818100d2 0x29b415289db13ea) (w 0x55433582d50c66 0x1b4c20d86cf0d0a 0x68c36a856d12fe 0x2840eb834d09d2)) (q (w 0x134400f86af0ca2 0x13403780170db2 0xde0c9813f003a 0x76401683dd0855) (w 0xe9c29e85410a5a 0x264049857680d3 0x1c405f80c100b6 0xe9c000802d07ba)))) (q (q (q (w 0x146c04c80308183 0x109400082ab0a22 0xfa018c427020e 0x14414880cb00b6) (w 0x24c05e80990a0e 0x406081070062 0x4e428f85b3074e 0x19dc31f865b00d2)) (q (w 0x1bc35e868d0dd2 0x12a42df8521084a 0x1340aa8453084e 0x16e42878849002e) (w 0x13a41a689f9071a 0x7422483ed02f6 0xf441554031899e 0x11e423d82f505ca))) (q (q (w 0x1e9c39884c70922 0x76c28287330aea 0xe9c11181b703b2 0x16cc2fc84a9079a) (w 0x1a3435e8453084e 0x16e428788490cb6 0x13a41a689f9071a 0x7422483ed02f6)) (q (w 0xc6018806f099e 0x136c01c81290299 0x1f0c50f83fb08a6 0x16d43ed85db0a1e) (w 0x13a400b85b30b72 0xd344fc804d02aa 0xe9c267844907da 0x29ac01cc41b051e))))) (q (q (q (q (w 0xfe1a684cf13f2 0x133c1a689f90ee5 0x196c1c6803900d3 0xd344fc806f09d2) (w 0xe6267844907da 0x2f627e809d12e5 0x23a403d80cb0065 0x13a445988ad0c42)) (q (w 0x126c02e82ec8067 0x15ec13683d90d92 0x180c1d384490616 0x31c07180bc80f7) (w 0xa1c148807b1402 0x4a4282850b0066 0x44453684d50416 0xe422483ed09d2))) (q (q (w 0x1ba434686bd074e 0x16cc3ed85bf0a42 0x19dc15285b50f86 0x27e4037803f0c7e) (w 0xce1a684cf003a 0x226203dc3a71025 0xd4405d82e704e2 0xe406380910132)) (q (w 0x1484374868d0d7a 0xa942d985a90b7e 0x1bc01f863f0cee 0xd34267801d13f2) (w 0x32c45940918066 0x24403d40bb8522 0xac21386e90d1a 0x16fc28f80330896)))) (q (q (q (w 0x18fc1a689f9054a 0xfc33b80bb0072 0x133c22483ed00de 0x1ec0ec80c080f7) (w 0x148401984250896 0x18fc15285bf0a3e 0x1af434686e90cee 0xd344fc806f007e)) (q (w 0x133c00e844907da 0x26440940338072 0xdea000c0011022 0x604290800103ae) (w 0x12a42df8427084a 0x18fc15288650176 0x1a34374871d0cee 0xe401980690d7a))) (q (q (w 0x1bc22483ed0062 0x133c00e803713f2 0x75c0584001869a 0x7c10681568063) (w 0x1cbc01888110142 0xce00e871d0c7e 0xfec46084230749 0x61421f8175025a)) (q (w 0x7a01cc28f009a 0x25c05080fb0706 0x4442118504807f 0x13f401c871f04ea) (w 0x113402c8019018e 0x2ec0198a1d143e 0x133c4fc806f009a 0x16fc2908001069a)))))))) (q (q (q (q (q (q (w 0x16cc2ed85a90fb6 0x18fa019c037078a 0xe2030c06f00c2 0x287402c8019136a) (w 0x1afc35e857f04ea 0x176c019821b0d72 0x16fc2d9852b0fb6 0x1bc0268155078a)) (q (w 0x41a684cf13f2 0x7403082cf0176 0xa3c47b8a1c8067 0x10a440940398706) (w 0x153c2b780c70032 0xa1c02a88b3115a 0x16e405d8033047a 0x18416784e9071a))) (q (q (w 0xce267834d13f2 0x3fc08188c10d19 0x89c50e86e880d3 0x176c034803300f7) (w 0xb3c1c685b30fb6 0x27e403784e900c2 0x19da019c34d099e 0x1994336862b019e)) (q (w 0xfc0ec80be8123 0x30c06380070a5e 0x287c22680590032 0x1cca003c105143a) (w 0xc40c2801b070e 0xb40aa80070e5e 0x148400b80910176 0x16cc2d487db0b7e)))) (q (q (q (w 0xd344fc82cf071a 0x1f6c03d801d09d2 0xcc167838d0b66 0x13a400b809100c2) (w 0xdc4fc806f009a 0x66000834d099e 0xd5a00dc8d9003d 0xe1c3ea866103ae)) (q (w 0x19743248185041a 0x401b804d0032 0xc626784f28033 0x13c1f0802d000d) (w 0x9b4280803f0baa 0x16402e80c3018e 0xa3c4f989db143a 0x1bb439786bf0cba))) (q (q (w 0xe9c000804d02aa 0x14842dc80bb0032 0x1a42d487db0b7e 0xb3c1c685b30bb6) (w 0x27e400b809100c2 0x74274834d099e 0x614018400780de 0xf34037804d000e)) (q (w 0x13d43b840078032 0x4642ce4019800e 0xc406b85728063 0x110c10689870402) (w 0xc617083a1027a 0xcd41b883490e61 0x19ec10c814f0c86 0x112439f801d0d82))))) (q (q (q (q (w 0x5c36b81ff040a 0x5c36b81ff041e 0xc10c86a88067 0x11240f9801d0d82) (w 0x247c01980170dae 0x2482026c0170dae 0x265c4f7808d063a 0x1b0410c86a90062)) (q (w 0x438a8381003a 0x1124019804d0e7e 0x16e2000c0170dae 0xe6c091817b046e) (w 0x1c541b488b3044a 0x36c1f6867b0c86 0x30c22484e913ce 0x5c36b81f503f2))) (q (q (w 0x4f421c40318002 0x276c00387310e7e 0x36c33d86430e2a 0x7436082190d52) (w 0x1b5c00080c30062 0x276c3984001802e 0x36c0788715082e 0x19ec00b86d70186)) (q (w 0x86435481850c86 0x439b801d0d82 0x1c1c16f80788063 0x1c541c0831513de) (w 0x1f2439f800706e2 0x6143fc8031066a 0x1aa432f867b087e 0x1b5c00e86c10432)))) (q (q (q (w 0xc60008737002e 0xc400087d90e6d 0x86400e86c08003 0x190a000c0010d52) (w 0x60ce8001110a 0xb02018c4f11191 0xd9444440338592 0x1361b1835f050a)) (q (w 0x1682027c18502ed 0x232c235406189ee 0x2022037c90900d3 0x10cc42a406180c2) (w 0x1c32b407b848e 0x1fcc0de40918cc6 0x19841da865c8163 0x198c05ec4f909f6))) (q (q (w 0x6b421a40bf89ea 0x7e4253819e8183 0x83c1128303101e 0xc0c2538a3a819f) (w 0x33e10780cf030a 0x38e11a82310355 0x110c41181cf0355 0x40e420820f10b6)) (q (w 0x41610780d710b5 0x5408c80f10efd 0x38c08183a1020a 0x10d442d813d130e) (w 0x33e0c280cf041e 0x7fc44b816914b1 0x33e067820f0352 0x4f40608a6514a9)))))) (q (q (q (q (q (w 0x83c067822513ce 0x33e05080be8183 0x1fe18f807f0129 0x1fc078c1e70365) (w 0x12aa03fc20f03fe 0x12b41da807f034a 0x98c13e407f8182 0x29640ff41038d3e)) (q (w 0x1c4c3c18388820b 0x1fc4a041078d7e 0x197405086be80ff 0x1a8c10c86ba8223) (w 0x17c4a683ee8247 0x95451b82af059e 0xe3a094c01d0246 0x2f43148139924e))) (q (q (w 0x7c094827d0cb2 0x18a416780c1003a 0x18c41678138827f 0x4fc05087e90d76) (w 0x7c03f812904fa 0x2aa09cc01d0182 0x15742c881c314e2 0x95419485a70b46)) (q (w 0xd94237413f821e 0x4a409f827c829b 0x30400e801f00fe 0x221431e413f8272) (w 0x1fc094813f0fee 0x4fe060801d003e 0x30400f81291189 0x1aec03f87e90272)))) (q (q (q (w 0x223a09cc01d027e 0x237a09fc255059e 0xa0c0734157843e 0x125418740e781b6) (w 0x26c19187650126 0x55a049c25704a2 0x204dc8ff0c6e 0xda419380930492)) (q (w 0x95c04d85031472 0x1edc2c382c304a2 0xe3c2d985b70fb6 0x83c33487e9059e) (w 0x7c35c86830272 0x17c327807f0d86 0x18c4060801d0d2a 0x22fc4174093803a))) (q (q (w 0x18740a6875c8137 0x53633e867309f2 0x124409b80051081 0xb6438b81db0a2a) (w 0xda41678388800b 0x53427c86450e2e 0xb644a88004826f 0x1600e814d026e)) (q (w 0x2f432482d90cad 0x74060801f000a 0x924000807f0126 0x5142048a44800b) (w 0x26ec1c080e70352 0x83c12480051106 0x26c46f40058182 0x30c44086568137))))) (q (q (q (q (w 0xd940d481ff1106 0x404d803b1492 0x193405e82190492 0x83c00f80050142) (w 0x16049801d0182 0x26e2f281590715 0x2f63ce838b0f06 0x7fc08182190f09)) (q (w 0x1e0c14940e7841e 0x254443a41038222 0x1924065877a8223 0x11f405280a30c96) (w 0x25ec070887b113a 0x400f811105d6 0x195c1cc87168147 0x2104248847b05d6))) (q (q (w 0x16cc3db80a306ca 0xfc409c83ad0136 0x183410780c102ae 0x40c04980bd0bfa) (w 0x1403f87ff0002 0x39c0c4801d003e 0x74060801f017a 0x1403f87ff0126)) (q (w 0x83c0ab892f0002 0x92400281390182 0x237c0fc821080ff 0x24e107843b08b6) (w 0x1dac1da84fb147d 0x13ec0e8409b87ae 0x26c27a888c8147 0x63409a409b82aa)))) (w 0x70c0e0810b021a 0x83c14e40a589d2 0x2f604d8a190ffe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,76473413374560222181712043),(2,139104395903163),(3,8389353535),(11,516155),(12,8389353552),(13,15973400662),(14,183),(15,14362787926),(16,9298280541963484070064),(17,1135035763588563019),(18,1135035763588603979),(21,10035389090458142646279),(23,100954604177827253762097166),(24,68727597416477),(25,100954235224931921555709966),(26,138546786983951),(27,102262970736703),(28,856755460461382744358739730512),(29,1139543212648267963),(30,129205166882955),(31,6715308475241908609047),(32,1121528810581229622),(33,71939720379227113057026223),(34,133605495619799),(35,4722884446860411011094),(38,67103463608356796713533454),(39,1085498363825406094),(40,2028404380540865417948601748922374),(41,15503909039),(43,4722848400468722704410),(48,9335137999664885235888),(51,199566729756686),(52,626470506440747339068722348208),(53,16980533468),(55,76473450493255290010960048),(58,16979984441),(59,463918594603008017),(60,3394592767814343778329),(61,76473708761184222754504909),(62,139104932479127),(63,16980295867),(66,1089973376620322967),(67,120410684416142),(68,8781713157805590397102),(69,1094498969231999163),(72,138553095348248),(73,76473450497731950462484635),(77,1053944576043507755),(79,1121530463808970936),(81,15704531050),(82,421971571116137780276964970052279798685718),(83,15680200893645053157423),(85,136343267500048),(87,544997684231462937),(88,16175096027),(89,74961444105486534978232345),(90,981902928750166151),(93,409871550783922187),(94,1080992562086797355),(95,1056792),(103,70924338913303),(104,222849156487367540645478612998),(110,8634076146022420430995),(111,73148203427459771806474379),(113,129205704024239),(117,3166841946425577600608726120151796729356886022),(120,1121530460251766932),(122,460548454626086167812879368247),(126,10847144912192706764806),(128,132507190829102),(129,72543592777019396490920023),(130,130854501703858),(131,594277112029284347607515791385),(137,1753174),(138,1540357528612429906),(139,183628039012422),(141,62129319895122),(142,8892375605650314936494),(143,76171477306280565729444016),(144,72846562335929262648246447),(145,1035927981531119679),(146,7302553858654636807934968194588744),(147,27808651518886541430833169),(148,126455514849343),(157,13577366650333239771216),(159,576517382990905361),(160,9298217485518434066574),(161,599228872334058354347579228215),(162,73148646162831089302093995),(164,8892384612297129509039),(165,8634112154473641828406),(167,138554572652590),(168,9187577559522485928113),(169,16912449617),(178,4722848401019082498074),(179,1117012562409136157),(181,66524278915097),(185,1135039612953886895),(188,51684530600877651254435854),(193,34760011924705550136483862),(199,663580),(200,1094496219915960474),(202,91277847448039477437923375),(203,69822365953250156289835071),(204,133606837969083),(205,9187564043225508806832),(218,9335137998015014084826),(221,14942313105852063088706),(222,1949915),(227,16308986010),(228,1103514964244193426),(229,68623728024450701290840126407183974434),(230,8966176092743431454914),(233,319423290110641298534818045974),(234,139104932987114),(238,1058472918575865919),(240,1052319762415772496972126568496),(241,102266796621887),(245,1414163272303001642),(246,1414163272303001626),(247,27808651491857247890653213),(248,1414162721943142426),(266,13577380161132188737607),(267,1540278906014588953),(270,8966113027504100360370),(279,8191327264457341853834),(284,9187568539678109270162),(285,1094495670428688586),(287,16175161563),(288,9150404784419448447030),(289,16711876821),(290,71032915140390865480040511),(300,1504258905759424519),(302,73450766923757856256327884),(306,12685000750),(308,1135033558256771143),(309,9335174031211019190460),(313,15938455298031663759368),(315,9150584977888942637206),(316,8855486620552499224726),(318,11677450286),(324,8670843516337842946223),(325,1099011914909573335),(326,32340979549720044529565710),(330,626472924403076050965243756749),(332,1094495120471548039),(333,8670969634171383144587),(334,1139547611030438076),(335,128656552321162),(342,126034501605920164077453324),(343,38487134969870),(345,8929291606847599067341),(346,16644055056),(361,78624343506991),(368,9298240006267967332527),(369,2332724718724998253256490438705158),(372,7160314586831169612534376628437055),(378,194620672491619),(379,136347495292943),(380,12618608894186114179094),(384,1089988771796639886),(385,16308986026),(386,1089988771796639890),(402,1094495120403939478),(406,1121530463943221474),(415,1121515618656944322),(417,136354006221005),(419,16644776150),(426,3357699279667662995482),(429,120960977551547),(430,67103463572327999694626838),(437,1116995522328051832),(443,23623344157),(451,16711639216),(452,34760011924705551545983001),(456,11142297321521979711530),(460,1693419988129865753),(461,193521630543889),(463,15705358563),(464,16242229475),(465,16242262243),(468,299613227610234533880162254882),(469,206716776947813),(472,1094495120404078731),(474,16980582641),(476,3948017612972844777486),(477,4464634545524142039088),(481,9150666051479267958950),(482,23623344219),(483,1089998668676251814),(485,100954087628456391711735822),(489,120410617757883),(491,12483674158),(493,62129386946608),(495,13282196222757367775272),(502,1966161),(503,463918595744194582),(511,132506049822766),(512,1121528814205984976),(513,68727262117948),(518,8389115933),(521,21436154476303134535663187721095340074),(522,9335174031211019157688),(527,117269973957730878271848482),(540,139100771729578),(552,544997684231405585),(554,925758),(560,139104530301116),(563,12348530737),(571,1666447868389384290),(578,267427389981714202635886968846),(590,1675407238955417684),(596,62129387044912),(597,1139542659670933678),(602,1121528813870317752),(607,1139543212648317098),(609,131954013307054),(610,131956025802833),(614,12765561280206010277917),(616,14429921343),(623,16712007869),(629,28992077886),(633,9298244509318241452207),(638,14351864145614343323654),(639,14630780990),(641,122607761047606),(644,15089733908562725388294),(646,3449143),(647,3481969),(649,3547451),(650,4722911482200392654873),(651,9187564043226314096814),(653,34154847912501202261254158),(654,3514641),(655,3547409),(656,3547417),(657,599233709365912283561411625098),(659,3416349),(660,3514653),(661,3547421),(667,3186983),(669,13651153631026661310546),(671,120409074057386),(673,1139544862251368635),(678,3547439),(679,414371851876311054),(680,981864992377716829),(683,153521189446297461233054695446),(686,3547447),(688,1035927973007777808),(692,8590590011),(693,9335137989217176010940),(700,74962293209729256948105416),(703,100953939833753197487767566),(706,508963388580683798),(707,183623408033806),(708,1116972981198831736),(709,3514715),(711,24181246789665060838260750),(712,3481935),(713,3514703),(714,4722645732437975711782),(722,3514711),(724,3383643),(725,3416411),(727,576511335207616582),(728,9335151512113303224497),(734,23623311440),(736,1135026965079113782),(737,139104530219195),(741,136905372786883),(742,3481959),(743,1693419988130340967),(748,1625854444015255586),(750,2973999),(751,3481963),(756,1558366974286454810),(757,104581381609640741120475162),(758,1139547611231772903),(759,3449203),(764,3383667),(770,76473450488743995547279570),(772,1932092074401251350),(776,940906974040123966614305194044),(778,133605831155925),(780,16174997679),(785,28455206974),(786,70374918848574),(795,16175128798),(797,576511334804742161),(835,122608164495538),(851,1914089222441812010),(883,127008492699694),(885,11585037196439035723823),(888,14832845001),(902,4722888963653842223154),(914,16309174461),(929,1094495120471548102),(930,1085498363892047977),(931,183626025746502),(933,196819561537571),(934,136355548725310),(935,3383655),(937,2941231),(938,3449209),(939,136355548725307),(941,1094503917638443206),(945,1504261105520877582),(946,247615514018863101733507317766),(947,27717009470),(948,2028466291749516060052333485178886),(950,576527280542040120),(951,9335137998015013798062),(952,8590590014),(955,38689869460746876463071270),(962,28723642430),(965,128654538793103),(969,136354006147272),(970,9335137998014409965762),(971,9335137999664885547210),(974,3514721),(975,891425031574052344718489354278),(976,136354072633434),(977,139104932790456),(978,3416379),(979,16712098024),(980,1134987379708313724),(982,16712098008),(983,28186771518),(985,122060556427459),(986,3449175),(987,3383639),(988,3088727),(989,819735405792378934),(991,1139532216458084546),(992,2892119),(993,3416445),(995,14315123807345938333762),(996,139100771729562),(997,128653263421503),(999,999901933358727307),(1000,122060220686486),(1001,106665178521734),(1002,132503769120943),(1004,16174702767),(1005,3383631),(1012,136351656714294),(1015,120960977617050),(1016,4722848401019082522671),(1019,136354877939814),(1022,4722884453457749270590),(1023,16644964481),(1025,1085498366644265136),(1027,8486484158686758821927),(1029,576527279736733752),(1031,12550873242),(1032,381132867843024945416319464148066944294922),(1033,247607956756593337525648572422),(1034,3416435),(1043,16980476089),(1045,13577380161131920097297),(1046,139104396075228),(1047,16980345011),(1048,1139514068408639550),(1049,16980476124),(1051,3416427),(1052,139104060407995),(1054,1085497268072218825),(1056,139104597278907),(1060,13577366650333239574576),(1061,3449191),(1062,999917328870465671),(1063,4722848421910810181674),(1064,999917328870744214),(1065,999919527894032538),(1067,977397681063780546),(1068,16712007896),(1072,16040878255),(1073,136905573728361),(1074,7584186472),(1076,623997044324505297010971574448),(1078,8966117539351138853014),(1079,95667377791114),(1081,563016481592819768),(1082,8590688318),(1085,1540278906819895321),(1087,8634076146574324023500),(1089,120409141239986),(1090,8590442513),(1095,576508586428514326),(1098,599233709365916789913845137612),(1099,16443203754),(1108,4722645736836559159318),(1109,1657393389933256808),(1110,70374113493062),(1111,70374583246870),(1116,4722780861869488390166),(1126,103366643630131),(1130,1089990971155439762),(1132,1949911),(1134,16175128791),(1135,1053945679448522926),(1136,16175161559),(1137,999917878962176135),(1138,16617195862012035563948715911055269894),(1139,15975159621249294188566),(1146,13208413754460270772294),(1148,16175161566),(1151,15772475614),(1153,1085494518957662409),(1155,76473450479736795956920521),(1157,13208337187768711651403),(1158,1139544311555875029),(1159,139104530219186),(1163,1085496717980950733),(1164,15973703895),(1167,139100771664026),(1168,12550750362),(1170,188023401275414),(1173,8781713157805590659276),(1176,136904768422005),(1182,136905372664009),(1184,139104932823227),(1188,1071983720075411561),(1189,15772475607),(1196,136905506832571),(1197,16712106216),(1204,9335169526511544508630),(1205,193530959708288),(1207,16980541660),(1208,121510599155912),(1211,1094478076094660755),(1213,1540294300586926102),(1216,16980050096),(1218,136905506963643),(1221,133603280773274),(1222,15975159617400802197518),(1225,1094498968963571890),(1226,133605831172311),(1227,102816082509963),(1229,981902926401323098),(1236,11142112670088899641361),(1239,117659959222411),(1242,85837127803408787347546131),(1245,120409141239978),(1249,2883697),(1252,981886985562701887),(1253,1080963977804906559),(1262,108203104088588605979025455),(1267,12550873258),(1270,9150670557826466250928),(1271,8634076146023963771018),(1273,3948013093976497332238),(1275,15772401839),(1276,16913219677),(1278,508966135749009425),(1279,139104597442794),(1283,16912482366),(1286,15503966383),(1289,102260823253050),(1290,122057536135311),(1291,119859250438202),(1292,16913399937),(1294,1504261105521393734),(1295,1504261105521393678),(1298,999917326521548935),(1300,986406528444915883),(1302,37783396492987539472703513),(1303,37783396497470794712162321),(1304,14698373305),(1306,414378999977336854),(1307,100067235586064),(1308,247615514129579596624601300998),(1313,139100771778736),(1315,139104932954299),(1316,1139544862318485692),(1320,16913465473),(1322,16175055023),(1328,131953609809974),(1332,14564376781),(1333,23623245916),(1337,15503941807),(1339,9335174031759029797048),(1340,1080990361923018823),(1341,138555109081181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be2060c4f50e59 0x1c8a065c3b509ea 0x17643cf40e189ea 0x43c4ee83950256) (w 0xe8c05285170e5a 0x3fc0aa801d0002 0x12cc22480a3025e 0x29605e83b501c2)) (q (w 0x145c1d1847f12b1 0x39e528801d013e 0x10207fc4f50c8d 0x10600e87e909ea) (w 0x55405e809309dd 0x294448f807f0706 0x290a049c09b025a 0x4b4528809313ce))) (q (q (w 0x279c11240938136 0x26c096892103ea 0x36c01285868223 0x4b4088820300be) (w 0x24c1da80ff0136 0x13d42f5412b817a 0x27e4095858d0b56 0x4b410180c301b6)) (q (w 0x2f404983b50136 0x1734052412b8222 0x25ec2d385a30aba 0xe7c38c89850002) (w 0x88c11080e71376 0x2fc05080cb0136 0xed40aa812d0082 0x4ac27a80bd0126)))) (q (q (q (w 0x88c0d481508083 0x10400f83830222 0x10605e8093003a 0x30c0a98025024d) (w 0x1c644fc80ff03f6 0x13d404d812d1376 0x24e05e8093076a 0x24a04dc2210255)) (q (w 0x2772020c09b0082 0x1b12049c3910ea6 0x24a04dc01d09ea 0x33c04d40a590c6) (w 0x1e9c22e801b017b 0x14340e280a50002 0x26c1c8810f0a8e 0x79c0d4809f0182))) (q (q (w 0x62400e84e914a2 0x16c4277401b82f6 0xfc06180e8814b 0x1b40398059070a) (w 0x2e405b81d900a2 0x1a4433e8099013a 0x2fc05586f50e42 0x143428e81bf09f2)) (q (w 0x15142a3854b0a4e 0x1fa40bd84e902b6 0x1fda028c01d076a 0x624028810f11ba) (w 0x28c00d83b50fd2 0x1fa2028c01d0082 0x7c036c01d019e 0x6c1da801d00a2))))) (q (q (q (q (w 0x204a028c0410146 0x7c410380c9018a 0x57c2a287a50dd6 0x13a4085810d05ee) (w 0x1a4439086f50312 0x155a039c3b50db2 0x1cc33e409989d2 0xed43f480990146)) (q (w 0x13e40208189003a 0x28c00d817b00fe 0x1fdc46e80510082 0x1fa40288099021e) (w 0x74051801b076a 0x6e0bd81890082 0x6c028c155030d 0x91c21980688037))) (q (q (w 0x1ce27c82f680d3 0x6c04cc1a50449 0x27627c86d88037 0x6a05bc4f50db5) (w 0xee438c401b834e 0x27e402f84f502a6 0xb7c07f80a31326 0x21ea05cc01b091e)) (q (w 0x13a40b185470f6a 0x2e400f805f021e 0x10400e848f05be 0xeb41cf809b0036) (w 0xa3205cc0bf01fe 0x2e4000818b00be 0x43c10280a301fe 0x2e610680b70136)))) (q (q (q (w 0x2e406083e309bd 0x1e9c1d140b994a2 0x31600e83e30a2e 0x104c05b88830049) (w 0xff400d84c70922 0x28c3d38001072a 0x3041c88545106e 0x8940bd8155018a)) (q (w 0x26c05c8a5103ce 0x20404a40258082 0x1eb4078848b0622 0xf3404980010946) (w 0x3141cf80c1004a 0x5540f3822502f6 0x2944051801b0082 0x19fa012c0b90136))) (q (q (w 0x12c4272408189ea 0x24e219824d0426 0x13e437b40959066 0x32610788de8173) (w 0x2fc05081db03a5 0x39e00e801f0fd2 0x28407381830cf9 0x743f480bf003e)) (q (w 0x3a646c807e81cf 0x42e14781bd0f41 0x19e085806707f5 0xe540b185dd07f1) (w 0x19a085c4e9021e 0xed40518041058e 0x209c1124067804a 0x19c22f8459021b)))))) (q (q (q (q (q (w 0xcaa033c0250426 0x129c24682df00da 0x1e844c9801f04aa 0x42a3828f0f6a) (w 0x43c0858163090a 0x104274839f0fee 0x743f480a30036 0x472036c025076a)) (q (w 0x151441b83f90726 0xf94236817b02be 0x28c020815509d2 0x1b421e8067003a) (w 0x4242c983ca8217 0xa3c1fd84850bc2 0x252088c43d09d2 0xe8c08887a10f7e))) (q (q (w 0x2e4051804108e2 0x1b40858025076a 0x1a410e8092812b 0x15340af817b13da) (w 0x243c1c983f90bc6 0x10f408580950002 0x104274806700da 0x84c05c80a30036)) (q (w 0x1e82033c025076a 0x28c41e856b0ec6 0xed410982b50172 0x237c209809c80d3) (w 0x1fdc1ca84e30922 0x28c00d815500d2 0x152c2c9801d0fd2 0x104274817b02be)))) (q (q (q (w 0x19c20c84610002 0x941da821300e6 0x62c46f809c80d3 0xfcc271849108f2) (w 0x403482c70b1e 0x57c2a2881508c2 0x1040aa84e902f6 0x743f480a30036)) (q (w 0x84c03980670832 0x43200dc025076a 0x19c20c801b0426 0x6e01283b500e6) (w 0x9600d829d0ffd 0x2862020c26b0001 0x96012801b8036 0x6e01282130035))) (q (q (w 0x5e2012c4fb0ddd 0x19e2078411050a 0x1a6121893d0499 0x1b60e280a70ab1) (w 0x172c25a8857078d 0x26c084810f0182 0x41405b4093876a 0x13a428681c50316)) (q (w 0xed404d801b0876 0x2560d884a30002 0x26a2051c4f50e31 0x25627480950a8e) (w 0x1a2053c4f50df5 0x4161da80a7067e 0x1a61da80a700d1 0x252084c3890e31))))) (q (q (q (q (w 0x3fc0d484a30126 0x21a405f817b0142 0x1a42608319097a 0x10ec00e8105003e) (w 0xed4053809b0036 0x62c036406994d2 0x7400f84e9016e 0x1b61da809b021e)) (q (w 0xf34036868711f1 0x12d4060801b0996 0x79c00e801f017a 0x128c0008069076a) (w 0x238400d40698362 0x256c034c1a900d2 0x3c418d834480db 0x6240c580b7041a))) (q (q (w 0x25ec2d3855d038a 0x27c060810f09d2 0xf9c04d806903ce 0x24e190806d076a) (w 0x12242e8818911cd 0xd141c983110766 0x43c00d84e9065a 0x1a40f3809f0182)) (q (w 0xf9c1e683b50136 0x8fc051409580da 0xc8404a80010126 0x7a049c3b50036) (w 0x6c00e809311c2 0x23e41c183448127 0x6c03683e70496 0xcfc067801e80db)))) (q (q (q (w 0x26c00e809300da 0x79c26483b5014e 0xdfc47c406980d2 0x24e19f87a280db) (w 0x28644c0806900a1 0x272034c06903ce 0x23e41c1807f01ce 0xd9405c87bf0f42)) (q (w 0x10b4230800109ce 0x294400d87ff0426 0xcc0af409580d2 0x17fc2fd854d0b22) (w 0x20f4163817b09d2 0x184230809500e6 0x6c109842d0876 0xce03487ff14a2))) (q (q (w 0x62c04e894b00fd 0x124400e87e908f2 0x84c23080011492 0x1ffc00d8a51085a) (w 0x19a019c03300d2 0xb1c03980330726 0x1840bd8095107a 0x10b421d84e90426)) (q (w 0x1a43ff801b14a2 0xd641a987a08067 0x15143e485ab0186 0x5ec1c881a90112) (w 0x139c0308a4906ca 0x10b400e87e902aa 0x12fc09680330fee 0x1ffc21d8797050a))))))) (q (q (q (q (q (q (w 0x19e00d806914a2 0x554033820f0edd 0x1a452887ff0036 0x1a41098a5080cf) (w 0xcc03383a108c2 0x1a43ff8a51085a 0x2e4037401b8036 0x9f43ff8185087e)) (q (w 0x2019c4e90036 0x1224050809d03a6 0x743f4801f00fe 0xc4c3d08053017e) (w 0x75c05c824d0f7e 0x1f540d687d90866 0x1ffc274801b04fa 0x6f437840338066))) (q (q (w 0x6c13e843f0066 0x6b427287ff09d2 0x13a400d827d0faa 0x7402140338ffe) (w 0x3a4274801b04fa 0x10fc0c280610066 0x1ffc274801b04fa 0xcc1da829c8067)) (q (w 0x1860f380328087 0x940498a770065 0xed425684e30862 0x84c03080430066) (w 0x13a400d83fe804b 0x10e0128a508067 0x9f4030c1851431 0x19e01284e90036)))) (q (q (q (w 0xca034c0251431 0x1a421f817501f2 0x13a400d827d00ce 0x8940d884c88067) (w 0x1a40c2804303ce 0x1be274801b04fa 0xc440f387250449 0x10c0378803068a)) (q (w 0x1a2039c0251432 0x9f40338073087e 0x2862033c4e90036 0x9f4033838314aa) (w 0x19e01284e90036 0x1d94016825304e5 0xb9407f825901d6 0x7bc26682c7019a))) (q (q (w 0x27e423580a3136a 0x1d2c21789170102 0xf3406083a10292 0xcfc4348021017e) (w 0x384065806f003a 0x17342c88513014e 0x159c2c585290aca 0x19c000818b03d6)) (q (w 0x814019812d0136 0x79c112820d016e 0x13a400d827d087e 0x302037c043004a) (w 0x2fc0cd80a1124a 0x159c2d2806f003e 0x83405b818b03d6 0x79c04d8225040a))))) (q (q (q (q (w 0x4b40218025003a 0x1a403380010066 0x13a400d827d00c2 0xe044f7401b804a) (w 0xce09e8920804b 0xcc021c06506d5 0x1fc53d807880c3 0x27bc16f82fd0e12)) (q (w 0x19f433089f30e2e 0x16400e86c301f2 0x10c2c486450e66 0x10e030806500c6) (w 0x14fa030c38114a9 0x18e1c089ef011a 0x6c02188850c89 0xde01b86da8087))) (q (q (w 0x1e12033c0171392 0x17c2b040698036 0x1fc218809280df 0x1ce0f381d5148e) (w 0xd451b840d0c55 0xed400e815500be 0x145201ac155030e 0x21cc323801b1062)) (q (w 0x28dc31880ab0c52 0x400e815500be 0xd601a82f70442 0x2040c2fb0001) (w 0x12240004089894e 0x24e1ce8000811b 0xe3a04ac4710745 0x6c1c5409b8036)))) (q (q (q (w 0x27e24f8000813b 0xc12051c01b0975 0xbfc00040a788e2 0x2de24180008157) (w 0xe3205cc01b09ad 0x68400040bd8036 0x30623883a0817f 0x21d2065c01b111d)) (q (w 0x6c45640cf8036 0x39e00d88a881c3 0x2074c01b1171 0x1d6c00040eb921a) (w 0x3fe00d876681e3 0x13aa082c01b0ed9 0x6c3d7410b8036 0x44600d8622821b))) (q (q (w 0x225208ec7430001 0x6c3fe412788e2 0x4be30a80008257 0x1dc209ac9950001) (w 0x261400041378036 0x52600d87768273 0x20aa0a6c9770001 0xa6400041518036)) (q (w 0x55e145800082a7 0x20acc01b0c49 0xc94000415b8762 0x5de2e1800082bf) (w 0x20bcc01b0fe1 0x17b4000417f882a 0x60e00d85948303 0x22ba0c6c01b0755)))))) (q (q (q (q (q (w 0x11c417441938036 0x67600d896a8337 0xd720cfc01b1015 0x11c415941a18036) (w 0x37e23880de8347 0x20d2c01b0c75 0x8ec0004045808a 0x6ce4c580008357)) (q (w 0x5120dbc25d0001 0x11c4291414588e2 0x7062388300837f 0x50a045c08b0001) (w 0x11a0a1c01b08e2 0x6c42740478036 0x6660cc80008387 0x8e20e2c01b0ad1))) (q (q (w 0x6c10a41cf88e2 0x74e23888d483a3 0x1c320efc01b140d 0x11c40e441e58036) (w 0x7ae00d84fe8393 0x2042c4710109 0x1ac00041918322 0x15e00d805680d7)) (q (w 0x20e3c1c70001 0x6c0b241ef8606 0x7360e6800082cb 0x20f8c7250001) (w 0x6c026400190da 0x7ce00d8884809b 0x4fa0fac01b0b5d 0x6c081413f8036)))) (q (q (q (w 0xd623880348037 0x82081c3830675 0x2d2010c3b5030a 0x5b40f740b580ca) (w 0x36c005884d03a6 0xe0c013822f144a 0xeec35f40278012 0x2c0e7813882db)) (q (w 0x13440ac413990c2 0x36c4fc8139039f 0x10fc1f68383144a 0x1ce00680728273) (w 0x225a09cc139087e 0x13040d8822502d2 0x88c13c84c682d3 0x8920d8c445087e))) (q (q (w 0x6c40b881f7039e 0x1cc4fc80ad02d2 0x36c032843f004e 0x4e44718383144a) (w 0x1ce21f83ed0706 0xd2c19782810051 0x1c011402984ee 0x5640ce81f50336)) (q (w 0x150c19e89f9049e 0xa418c8311025e 0x2cc389402987da 0xd4435b86570e1e) (w 0x2ce04e85b30b52 0x27e42a181c90111 0xce416f800b0166 0x1cc222801d0052))))) (q (q (q (q (w 0x218421f8443004e 0x36c03280ad0186 0x2e46c8383144a 0x4f449080e30fa5) (w 0x1f22014c00b004f 0x186448f820f0006 0x1adc00386c48007 0x2ce514892080e7)) (q (w 0x1640218a2d005d 0x266c00387a88087 0x10c07d89970152 0x2440ce85b30fb6) (w 0x2cc4fc874d00e6 0x74005838307da 0x71c00186190052 0x4be4fc81588087))) (q (q (w 0x1c4c30884671091 0x76420f4139800e 0xa843e3881103a2 0xfc19f82e509fa) (w 0xe450e834f018e 0x17ac02c805d00b6 0xbc37c87190046 0x1c8c323873b0cfe)) (q (w 0x1cc09c86fb0d26 0x16fc29084d10122 0x143c2d985a90fb6 0x2f42da87c30b72) (w 0x27e4014801d025e 0xc02183ed0166 0x1c39a40238c32 0x4bc01180398e22)))) (q (q (q (w 0xc1f680290166 0x1f42001c1c70c32 0x35c1c1801501de 0xe00180d30016) (w 0x23a005c08113dd 0x2fc0a680ab035e 0xe5435340238152 0x1c34f40298222)) (q (w 0x1b32021c6ad04fa 0x33a01bc017006e 0x115435f405d86ca 0xa3c16680e0811f) (w 0x2ae00b86d30daa 0x1b1202bc18b00ad 0x91c1a540b3881a 0x61a05ec31706fa))) (q (q (w 0x290c3e481a9014a 0xc26880db041e 0xc5c1a586f106fe 0x291a05ec05d017a) (w 0x1abc359833f0572 0x5c357807f002e 0x5c03f86ae817f 0x1afc4fe8630818f)) (q (w 0x1a5441c83b50832 0x1abc05f80c70006 0xebc0ae40bf802e 0x1afc35d817d02a2) (w 0xb3c161806d11fe 0x1e2c2a687db0a1e 0x16e4318812d00b2 0x248407d85bf0b66)))))))) (q (q (q (q (q (q (q (w 0x214c34a833106ee 0xe04359833f0006 0x1b600b86af01b6 0x29c0e080df10dd) (w 0x153c02682850622 0x18c4167805f06e2 0x1abc06d83810d2a 0x5bc03140a7802e)) (q (w 0x27bc0df83110382 0x29c4fb899709de 0x1b141c080db00da 0x1abc33480bf00e6) (w 0xec0c3406d802e 0x1adc039857f1486 0x1f6c160828506b6 0xb3c02f809b0b66))) (q (q (w 0x1abc34a84d10c62 0xd1c05e8003002e 0xee00b86af00da 0x2502036c40d0cd1) (w 0x19a4059803b00ba 0xec06740a78076 0x115431b86be8167 0x2cc1b486b706fe)) (q (w 0x19a205ec03b0cd2 0xc6361803b0062 0x5b205fc4310191 0x290c46f817b0f2a) (w 0x6a420c81ad017e 0x83c42088390922 0x1b0c35980310d8a 0xc05380bd0d76)))) (q (q (q (w 0x1e4a018c03b00ba 0xea4485405d848e 0x52c01483f70262 0x43442586830d76) (w 0xfc435881110bbe 0x29c481808e814f 0x29e09b83f1012a 0x29c35e8795011d)) (q (w 0xc644b740a78d66 0x106402e80a7049a 0xd941b7836d1066 0x1b0c20680cf0d8a) (w 0xc4357803b0d66 0xed404740318cd2 0x19a401d840d0d8a 0xda428140318062))) (q (q (w 0x21fc188812680bb 0xd0c4b4805d011f 0xda435b83650062 0x52c092405d8cd2) (w 0x68c42584010d76 0xec35c808f021a 0x12cc35f8031003e 0x1e5421d82948063)) (q (w 0x6ec2eb8030811f 0xdbc35886b90596 0x1afc02e808f06da 0xda435b809b058e) (w 0xe0435983650cd2 0x270c33483690d6e 0xc407f85b28063 0x1b12018c0b30076))))) (q (q (q (q (w 0xc601d803100da 0xee4bd87b50219 0x23202ec5b30135 0x24c170406d8312) (w 0x29e2e68110811f 0x1b44059c00300fd 0x12440ab40bd802e 0x1aec47a85cf0726)) (q (w 0x2fe08e81b7049e 0x124420c81f109c5 0x1aec1e785cf10ca 0x241c35f80bf039a) (w 0x1efc1b983750102 0x1d542d9874f0d66 0x1b0c1b2809d0b6e 0xb342bc86be817f))) (q (q (w 0x101419f80e1058e 0x97c130839f052e 0xe0c359833d049e 0x6ac14281350102) (w 0x1eea063c0ad02a6 0xd7c02480c701aa 0x12604083830356 0x100c0f6849100d9)) (q (w 0x36c36286af0412 0x25c433481910186 0x144c1b280810f7e 0x1acc02489c30b7e) (w 0x2c0ad891e80db 0xc5c1be80bf01b6 0x12403682470682 0x1d5c357400b8706)))) (q (q (q (w 0x124036834106ca 0x4d405886bf0016 0x20c06c87ba8017 0xef41cf840b0322) (w 0x54c08e8001037a 0xe0c09a80490016 0x2e1e6813a8003 0x106c1e689310171)) (q (w 0x1f0c2dc850f1156 0x12a400d40498b6a 0x564033838702f6 0xe04097401b93f2) (w 0xf3400d406d87da 0x8340ff81a9098e 0xe041f6806d006e 0xe0c079801d003e))) (q (q (w 0x864067401b83ce 0x8425a80430062 0x741c089f90036 0x84c53b401b83ce) (w 0xe0c0f3801b095a 0x861c081ea8037 0x272450b80f50d5d 0xe0403f8021002e)) (q (w 0x861c1801d003e 0x741c0806703d5 0x25402783c280db 0x3e42768245032e) (w 0xe0403681eb01ee 0x1ca00dc01b0042 0x10c0f5804f8432 0x741c080210036)))))) (q (q (q (q (q (w 0x1c5c0ed88728037 0x86050803b0e32 0x124c43981b903c9 0x198c33082eb0076) (w 0x27201dc64f0cae 0xbac43d406d8f3a 0x111400d84ee8107 0x2e64d787ce8163)) (q (w 0x248205fc0e30511 0x10c06d801b028a 0x11e2063c07f0162 0xbd410284d3119a) (w 0x1542e280ed055a 0x16c171850901a2 0x1f6c2fc82570582 0x32c14282ef0a56))) (q (q (w 0x1e42df85b30b6a 0xdc41bb82cf0342 0x199c31780a10326 0xfc400e86950c9a) (w 0x1ab41a680db018e 0x10c34c86810d42 0x1fc058827d0d3a 0x16e00d83ad03d2)) (q (w 0x5c31982cf0135 0x6c02d86e6818f 0xc9c3dc80a281a3 0x366304806881ab) (w 0x1adc33483690735 0x263206fc6bf0c62 0x1be0c1810b00de 0x13c01d80210b81)))) (q (q (q (w 0x8ac116853a8043 0x4b409986c703de 0x8a408681c30bde 0x35201dc219045a) (w 0x194c1e681d70142 0x61410684f30faa 0x1b7437c803b0d32 0x8ac31b838300fe)) (q (w 0x5cc062403b87e2 0xec37a83b507c6 0x4cc0e1403b87e2 0x5c116822907ae) (w 0x45c0ba40c58d8e 0x1a40e18593025a 0x1b1c00b80c5030a 0x8b411482270076))) (q (q (w 0x22c31b403b887a 0x252c01d86e90126 0x1ba2045c03b0dd2 0x1ba2062c03b1296) (w 0x19b206ac03b11fe 0x8a41138355019a 0x3541c086e10456 0x22c36380c50dba)) (q (w 0x22c00d88fe8117 0x36201dc03b0dd2 0x22e36e822b044e 0x1b7404580a10ca5) (w 0x29c1db408b8c32 0x89c0458699021e 0x22e01d86e5045a 0x18d432980a100ed))))) (q (q (q (q (w 0x1b1c34c80030dba 0x1b9404580170432 0xdc403c403b8076 0x1b7437c86530cda) (w 0x1de11580030166 0x89c08885910e8d 0xec37682190452 0x23a03bc0770d32)) (q (w 0x1b1a045c09302ee 0x1de034801700ee 0x1bb411482270e8d 0xee03b85930076) (w 0xee01d801d0d61 0x17616087db00b9 0x1b6436880af0da9 0x1de00b86af0ca2))) (q (q (w 0x33c09b83690989 0x16c045829e811f 0xe041e988530172 0x1c4c53c82df01b6) (w 0x197400c821710f6 0x2cc382873b07da 0x1afc4e582190006 0x2f202dc0170daa)) (q (w 0x7c050892501a2 0x5c357865102aa 0x134410987d4814f 0xb7c04640a7814e) (w 0x7c43d87d90112 0x194421f80a711b2 0x31a044c0170d5e 0x22600e80890f82)))) (q (q (q (w 0xde0448061006d 0x2c40d980f30c6d 0x79c05f843f023e 0xdc059820d0faa) (w 0x13c0214037830a 0x13440028a310087 0x13e00e803703c6 0x18632682190c9d)) (q (w 0xe0400f86370251 0x22600e80370086 0x7401b81bd0085 0x28bc2498198811b) (w 0x1a5433386ad0d56 0x52c23b804c814f 0x17c00086c50482 0x18416780a70432))) (q (q (w 0x10c1c081e301b6 0x892053c43d0876 0xc4106885908ba 0x131a018c01d0002) (w 0x894441845d0352 0x29c018821904ca 0x26c2d985f9011a 0x78c0278a37059e)) (q (w 0x22400e80370086 0x22610c86c28063 0xdc0f188d90009 0x6a446f408d803a) (w 0xe0c046843b014a 0xc4002820f1486 0x7401b81e3009e 0xc610684c2800b))))))) (q (q (q (q (q (q (w 0x1400e81e309a2 0x752027c003006f 0x14c03b89190886 0x13c00e8037000a) (w 0x1b4c02480c6811b 0x5c36a89190886 0x1da024c4d1000a 0x14c024801d000a)) (q (w 0x13c00b808d0db6 0x16e2024c205006e 0xdc453589f703c2 0x8940bd83ed0cd6) (w 0x1436a837f0092 0x5c04686db09a2 0x72a01bc037009e 0x2ac05186d304da))) (q (q (w 0x1dc0ed80af11fe 0xe0c34286af0db2 0x1d542d9865107da 0x27245098a6b0b6e) (w 0x7401b80050daa 0x1f2024c03b002e 0x287c02c80fb010a 0x1244fb86d30f96)) (q (w 0x284c53585b30fb6 0x27241c180b507da 0x5c0f186d500ce 0x12601b8005003a) (w 0x12aa027c0030085 0x124027800509a2 0x124001801d006e 0x161450680bc806f)))) (q (q (q (w 0x19440a180a10702 0x78c00f863305a2 0x5c35780050daa 0x12601b807f003a) (w 0x22aa027ca0d03c5 0x23fc36980951292 0x1b44127850f088a 0x26c2c280cb0b72)) (q (w 0x1436a81e307da 0x12403383810db6 0xdc00f86510142 0x14e00e80170d5e) (w 0x6fc0318a15010d 0x14c05c80db004a 0xcc01b8381003a 0xc2019c05301b6))) (q (q (w 0x1406d8033101e 0x2c1e0403180a6 0x11140ee80950072 0x3a438785f3049e) (w 0x41c036810907de 0x2444fc80a1008e 0xfb4018804300e6 0xdc00f804900a6)) (q (w 0x6ca005c005003a 0xc608c820d0f96 0x1c64323841d11c9 0x21943498723005e) (w 0x22c018402f9156 0x3a2018c0050016 0x1cc04889f90142 0xf2412781bd0067))))) (q (q (q (q (w 0xc00f83ed0166 0xc400e8005088a 0x143c017805a8063 0x95c51a87db0f6e) (w 0x2842d985b904a2 0x27e401c809b0066 0xf3453980730122 0x2cc005808b0062)) (q (w 0xc00f800507da 0x2e4012402f803a 0x1c3c16f838101b6 0x1964003837100f2) (w 0x95413486bb0cea 0x74001801f0166 0x1f0408a4007805e 0x2e401282df0136))) (q (q (w 0x1c019838101b6 0x7c00283ed0166 0xe017801d0006 0x2cc0a08065004d) (w 0x1aaa001c02f0006 0x5fc22880078112 0x1fc2688a4302f6 0x28dc00289cb0016)) (q (w 0x9600e80030246 0x13400f82df0235 0x53c10c805f0002 0x94021838101b6) (w 0x28dc4e5800b0246 0xc00e800507da 0x14dc07e815c804b 0xf7c35e85d307ea)))) (q (q (q (w 0xf34127802d01e2 0xabc02e80710056 0x5f44fe83db0a36 0x272c005869500be) (w 0x941d68a3700c2 0x26c2df851f0a9a 0x74001800507da 0x83c0c08040804f)) (q (w 0xae012800b000a 0xac0a78219004d 0x9e00180050966 0x1adc362800100fd) (w 0x3c435e857f1092 0xf6c15783cd049e 0x2c10c805f02fa 0x1f6c0128a371396))) (q (q (w 0x16f42dc850f0b66 0x141f68027000e 0x150a015c01d0006 0x12440a7807f1296) (w 0x1d5401586950732 0x9c00385bd0b6e 0xc03083ed004a 0x13a001c005003a)) (q (w 0x1e00e80030702 0xfba012c003018d 0x7c32880a107da 0x2c002839f026a) (w 0x19c00386d10d5e 0x27dc00b8003003a 0x74033838103c6 0x27dc4ff40078006)))))) (q (q (q (q (q (w 0x145068077013e 0xc003800b03c6 0x24c4954027803a 0xab420c841d0da6) (w 0x28e43b482a100aa 0x2ec0c980bd04ae 0x16d409f80cb146a 0x944e48a17007e)) (q (w 0xe0407c80f3003e 0x19ac01384ed0706 0x1b540f1863307da 0x1b3c34286af000a) (w 0x7400386510016 0x20b2001c0170006 0xc0ef4005836a 0x2e0018068800f))) (q (q (w 0x3fa00bc0030215 0xc09b40258006 0xae00180e6804f 0x582016c003011d) (w 0xc0b1402f8006 0xce00180ce8063 0x43201bc0030209 0xec0dd40398006)) (q (w 0xfe001812a8077 0x522020c00304f9 0xc0ac40438006 0x126001819e808f) (w 0x7aa026c0030819 0xc0f9404f8006 0x156001806e80a7 0xca001c0030051)))) (q (q (q (w 0x10c31e402986ca 0x1eca021c63f0ac2 0xa600a83810052 0xe0c08181d30679) (w 0x1f44428824c80b3 0x14c31f405b8706 0x1861b2804680bb 0x1aea031c2cf0c51)) (q (w 0xbe2032c6b7007e 0x7c00d80650142 0xe0c00585a5003a 0x59c0c7401b8702) (w 0x5aa033c033004e 0x1a60ed86b706d2 0x180424e84cf0339 0xdc137830d0076))) (q (q (w 0x181c0c680690092 0x2c01282a90f3a 0x7400d8033004e 0x9a00dc38100ce) (w 0x9a00dc01b00c6 0x6c1da803787da 0xce4fc80328037 0xbe200dc01b0702)) (q (w 0x19401c80a10f6a 0x12600d86368077 0x13ba031c01b11f1 0x8140b240658036) (w 0x1a600d8a5480cf 0x1b604d83c50989 0x152030c3ed00c1 0x6435b405582f6))))) (q (q (q (q (w 0x5f4087802e8033 0x19e4315867500be 0x15c072817880bf 0x23e401b406f8082) (w 0x20c38c40718036 0x5ec3a240738cc6 0x4cc0ca89dd0006 0x1de02986328007)) (q (w 0x1c401b801d0241 0xc072867480f3 0x1e4020805702f2 0x212c00b854d00ba) (w 0x2c3ce809d0072 0x1c401b80770316 0xe6029862a8007 0x21fa029c01b01f5))) (q (q (w 0x6c14d40578036 0x1f600d860480f3 0x1ba00dc01b01b9 0x174001818b087e) (w 0x1dc005879d013a 0xe03880370072 0x139c06180670201 0x15c03e87ef00f6)) (q (w 0x4d4089811505be 0xc013804f058e 0x1e7404e836500ee 0x17400e800b0b4a) (w 0xdc1da8071073e 0xe01b8049000e 0x145a013c155028d 0x1a4020403982aa)))) (q (q (q (w 0x13e0aa88de8083 0x32200dc1550035 0x714357405782aa 0x740018631059e) (w 0x6600c86c48007 0xa033c0db0005 0x34c001406981ae 0x1c6107800280df)) (q (w 0xa03bc9210005 0x203c001407b923e 0x1e603c800280fb 0xa041c4390005) (w 0x13c001408586b6 0x6e00d8002809f 0xa01ec03d0005 0x1fc001408787a6))) (q (q (w 0x15e02b800280ff 0x62001c0230005 0xfb404d401994c2 0x8e01285b30082) (w 0x964fc83ed008d 0x27fa020c1a70131 0x20a044c0570352 0xc40bd812d0082)) (q (w 0xd4020402f805e 0x98402c403180ae 0x9e0138076806b 0xb4c00a80a900a5) (w 0x1ca01ec03d0046 0x1e742d2801900da 0xe40114019803e 0x196401f86568073))))))))) (q (q (q (q (w 0x8400f403b8076 0x1bc03380348043 0x1fc0034035815a 0x21201ec03d007f) (w 0x1dc00a804b00c2 0xf401180890066 0x4b402a404b8092 0x8c02b807b0082)) (q (w 0xf40258007003a 0x2a416980528083 0x3e0118041001e 0x8400c80390075) (w 0x7c00580410036 0xf404a800f00fe 0x892007c01d0046 0x1c038807d00a2))) (q (q (w 0x8c01380630046 0x52004c00f0012 0x3e004806f00d2 0x1e7406f802d00bd) (w 0x7400b854d0016 0x30403380050046 0x16004800f006a 0x1400ac0630049)) (q (w 0x201a002c00900ce 0x15c017882f0bd2 0x2c2c580c30062 0x5e00e80170a9a) (w 0x16412782cf0085 0x17400b89f9008e 0x8c01a80ad000a 0x24033806f003a)))) (q (q (q (w 0x1fc0194005801e 0x160048067000a 0x57c03c80ad0051 0xe03380810006) (w 0x2dc015809700b5 0x139402784330312 0x1401180eb09ce 0xc022806a8013)) (q (w 0x140018015000a 0xda007c03f0007 0x1409a40158092 0x2422d8074802f) (w 0x1c03280711066 0xe7c01b8017008a 0xfc002800f002a 0xa3c0d28630800f))) (q (q (w 0x435b83690046 0x17400e80050cd2 0x1b12000c0070006 0x19a4000807f009a) (w 0x34000c01d000e 0x1611980008007 0x2003c0110001 0x8c400040098026)) (q (w 0x21c2a8809c8003 0xc003800b0f3a 0x80050012 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h39 h44 h48 h55 h59 h61 h79 h80 h90 h95 h96 h112 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576655 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1497 u95 95) u125 125),Z2729,Z3848⟩,⟨(R u65 Z441 65),(R u98 Z1840 98),Z2947,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z2111,Z3319,Z4118⟩,⟨Z1201,(R u127 (R u79 Z2424 79) 127),Z3656,Z1201⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u80 Z1646 80) 96),Z2761,Z3883⟩,⟨Z522,Z1905,Z2994,Z4026⟩,⟨(R (R Z967 u81 81) u84 84),Z2170,Z3439,Z4149⟩,⟨Z1280,(R (R Z2538 u81 81) u114 114),Z3719,Z1280⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),(R u127 Z2843 127),(R Z3914 u72 72)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3113,Z4047⟩,⟨Z1069,Z2257,Z3525,Z4167⟩,⟨(R Z1364 u59 59),(R Z2641 u123 123),Z3765,(R Z1364 u59 59)⟩⟩,⟨⟨(R Z321 u15 15),Z1792,Z2897,(R Z3938 u76 76)⟩,⟨(R Z669 u78 78),Z2065,(R (R Z3224 u125 125) u128 128),Z4083⟩,⟨(R Z1154 u55 55),(R Z2326 u125 125),Z3589,(R Z1154 u55 55)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z2673,Z3808,(R u96 (R u90 Z1421 90) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1510,Z2736,Z3860⟩,⟨(R u65 Z449 65),(R u39 Z1855 39),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨Z917,Z2117,Z3327,Z4122⟩,⟨Z1235,(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3675,Z1235⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1666 1) 34),Z2773,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u79 Z551 79),(R u34 Z1916 34),(R u90 Z3001 90),Z4031⟩,⟨(R u18 Z983 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3456,Z4155⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u34 (R u18 Z2560 18) 34),Z3733,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z2859,(R (R Z3918 u76 76) u78 78)⟩,⟨Z626,(R u39 Z2014 39),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2274 u76 76) u112 112),Z3540,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1370,(R Z2645 u123 123),Z3786,Z1370⟩⟩,⟨⟨Z354,Z1799,(R Z2907 u128 128),(R Z3944 u78 78)⟩,⟨(R Z693 u16 16),Z2074,(R u63 Z3236 63),Z4093⟩,⟨Z1159,(R u48 Z2333 48),Z3596,Z1159⟩,⟨Z1447,(R (R Z2695 u84 84) u114 114),Z3823,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1533 90),(R Z2748 u125 125),Z3868⟩,⟨Z460,(R u39 Z1867 39),Z2965,Z4013⟩,⟨Z938,(R u98 Z2145 98),Z3337,Z4128⟩,⟨(R u90 Z1262 90),(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3684,(R u90 Z1262 90)⟩⟩,⟨⟨(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84),(R u98 (R u65 Z1692 65) 98),Z2787,(R Z3901 u72 72)⟩,⟨Z558,(R u98 Z1936 98),(R u90 Z3010 90),Z4036⟩,⟨Z1032,Z2200,Z3491,Z4159⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2615 u55 55) u59 59),Z3756,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z249,(R u39 Z1751 39),(R Z2881 u55 55),(R Z3924 u76 76)⟩,⟨(R Z644 u15 15),(R u39 Z2021 39),Z3194,Z4059⟩,⟨(R u18 Z1089 18),(R (R Z2299 u47 47) u61 61),Z3553,(R u18 Z1089 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2653,Z3792,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1815 34),Z2912,(R Z3950 u78 78)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2083,(R u63 Z3265 63),Z4097⟩,⟨(R Z1176 u95 95),(R u48 Z2345 48),Z3611,(R Z1176 u95 95)⟩,⟨(R Z1473 u61 61),Z2700,Z3830,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z1571 63),Z2753,Z3878⟩,⟨Z515,Z1887,Z2977,Z4020⟩,⟨Z962,(R u98 Z2157 98),Z3384,Z4132⟩,⟨(R u90 Z1268 90),Z2512,Z3708,(R u90 Z1268 90)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1720 34),(R (R Z2805 u86 86) u114 114),(R Z3907 u72 72)⟩,⟨Z573,(R u98 Z1948 98),(R (R Z3094 u44 44) u59 59),Z4042⟩,⟨Z1045,(R Z2219 u123 123),Z3500,Z4163⟩,⟨Z1344,Z2623,Z3761,Z1344⟩⟩,⟨⟨Z300,(R u39 Z1765 39),Z2888,(R Z3934 u76 76)⟩,⟨(R u79 Z659 79),(R (R (R Z2059 u72 72) u103 103) u112 112),(R Z3200 u61 61),Z4063⟩,⟨Z1137,Z2311,Z3577,Z1137⟩,⟨Z1402,Z2664,Z3800,Z1402⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z3957 u78 78)⟩,⟨(R u80 (R u79 Z759 79) 80),Z2096,(R u63 (R u48 Z3270 48) 63),Z4101⟩,⟨(R Z1181 u95 95),(R (R Z2378 u78 78) u112 112),Z3639,(R Z1181 u95 95)⟩,⟨Z1490,(R (R Z2722 u55 55) u61 61),Z3837,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1499 u95 95) u125 125),Z2730,Z3849⟩,⟨(R u65 Z443 65),Z1850,Z2948,Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),Z2112,Z3321,Z4119⟩,⟨(R Z1203 u32 32),(R u127 (R u79 Z2427 79) 127),Z3660,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u80 Z1649 80) 96),Z2762,Z3884⟩,⟨Z528,(R u34 Z1910 34),(R u90 Z2995 90),Z4028⟩,⟨(R u18 Z972 18),Z2185,Z3445,Z4151⟩,⟨(R Z1287 u81 81),(R (R Z2539 u81 81) u114 114),Z3721,(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),(R u127 Z2847 127),(R Z3915 u72 72)⟩,⟨Z618,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3117,Z4048⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2270 u112 112),Z3536,(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1366 u59 59),(R Z2642 u123 123),Z3773,(R Z1366 u59 59)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1794 u103 103),Z2898,(R Z3939 u76 76)⟩,⟨Z677,Z2067,(R (R Z3225 u125 125) u128 128),Z4084⟩,⟨(R Z1155 u55 55),(R Z2328 u125 125),Z3591,(R Z1155 u55 55)⟩,⟨(R u90 Z1424 90),Z2678,Z3809,(R u90 Z1424 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1520,Z2738,Z3861⟩,⟨(R u65 Z450 65),(R u39 Z1856 39),(R Z2962 u123 123),Z4005⟩,⟨Z922,(R u34 Z2125 34),Z3328,Z4123⟩,⟨Z1248,(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3680,Z1248⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1668 1) 34),Z2778,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u79 Z555 79),(R u34 Z1924 34),Z3003,Z4032⟩,⟨(R u18 Z985 18),(R (R Z2196 u47 47) u59 59),Z3458,Z4156⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u34 (R u18 Z2561 18) 34),Z3735,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z2872,(R Z3920 u76 76)⟩,⟨Z627,(R u48 (R u39 Z2016 39) 48),(R (R Z3122 u123 123) u128 128),Z4054⟩,⟨(R u18 Z1077 18),(R (R Z2275 u76 76) u112 112),Z3542,(R u18 Z1077 18)⟩,⟨Z1381,(R Z2646 u123 123),Z3787,Z1381⟩⟩,⟨⟨Z356,(R u34 Z1800 34),(R Z2909 u128 128),(R Z3945 u78 78)⟩,⟨(R Z694 u16 16),Z2076,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4094⟩,⟨Z1162,Z2339,Z3606,Z1162⟩,⟨(R Z1469 u61 61),(R (R Z2696 u84 84) u114 114),Z3826,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u90 Z1539 90) 96),(R Z2750 u125 125),Z3873⟩,⟨Z472,(R u39 Z1868 39),Z2966,Z4015⟩,⟨Z941,(R u98 Z2148 98),Z3339,Z4129⟩,⟨(R u90 Z1264 90),Z2488,Z3686,(R u90 Z1264 90)⟩⟩,⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),(R u98 (R u65 Z1694 65) 98),Z2793,(R Z3902 u72 72)⟩,⟨(R Z562 u76 76),(R u98 Z1937 98),Z3071,Z4037⟩,⟨Z1038,Z2205,Z3495,Z4160⟩,⟨(R u90 Z1337 90),(R (R Z2616 u55 55) u59 59),Z3758,(R u90 Z1337 90)⟩⟩,⟨⟨Z261,(R u39 Z1752 39),(R Z2883 u55 55),(R Z3926 u76 76)⟩,⟨(R u79 Z656 79),(R u48 Z2028 48),Z3195,Z4060⟩,⟨(R u18 Z1094 18),(R (R Z2300 u47 47) u61 61),Z3560,(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2655,Z3793,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z379 u16 16),(R Z1824 u44 44),Z2920,(R Z3951 u78 78)⟩,⟨(R u80 (R u79 Z754 79) 80),Z2088,(R u63 Z3266 63),Z4098⟩,⟨(R Z1177 u95 95),Z2361,Z3613,(R Z1177 u95 95)⟩,⟨Z1478,Z2706,Z3831,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1574 u15 15) u32 32),Z2755,Z3880⟩,⟨Z516,Z1898,(R Z2989 u26 26),Z4021⟩,⟨Z963,(R u98 Z2158 98),Z3392,Z4141⟩,⟨Z1273,Z2513,Z3710,Z1273⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1723 34),(R u127 Z2834 127),(R Z3908 u72 72)⟩,⟨(R (R Z587 u16 16) u44 44),Z1955,(R (R Z3096 u44 44) u59 59),Z4044⟩,⟨Z1063,(R Z2221 u123 123),Z3517,Z4164⟩,⟨Z1346,Z2624,Z3762,Z1346⟩⟩,⟨⟨(R u39 Z304 39),Z1770,Z2889,(R Z3935 u76 76)⟩,⟨(R u79 Z660 79),(R (R (R Z2061 u72 72) u103 103) u112 112),(R Z3201 u61 61),Z4064⟩,⟨(R Z1151 u55 55),Z2315,Z3578,(R Z1151 u55 55)⟩,⟨Z1404,Z2665,Z3801,Z1404⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R Z3958 u78 78)⟩,⟨(R (R u79 Z776 79) u95 95),Z2102,(R u63 (R u48 Z3272 48) 63),Z4102⟩,⟨Z1182,(R (R Z2379 u78 78) u112 112),Z3641,Z1182⟩,⟨(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),Z3839,(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1500,Z2732,Z3854⟩,⟨(R u65 Z446 65),Z1852,(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u18 Z885 18),Z2114,Z3323,Z4120⟩,⟨(R u96 Z1217 96),(R u48 Z2449 48),Z3670,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2767,Z3885⟩,⟨Z532,(R u34 Z1911 34),Z2997,Z4029⟩,⟨(R u18 Z974 18),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3446,Z4153⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u34 (R u18 Z2551 18) 34),Z3722,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1732 98),(R u127 Z2850 127),(R Z3916 u72 72)⟩,⟨Z624,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4049⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2271 u76 76) u112 112),Z3538,(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1367 u59 59),Z2643,Z3774,(R Z1367 u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1795 u103 103),Z2901,(R Z3941 u78 78)⟩,⟨Z681,Z2070,(R (R Z3226 u125 125) u128 128),Z4091⟩,⟨Z1156,Z2329,Z3594,Z1156⟩,⟨(R u96 Z1427 96),Z2679,Z3810,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u90 Z1527 90) 96),Z2739,Z3863⟩,⟨(R u65 Z452 65),Z1862,(R Z2963 u125 125),Z4007⟩,⟨Z934,(R u34 Z2134 34),Z3333,Z4125⟩,⟨Z1251,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3682,Z1251⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1669 1) 34),Z2781,(R Z3898 u72 72)⟩,⟨(R u79 Z556 79),Z1929,(R u90 Z3004 90),Z4033⟩,⟨Z1023,Z2197,Z3488,Z4157⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2594,Z3738,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z244,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2878,(R Z3922 u76 76)⟩,⟨Z628,(R u48 (R u39 Z2019 39) 48),(R Z3123 u128 128),Z4055⟩,⟨(R u18 Z1081 18),Z2276,Z3543,(R u18 Z1081 18)⟩,⟨(R Z1388 u95 95),Z2647,Z3789,(R Z1388 u95 95)⟩⟩,⟨⟨(R Z374 u16 16),(R u34 Z1802 34),(R Z2910 u128 128),(R Z3947 u78 78)⟩,⟨(R Z695 u16 16),Z2077,(R u127 Z3260 127),Z4095⟩,⟨Z1168,(R u48 Z2342 48),Z3608,Z1168⟩,⟨(R Z1470 u61 61),(R (R Z2697 u84 84) u114 114),Z3828,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u63 Z1566 63),(R Z2751 u125 125),Z3874⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1877,Z2968,Z4017⟩,⟨Z960,(R u98 Z2151 98),Z3341,Z4130⟩,⟨(R u90 Z1265 90),Z2499,Z3697,(R u90 Z1265 90)⟩⟩,⟨⟨Z194,(R u98 (R u65 Z1695 65) 98),(R (R Z2802 u86 86) u114 114),(R Z3904 u72 72)⟩,⟨Z567,(R u98 Z1942 98),(R (R Z3092 u44 44) u59 59),Z4039⟩,⟨Z1039,Z2207,Z3496,Z4161⟩,⟨Z1341,(R (R Z2619 u55 55) u59 59),Z3759,Z1341⟩⟩,⟨⟨Z262,(R u39 Z1763 39),(R Z2884 u55 55),(R Z3929 u76 76)⟩,⟨(R u79 Z657 79),(R u48 Z2029 48),(R Z3198 u61 61),Z4061⟩,⟨Z1129,(R (R Z2302 u47 47) u61 61),Z3572,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),Z2656,Z3794,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z406,(R u98 Z1826 98),Z2922,(R Z3955 u78 78)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2089,(R u63 (R u48 Z3267 48) 63),Z4099⟩,⟨(R Z1179 u95 95),Z2363,Z3620,(R Z1179 u95 95)⟩,⟨Z1479,Z2710,Z3833,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1643 96),Z2756,Z3881⟩,⟨Z520,(R Z1900 u103 103),(R Z2990 u26 26),Z4023⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2160 98),Z3397,Z4143⟩,⟨Z1274,Z2525,Z3716,Z1274⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1724 34),(R u127 Z2837 127),(R Z3912 u72 72)⟩,⟨(R (R Z588 u16 16) u44 44),(R u39 Z1959 39),Z3111,Z4045⟩,⟨Z1064,(R Z2222 u123 123),Z3521,Z4165⟩,⟨Z1358,Z2632,Z3763,Z1358⟩⟩,⟨⟨(R u39 Z307 39),Z1780,Z2892,(R Z3936 u76 76)⟩,⟨Z663,(R (R (R Z2062 u72 72) u103 103) u112 112),Z3220,Z4081⟩,⟨(R Z1152 u55 55),(R Z2323 u125 125),Z3579,(R Z1152 u55 55)⟩,⟨Z1414,Z2666,Z3803,Z1414⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R Z3959 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2103,Z3317,Z4114⟩,⟨Z1192,(R (R Z2381 u78 78) u112 112),Z3651,Z1192⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3840,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1508,Z2733,Z3858⟩,⟨(R u65 Z447 65),(R u39 Z1854 39),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2115,Z3325,Z4121⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3672,(R (R (R Z1231 u72 72) u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),Z2768,Z3886⟩,⟨(R u79 Z550 79),(R u34 Z1912 34),(R u90 Z2998 90),Z4030⟩,⟨(R u18 Z981 18),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3452,Z4154⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u34 (R u18 Z2557 18) 34),Z3724,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R Z2855 u103 103),(R Z3917 u72 72)⟩,⟨Z625,Z2011,(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2272 u76 76) u112 112),Z3539,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1369,(R Z2644 u123 123),Z3784,Z1369⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z1798 u103 103),(R Z2906 u128 128),(R Z3943 u78 78)⟩,⟨(R Z692 u16 16),Z2071,(R (R Z3227 u125 125) u128 128),Z4092⟩,⟨Z1158,(R u48 Z2332 48),Z3595,Z1158⟩,⟨(R u96 (R u90 Z1433 90) 96),Z2690,Z3817,(R u96 (R u90 Z1433 90) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1530 96),(R Z2747 u125 125),Z3866⟩,⟨Z455,(R u39 Z1866 39),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨Z935,(R Z2140 u44 44),Z3335,Z4127⟩,⟨(R Z1256 u26 26),(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3683,(R Z1256 u26 26)⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1689 65) 98),Z2782,(R Z3900 u72 72)⟩,⟨(R u79 Z557 79),(R u98 Z1932 98),(R u90 Z3007 90),Z4034⟩,⟨Z1027,Z2198,Z3489,Z4158⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2604,Z3739,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z247,Z1746,(R Z2880 u55 55),(R Z3923 u76 76)⟩,⟨(R Z639 u15 15),(R u48 (R u39 Z2020 39) 48),Z3177,Z4057⟩,⟨(R u18 Z1087 18),(R (R Z2297 u47 47) u61 61),Z3546,(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2652,Z3791,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1811 34),(R Z2911 u128 128),(R Z3948 u78 78)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2080,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4096⟩,⟨Z1171,(R u48 Z2344 48),Z3610,Z1171⟩,⟨(R Z1471 u61 61),(R (R Z2699 u84 84) u114 114),Z3829,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z1568 63),(R Z2752 u125 125),Z3875⟩,⟨Z512,Z1886,Z2971,Z4018⟩,⟨Z961,(R u98 Z2154 98),Z3361,Z4131⟩,⟨(R u90 Z1267 90),Z2511,Z3706,(R u90 Z1267 90)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1719 34),(R (R Z2804 u86 86) u114 114),(R Z3905 u72 72)⟩,⟨Z568,(R u98 Z1943 98),(R Z3093 u59 59),Z4040⟩,⟨Z1044,(R Z2217 u123 123),Z3498,Z4162⟩,⟨Z1342,(R (R Z2620 u55 55) u59 59),Z3760,Z1342⟩⟩,⟨⟨(R (R (R (R Z299 u66 66) u72 72) u78 78) u86 86),(R u39 Z1764 39),Z2886,(R Z3930 u76 76)⟩,⟨(R u79 Z658 79),(R u48 Z2031 48),(R Z3199 u61 61),Z4062⟩,⟨Z1132,Z2309,Z3575,Z1132⟩,⟨Z1394,Z2657,Z3799,Z1394⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),(R Z3956 u78 78)⟩,⟨(R u80 (R u79 Z757 79) 80),Z2093,(R u63 Z3269 63),Z4100⟩,⟨(R Z1180 u95 95),(R (R Z2377 u78 78) u112 112),Z3632,(R Z1180 u95 95)⟩,⟨Z1481,(R (R Z2721 u55 55) u61 61),Z3835,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u80 Z1644 80) 96),Z2757,Z3882⟩,⟨Z521,(R Z1901 u103 103),Z2992,Z4024⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2161 98),Z3399,Z4145⟩,⟨Z1277,(R (R Z2537 u81 81) u114 114),Z3718,Z1277⟩⟩,⟨⟨Z218,(R u34 (R Z1729 u2 2) 34),(R u127 Z2841 127),(R Z3913 u72 72)⟩,⟨(R (R Z590 u16 16) u44 44),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3112,Z4046⟩,⟨Z1065,Z2252,Z3524,Z4166⟩,⟨(R Z1363 u59 59),Z2633,Z3764,(R Z1363 u59 59)⟩⟩,⟨⟨(R u39 Z310 39),Z1781,Z2895,(R Z3937 u76 76)⟩,⟨Z664,Z2064,Z3221,Z4082⟩,⟨(R Z1153 u55 55),(R Z2325 u125 125),Z3582,(R Z1153 u55 55)⟩,⟨(R (R Z1415 u26 26) u32 32),Z2671,Z3806,(R (R Z1415 u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1839 98),Z2946,(R Z3960 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2106,Z3318,Z4116⟩,⟨Z1198,(R u127 Z2420 127),Z3654,Z1198⟩,⟨(R (R Z1496 u95 95) u125 125),Z2727,Z3841,(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
