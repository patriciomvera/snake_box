import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577050 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055940280416) (lf 90119) (lf 90119)) (lf 96768768655502) (lf 66526426865689) (lf 3522863)) (node (lf 26940249612303) (lf 1116994424628740248) (lf 53332287299617) (lf 3285391)) (node (lf 14698373275) (lf 56630687883271) (lf 59930565173323) (lf 15369175064)) (node (lf 7046766631) (lf 123709085556881) (lf 136905641320629) (lf 102266795671606))) (node (node (node (lf 9597689991) (lf 133056611369066) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 136904298930329) (lf 3408193)) (node (lf 5570453523) (lf 4094124085) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 2214830097) (lf 15638077641) (lf 7315742765) (lf 10469810204)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 136905574121656) (lf 119859250413626))) (node (node (lf 9597722763) (lf 102816619602099) (lf 990912328639266970) (lf 3490127)) (node (lf 1761427) (lf 21475328048) (lf 57731273252903) (lf 3506559)) (node (lf 1859747) (lf 5436448843) (lf 1657386792527921200) (lf 14362632278)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 208914994659388) (lf 1876163))) (node (node (lf 918828891648401546) (lf 9002857885867424759956) (lf 123709890977949) (lf 3514795)) (node (lf 32437539397643) (lf 1745091) (lf 66528037642313) (lf 128652524994576)) (node (lf 56628540153895) (lf 1504253957957566534) (lf 1666395641519816754) (lf 16643981347)) (node (lf 15906349229) (lf 119311441748167) (lf 3244315) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 123709622509781) (lf 3359031)) (node (lf 44533509529617) (lf 33539064487963) (lf 12986944728738332016672) (lf 3482023)) (node (lf 51129505521691) (lf 963880284776317062) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 11342766217) (lf 132505178546321) (lf 1103514964915290292) (lf 119858981978166))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 797232803100295312) (lf 9150562459341049888920) (lf 3522881)) (node (lf 1269907) (lf 4094124077) (lf 8929278099347788546210) (lf 3219847)) (node (lf 53328528744465) (lf 15638012041) (lf 132507057873101) (lf 131951865233436)) (node (lf 90068884478223274941366282) (lf 120410819158163) (lf 1990875) (lf 126456320278586))) (node (node (lf 13624270987) (lf 133603213631667) (lf 6510321755) (lf 3359063)) (node (lf 1761463) (lf 581699) (lf 1612345298024710182) (lf 9663963152)) (node (lf 1417379) (lf 7315628109) (lf 132506789224625) (lf 15033720928)) (node (lf 7315234859) (lf 14832836821) (lf 3187075) (lf 16107044931))) (node (node (lf 3154255887) (lf 20804198438) (lf 1008927827197329564) (lf 3342691)) (node (lf 10404224881745549475850) (lf 1745101) (lf 108807751488355205353373736) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 134706483716307) (lf 11677491246)) (node (lf 25841409253391) (lf 1777753) (lf 3309861) (lf 14630559834)))) (node (node (node (node (lf 1597579) (lf 16242221170) (lf 1597579) (lf 1597579)) (lf 62125695688721) (lf 123709622509721) (lf 3522871)) (node (lf 114910844559501) (lf 1414163272302936090) (lf 15101296856) (lf 3391859)) (node (lf 990895282651873420) (lf 5973286983) (lf 15906726115) (lf 95667980976156)) (node (lf 15637815465) (lf 1728595) (lf 1693419988130267224) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 63225610018867) (lf 52233044189267) (lf 3227973)) (node (lf 954862087250813074) (lf 499741) (lf 893029) (lf 3441021)) (node (lf 1335331) (lf 7181393995) (lf 1067481769849749676) (lf 11678277678)) (node (lf 129204361732267) (lf 8929188018558074372242) (lf 1794235) (lf 136351925076026))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 6241869853) (lf 3359067)) (node (lf 1261056276323049480) (lf 1630403) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 1876137) (lf 15906513101) (lf 132506722107568) (lf 15435874339)) (node (lf 11879686315) (lf 14832803989) (lf 3350935) (lf 16643981379))) (node (node (lf 96216999387275) (lf 12282388647) (lf 6510338135) (lf 3506535)) (node (lf 12550643867) (lf 1630279) (lf 136904835915977) (lf 100065759117336)) (node (lf 127005875314855) (lf 6510223433) (lf 8121131123) (lf 123156980039726)) (node (lf 1360112928808026126) (lf 53332287348809) (lf 3244331) (lf 131956025983066)))) (node (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 7583703057) (lf 123709622493337) (lf 3506491)) (node (lf 936845489248239752) (lf 12550824107) (lf 1859683) (lf 3252619)) (node (lf 1261710) (lf 14027399367) (lf 1062978719843958954) (lf 13087506460)) (node (lf 32438747504683) (lf 63228026216531) (lf 136905641238745) (lf 136351656640566))) (node (node (lf 1812062219) (lf 63225610002451) (lf 12765570287955625000986) (lf 3211591)) (node (lf 1499289) (lf 103916332548252) (lf 1941733) (lf 3383707)) (node (lf 811043) (lf 120410282221707) (lf 62129722695729) (lf 12483584058)) (node (lf 129205167055019) (lf 6241820755) (lf 7852499005) (lf 14631329882))) (node (node (lf 95118293049483) (lf 12685090997) (lf 6241820701) (lf 3375457)) (node (lf 119309428007061) (lf 630857) (lf 66528037642343) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 64329148555315) (lf 16107044899)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3547567) (lf 14362124374))) (node (node (lf 11745222795) (lf 136901614297241) (lf 778327) (lf 3359083)) (node (lf 12550627475) (lf 56630687899719) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 8121131093) (lf 128654538260526)) (node (lf 96218744414351) (lf 48934106505241) (lf 3408175) (lf 15369764960))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354475212896) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 66526963769417) (lf 3162419)) (node (lf 44532435656719) (lf 1116994424628641944) (lf 12986944728738600517712) (lf 3375473)) (node (lf 8043618171440365453450) (lf 98531217821732469624815622) (lf 59930565173291) (lf 126454038577176)) (node (lf 7046832169) (lf 132505178579089) (lf 134706483601589) (lf 12214362166))) (node (node (node (lf 11208302727) (lf 136355146301546) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 136903761928345) (lf 3440961)) (node (lf 1220755) (lf 4094124061) (lf 133606435250403) (lf 3473785)) (node (lf 53328528777233) (lf 14027399305) (lf 7584194637) (lf 15369207836)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 136905573990584) (lf 123157785346106))) (node (node (lf 10403029131) (lf 133602945179827) (lf 1810525) (lf 3162451)) (node (lf 14429905043) (lf 21475328032) (lf 1612345848116297798) (lf 3539327)) (node (lf 434217) (lf 6241755211) (lf 1657386792527724592) (lf 14630469667)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 208914457788476) (lf 15436636262))) (node (node (lf 1171471) (lf 1499191) (lf 123709890928797) (lf 3539297)) (node (lf 50029725442059) (lf 1679561) (lf 66528037642281) (lf 131951059927056)) (node (lf 30239724199943) (lf 1504253957957566478) (lf 1666395641519685682) (lf 16644333688)) (node (lf 15906218125) (lf 14564384979) (lf 3293473) (lf 133055269191766)))) (node (node (node (node (lf 1597575) (lf 16107044965) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 136903762043093) (lf 3408183)) (node (lf 114908697059469) (lf 33539064422427) (lf 123709890961617) (lf 3506545)) (node (lf 846763051944411276) (lf 1035937878814244998) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 15637749927) (lf 132506252353681) (lf 1117027413064843444) (lf 123157516910646))) (node (node (lf 1368199) (lf 1080961228892078224) (lf 9150593986187843141784) (lf 3547567)) (node (lf 1466515) (lf 4094124061) (lf 1876069) (lf 3375485)) (node (lf 6509830169) (lf 1663051) (lf 132507057873069) (lf 133051376877596)) (node (lf 90068884532266470469812234) (lf 133605361377491) (lf 1990843) (lf 128655343566906))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 53332555816989) (lf 3424599)) (node (lf 14429905031) (lf 614467) (lf 127008828350631) (lf 10939924496)) (node (lf 1482915) (lf 14027432139) (lf 132506990739664) (lf 1876003)) (node (lf 4094042157) (lf 16443449557) (lf 3227907) (lf 16107724912))) (node (node (lf 3154239499) (lf 170427993702438) (lf 1008927827197264028) (lf 3359079)) (node (lf 10404368996933625331722) (lf 1876173) (lf 136905372803303) (lf 10200834072)) (node (lf 100617059377319) (lf 6510223437) (lf 16309313747) (lf 13087653934)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3326245) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 7583703085) (lf 136903762043081) (lf 3359035)) (node (lf 792713258540826760) (lf 1414162721943142426) (lf 15101296848) (lf 3424627)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 15906726059) (lf 100066027552796)) (node (lf 15637881001) (lf 50033618231379) (lf 206716307144808) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 51133398278219) (lf 3260741)) (node (lf 1253523) (lf 103916399665309) (lf 958565) (lf 3473789)) (node (lf 319523) (lf 6107521035) (lf 1080994217999302828) (lf 12214255651)) (node (lf 102815948431499) (lf 8929206032956583854226) (lf 133056612221114) (lf 14362001475))) (node (node (lf 86321394720907) (lf 4094074931) (lf 6510321749) (lf 3391835)) (node (lf 14563877013) (lf 1663171) (lf 127558852591782) (lf 9664225296)) (node (lf 1482925) (lf 14027432077) (lf 1085497268139327664) (lf 15436374118)) (node (lf 12684992683) (lf 16443416725) (lf 3449251) (lf 16644595832))) (node (node (lf 9731956871) (lf 101167352135846) (lf 794719) (lf 3211625)) (node (lf 14698127515) (lf 5839069255) (lf 136904835915945) (lf 102264782405656)) (node (lf 100617059360903) (lf 7583965257) (lf 66528306159669) (lf 11677769774)) (node (lf 97318524510375) (lf 66526963769431) (lf 3309867) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 97318524526737) (lf 136903762026649) (lf 3522875)) (node (lf 1204243) (lf 12550758555) (lf 63229100089443) (lf 3375481)) (node (lf 18143888220177) (lf 14564270279) (lf 1941613) (lf 117658213859356)) (node (lf 58827026571307) (lf 50033618214931) (lf 136905641107641) (lf 12482797626))) (node (node (lf 2885804043) (lf 63225878437907) (lf 12765570287955624935450) (lf 3359055)) (node (lf 1761433) (lf 103916332482716) (lf 2007269) (lf 3408255)) (node (lf 1368227) (lf 1053962173263995074) (lf 62129722499121) (lf 1597475)) (node (lf 129204361715851) (lf 7852433491) (lf 7315628093) (lf 15033983072))) (node (node (lf 112710479093899) (lf 16443187381) (lf 6241755165) (lf 3408225)) (node (lf 972878684850651272) (lf 11953940565911115726914) (lf 62129454243913) (lf 123154966773776)) (node (lf 1368103) (lf 5436432455) (lf 64329148424243) (lf 16107462768)) (node (lf 11879686285) (lf 1540282755513507922) (lf 3383707) (lf 15369683030))) (node (node (lf 11745222791) (lf 136901614280857) (lf 1843297) (lf 3391851)) (node (lf 14698111123) (lf 6912925767) (lf 9150634525732254580904) (lf 119856968712216)) (node (lf 8486285992611741450374) (lf 7583965201) (lf 8121131061) (lf 131953073193006)) (node (lf 792729753094504590) (lf 66526426882073) (lf 3440943) (lf 126458870415456))))) (node (node (node (node (node (lf 1138823) (lf 15436914790) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 53332287234073) (lf 3309875)) (node (lf 44533509398543) (lf 1116994424494424216) (lf 12986944728738600517664) (lf 3408241)) (node (lf 1286173) (lf 127008023060679) (lf 59930564976683) (lf 128653061865496)) (node (lf 11879653543) (lf 132506252353737) (lf 136905641074869) (lf 13087719478))) (node (node (node (lf 1171591) (lf 133057014022256) (lf 1171591) (lf 1171591)) (lf 132503030833297) (lf 8265118743802991411352) (lf 3473729)) (node (lf 10403094675) (lf 499771) (lf 8634112179769926238370) (lf 3539321)) (node (lf 6509830173) (lf 15638143177) (lf 7584194605) (lf 126454307012636)) (node (lf 58827831861259) (lf 120410953392339) (lf 136904768684216) (lf 12483076154))) (node (node (lf 10403045515) (lf 102816485367955) (lf 53332555817045) (lf 3277139)) (node (lf 1499271) (lf 175925887369248) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 1657386792259289136) (lf 14631067738)) (node (lf 8633913991695749628042) (lf 16443416787) (lf 3129438) (lf 15704342595))) (node (node (lf 1140973579) (lf 170427993702438) (lf 123709890863261) (lf 3162467)) (node (lf 50031738724379) (lf 1745097) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 56628540203047) (lf 1504253957957533710) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 1433647) (lf 14564384967) (lf 3178789) (lf 136353804124246)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 3288719377) (lf 123709622509769) (lf 3424567)) (node (lf 114908697059465) (lf 1414163272303001642) (lf 123709823844560) (lf 3539313)) (node (lf 990878240020267148) (lf 1646665) (lf 1630362445917274154) (lf 10469269532)) (node (lf 12416589993) (lf 1008921229187940496) (lf 2039929) (lf 12214640694))) (node (node (lf 1630343) (lf 1466419) (lf 9150593986187708924056) (lf 3178821)) (node (lf 1728659) (lf 499765) (lf 827491) (lf 3391869)) (node (lf 6509830161) (lf 6107537483) (lf 132507057627309) (lf 136349911810076)) (node (lf 102816082665643) (lf 8929206034056162730178) (lf 1925339) (lf 131953878499386))) (node (node (lf 13624369291) (lf 8929043885775664726162) (lf 6241869909) (lf 3473751)) (node (lf 963870386017157254) (lf 680003) (lf 127558852821190) (lf 95667175669776)) (node (lf 1417385) (lf 15906480331) (lf 132506990739632) (lf 1335397)) (node (lf 7315267629) (lf 14564368533) (lf 3293443) (lf 16241279043))) (node (node (lf 3154239495) (lf 12416639155) (lf 995415378645057692) (lf 3424615)) (node (lf 10537361555) (lf 1876181) (lf 132506789404873) (lf 10939990040)) (node (lf 127005338443943) (lf 7583965261) (lf 1099011914909499570) (lf 117659421818926)) (node (lf 1360113478899417102) (lf 66526426882133) (lf 3309863) (lf 126458467762266)))) (node (node (node (node (lf 1597587) (lf 16644874360) (lf 1597587) (lf 1597587)) (lf 3288670225) (lf 136903762043033) (lf 3391803)) (node (lf 936828446616682632) (lf 103916399583387) (lf 15101264080) (lf 3506547)) (node (lf 990895282651824268) (lf 7047094345) (lf 130307900137643) (lf 102265050841116)) (node (lf 15637749897) (lf 63227757764691) (lf 206716307144792) (lf 131953610063926))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 50033349713947) (lf 3293509)) (node (lf 12282175635) (lf 103916399599773) (lf 1876195) (lf 3539325)) (node (lf 352291) (lf 7181262859) (lf 1974385) (lf 12215148598)) (node (lf 129205167038635) (lf 1744981) (lf 7852630109) (lf 14362894422))) (node (node (lf 95117487743115) (lf 12148170901) (lf 6510321741) (lf 3490139)) (node (lf 12416393353) (lf 1728707) (lf 127008761233574) (lf 13087408144)) (node (lf 1876141) (lf 15906611405) (lf 1990771) (lf 15704342563)) (node (lf 11611234445) (lf 1761367) (lf 3482023) (lf 119861129461846))) (node (node (lf 96216999387271) (lf 136901614297269) (lf 6376087639) (lf 3309929)) (node (lf 102814874558611) (lf 6912811079) (lf 136905372803273) (lf 10201096216)) (node (lf 127005875364007) (lf 5436416017) (lf 7852679253) (lf 15369355310)) (node (lf 97318524510351) (lf 53332287348761) (lf 3326251) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 132503030849709) (lf 136904298930377) (lf 3350935)) (node (lf 3422773267) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 2214830105) (lf 15638012103) (lf 7584194667) (lf 119857237147676)) (node (lf 58827831877675) (lf 63227757748243) (lf 136904835801273) (lf 13087752250))) (node (node (lf 2885902347) (lf 92484965266054652776169490) (lf 12765570287405265141786) (lf 3408207)) (node (lf 14429905049) (lf 103915929829532) (lf 1892455) (lf 3441023)) (node (lf 1400995) (lf 1053954476615417994) (lf 62129454063665) (lf 1597603)) (node (lf 6862972516324592599178) (lf 6241853525) (lf 208914994790492) (lf 1876035))) (node (node (lf 95118293082253) (lf 12685058197) (lf 123709890978005) (lf 3440993)) (node (lf 1269787) (lf 1646787) (lf 66527500755017) (lf 15369109520)) (node (lf 30239724216359) (lf 6376005707) (lf 63228563054643) (lf 16241279011)) (node (lf 15906250925) (lf 1540282755513507910) (lf 3375385) (lf 126458199326806))) (node (node (lf 783705509597364358) (lf 136901614182553) (lf 53332555800609) (lf 3457387)) (node (lf 12550627467) (lf 5839052807) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 8486322021408760414342) (lf 62128917192777) (lf 112434528969722038816768052) (lf 133052584837166)) (node (lf 96768768688294) (lf 66526963769429) (lf 3457327) (lf 128657893703776))))) (node (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 3288719405) (lf 66526963769369) (lf 3326259)) (node (lf 44533509398537) (lf 1531963) (lf 12986944728738600452128) (lf 3457393)) (node (lf 33537319477275) (lf 127008023044231) (lf 58830516477995) (lf 131951596797976)) (node (lf 12416524455) (lf 123709085524113) (lf 1117027414004498644) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 9150593986187843240088) (lf 3506497)) (node (lf 14161191059) (lf 4094124085) (lf 8929260084949279064226) (lf 3187075)) (node (lf 2214797329) (lf 14564270217) (lf 110016382146554406048989228) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 133605092925651) (lf 1990891) (lf 15369453626))) (node (node (lf 11476787339) (lf 102816619585683) (lf 53332555817037) (lf 3342675)) (node (lf 1761415) (lf 21475229728) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 1384611) (lf 7315529805) (lf 132507057856689) (lf 15033172003)) (node (lf 1417261) (lf 14295916693) (lf 3162371) (lf 15705071722))) (node (node (lf 1140973575) (lf 20804198450) (lf 1008927827197329612) (lf 3309923)) (node (lf 50031738707979) (lf 1876169) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 56628003266567) (lf 1504253957554880526) (lf 16443662547) (lf 102266258800686)) (node (lf 26941189349415) (lf 118761685926086) (lf 3195173) (lf 123159932829786)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 7583703087) (lf 136904298930391) (lf 3473719)) (node (lf 114910844559503) (lf 1414163272303001626) (lf 123709823844560) (lf 3359091)) (node (lf 990895282651873428) (lf 5436416071) (lf 1630361895557480490) (lf 10940022812)) (node (lf 11879653513) (lf 1080978823225868432) (lf 66528306077785) (lf 15369420854))) (node (node (lf 13356032135) (lf 32439284441139) (lf 1794139) (lf 3195205)) (node (lf 99516339658901) (lf 499757) (lf 860261) (lf 3416479)) (node (lf 10625756950164750401552) (lf 7181279307) (lf 1080994218402152620) (lf 11677319203)) (node (lf 96218878664843) (lf 8043744303020015894674) (lf 1925307) (lf 133053390143546))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 6241869901) (lf 3490135)) (node (lf 1253401) (lf 811075) (lf 127558852821158) (lf 100065222246416)) (node (lf 1482921) (lf 14832771277) (lf 132506990543024) (lf 1876131)) (node (lf 7315365933) (lf 16443482325) (lf 3326211) (lf 16241942642))) (node (node (lf 9731956875) (lf 12416639143) (lf 6510338139) (lf 3457383)) (node (lf 10537361547) (lf 1026937276964864194) (lf 132506789404841) (lf 95667712540696)) (node (lf 100616656707719) (lf 5436448785) (lf 2007157) (lf 119858445107246)) (node (lf 1360113478899384334) (lf 48934106603545) (lf 3162411) (lf 128657491050586)))) (node (node (node (node (lf 873787397950750854) (lf 128658296356966) (lf 873787397950750854) (lf 873787397950750854)) (lf 7583703081) (lf 136904298930389) (lf 3440955)) (node (lf 936845489248256140) (lf 12685107371) (lf 123709823844560) (lf 3342709)) (node (lf 1269903) (lf 7047159881) (lf 15772442795) (lf 10469531676)) (node (lf 1400875) (lf 63228026200147) (lf 206716307046488) (lf 133053121708086))) (node (node (lf 1138699) (lf 63225878470707) (lf 12765570287955625001034) (lf 3342661)) (node (lf 1253511) (lf 103916332548268) (lf 1908965) (lf 3359103)) (node (lf 417827) (lf 129207314784459) (lf 62129722695761) (lf 12482723875)) (node (lf 102816082649227) (lf 5973385299) (lf 7852630077) (lf 14630469699))) (node (node (lf 112709673787531) (lf 16443154611) (lf 6510321693) (lf 3318163)) (node (lf 14563877001) (lf 1859779) (lf 1908841) (lf 117657408552976)) (node (lf 1876149) (lf 14832738445) (lf 64329148555347) (lf 15704809578)) (node (lf 15906218155) (lf 48934106587207) (lf 3514795) (lf 123159664394326))) (node (node (lf 11745239183) (lf 136901614297257) (lf 778331) (lf 3342697)) (node (lf 102814874558603) (lf 4899528711) (lf 136905372803241) (lf 13087473688)) (node (lf 127005338427527) (lf 7584096337) (lf 7852679221) (lf 126455514972206)) (node (lf 97318524477583) (lf 66526426882121) (lf 3359023) (lf 15033213024)))) (node (node (node (node (lf 4765048839) (lf 131957099724906) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 123709622395033) (lf 3375425)) (node (lf 5570256915) (lf 1548349) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 53328528777241) (lf 14564335817) (lf 7315742797) (lf 123155772080156)) (node (lf 32438747488267) (lf 63228026183699) (lf 136905574121688) (lf 117660227125306))) (node (node (lf 5033385995) (lf 92487031301390908245950482) (lf 14832853203) (lf 3457359)) (node (lf 1499283) (lf 4094042145) (lf 57731273482279) (lf 3473791)) (node (lf 1466531) (lf 1679437) (lf 1657386792527921232) (lf 14362001443)) (node (lf 8633913991695816810658) (lf 7852499029) (lf 208914994790460) (lf 1597541))) (node (node (lf 112710479126669) (lf 16443220149) (lf 123709890977997) (lf 3490145)) (node (lf 32437539397651) (lf 1679555) (lf 66527500754985) (lf 126453501706256)) (node (lf 56628003282983) (lf 5436432399) (lf 1666395641519816786) (lf 16241680498)) (node (lf 12684992653) (lf 1540282755446358086) (lf 3162395) (lf 128657222615126))) (node (node (lf 1187857) (lf 833265998702641304) (lf 53332555735073) (lf 3309933)) (node (lf 14698111115) (lf 6912794631) (lf 1925227) (lf 10201374744)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 136905641320661) (lf 136351119769646)) (node (lf 96768768688270) (lf 53332287332377) (lf 3506479) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b32415c3ab07cd 0xd82416c219041e 0xbba417c37708e6 0x20b42a24831863e) (w 0x19ae35c866a9067 0x200a41ac6a10bf5 0x187a41bc7fb09b2 0x176431448398d72)) (q (w 0x20ee350869e8c53 0x864163483d8c46 0x210625184cc907f 0x1972421c6b90bed) (w 0x1a7e34f865d8d42 0x1642422c5950912 0x1adc2e2484789b2 0x1ae434d48498bb6))) (q (q (w 0x213635c86589097 0x1964427c6b90d6d 0x214e24488518b8a 0x19ba309c6b90c25) (w 0x215e26488558baa 0x1714427c84f0d35 0x216e34d859290b3 0x18222fbc8390bed)) (q (w 0x62c27e484b9096 0x21761a5883089fb 0x1adc42fc6b90d05 0x218e0dc820290c3) (w 0xb1a432c16503d5 0x1b042e24867841e 0x17142ec86c290d3 0x20ce26c883290d7)))) (q (q (q (w 0x180a436c1a103d9 0x51411f85e50d4e 0x21be15282c08c07 0x83c438c1eb0bee) (w 0x82c271854090e7 0x8e01180348417 0x153243ac6130c3d 0x5d4267487789d6)) (q (w 0x21ee21085a490f3 0x196a43ec41f0929 0x1db243fc6ad0d5e 0x2ec3c348818176) (w 0x1d0400b48838172 0x1e400b48858f6a 0x221e3b287850e6a 0x189c32fc6610cbd))) (q (q (w 0x18fa444c4870c4f 0xe1424a488b8d12 0x19063308640911b 0x174c30645ff8bfe) (w 0x1ab43578620911f 0x194635c86509123 0x18522ebc5d70c31 0x175c32a46198d5e)) (q (w 0x1ee43a280168baf 0x224e32886aa8e8b 0x1d263a487bb002d 0x1ce63ce8739002d) (w 0x18da44ac0ed01de 0x225e2f582db0ba2 0x184235ec6bd0b89 0x11e43ea486b90d6))))) (q (q (q (q (w 0x17542fe489988ee 0x11cc23c87d69137 0x1d3e3a78016913b 0x3fc00b489f85de) (w 0x1d043ea88a181f6 0x228e23b84790f6a 0x1652452c6b90c11 0x229430f48a7907a)) (q (w 0x22ae350864a9153 0x1a6c324c6b90c91 0x1e1439a8016915b 0x17f434486be8e6b) (w 0x22be0f785fd8b8a 0x7fa300c5d90c01 0xfcc3cc48b1835e 0x1ab2459c78b0f0e))) (q (q (w 0x1d040ac48b58d5e 0x18b416d47418fb6 0x5142e885ea916f 0x17ae03c81188ba3) (w 0x1d12313c6270589 0x22e608080fd01f2 0x9ac14786190c15 0x22f635c863a9177)) (q (w 0x1f72329c6af0ca5 0x183245fc7e109d6 0x5d41014835906a 0x230e1cc87ec9183) (w 0x20e435b48c59036 0xac441cc5c5058a 0x1ea41518724918f 0x232e15887109193)))) (q (q (q (w 0x1352466c2b10e4d 0x5a467c2d105ae 0x1ff2468c7310ed6 0x4ec0bd48d38936) (w 0x153419084fa82f7 0x198436048d58a9e 0x12dc25d85a08d83 0xc7c192855091af)) (q (w 0x236e2ea868691b3 0x23763b683f30efd 0x237e38f84510fcd 0x238625c83510a65) (w 0xa4233cc6b90cf1 0xa02471c2ab0342 0xb1a140c283029e 0x1a843494283841a))) (q (q (w 0x239623b87e68d27 0x8a2347c6b90d1d 0x224416146b9831a 0x23a634d859691cf) (w 0x23ae06380c1002d 0x1a72476c4b90a61 0x21d414748ef916a 0x23ce35385c691e3)) (q (w 0x23d60a280030bca 0x1a420d1c19b0346 0x212c2ca46918d5e 0x8142a748f784ce) (w 0x23ee0d081f091f3 0x23f60f685f70589 0x171e2e485c70005 0x16fa2e4c8b50d09)))))) (q (q (q (q (q (w 0x15c42b148ff8ade 0x9a442585969203 0x240e0e881c29097 0xa42482c6af0bf1) (w 0x11cc400487590ea 0x2426239878a920f 0x186a472c47311c9 0x59426445d98bb2)) (q (w 0x50425a84a68c37 0x242e30986aa894f 0x15342a783210719 0x243e26c8596921b) (w 0x189231dc85f0c75 0x1592343c6870baa 0x11c08c485f846e 0x1a2433e49118096))) (q (q (w 0x244e0c281fe8cfb 0x143248ac237051d 0x1abc33d49178342 0x246e23987489233) (w 0x19ea48ec5d90519 0x146c2a5467b920a 0x190e3538642920b 0xb6c1d0891f8c5a)) (q (w 0x248e26b84c29243 0x24963bd820d0dc5 0x2492493c1e5041e 0x14742e14925905a) (w 0xea61d484409253 0x150a324c6490d05 0x1a84336492b8a3a 0x1a8622f82ee8cdb)))) (q (q (q (w 0x1502496c45d0919 0x140e0f584c50a06 0x152c2a7819109f5 0x102420682ee925f) (w 0x9a441a81ea9263 0x24ce20e82ee906b 0xbba49ac34b0925 0x96c2c449378786)) (q (w 0x1a8249cc59f0b4a 0xfec2ca493b88ba 0x24fe26b85a4927b 0x1a0c2fd866f0a05) (w 0x183c2ed85d30baa 0x136413486090c1a 0x64c27c450382ca 0x140a0c9c59f0b46))) (q (q (w 0x6ec10145038422 0x175633e850c8ba7 0x176e37b86ed002d 0x1faa2fdc4770e89) (w 0x23cc316460988ee 0x23d2306c2db0006 0x1fd2307c22f046a 0xf0c248462d88ee)) (q (w 0x51e0a380168cdf 0x24e2376c38505dd 0x462479c59f0976 0x11dc3c4494180de) (w 0x251623b86fa9287 0x251e24a834f0921 0x252617182e90852 0x22124a5c4790fb5))))) (q (q (q (q (w 0x225c0a2494d88f2 0x124c18f8490912f 0x254623c87b4929f 0x254e22e845f05de) (w 0x1b5a4aac4790fbd 0x11e43b6495788f2 0x256e23c87e092b3 0x1dba4aec3210929)) (q (w 0x170a4afc76d08ea 0x12924b0c51d08a2 0xc6c18444a5896a 0x189e313848492c7) (w 0x11a623482e908d5 0x11ae13388a9058d 0x1652454c3810925 0x15c4427c5c5109e))) (q (q (w 0x259e428848492cb 0x10dc4b4c6530d75 0x11bc224896b8b8a 0xcb4199860c92db) (w 0xc8418c84d292df 0x25ce15882c292e3 0x14c2453c8a70585 0x1474284453186aa)) (q (w 0x25de275855092eb 0x25e61cd83930c19 0x25ee20f841905dd 0x8144bec4d70aa1) (w 0x24ce20b893292ff 0x14c2376c37f0dd9 0x26062a8854b03ba 0x23642a6852d05dd)))) (q (q (q (w 0x25c01080349307 0x112421d49858132 0x244e4898202930f 0xdf626d837d0a7d) (w 0x46226dc3770a85 0xddc243498981e6 0x21ae43582669317 0x1a2435fc6bf0b89)) (q (w 0x1974242463f8c7e 0x13bc267464b8c96 0xdc4244417182e2 0x1714360864e8cbb) (w 0x1b0617d83dd0d13 0x259a4c6c6bb0b89 0x11244b3498f88ae 0x1ab435786ba9323))) (q (q (w 0x16f44c9c5c50d77 0x18de31b82da932b 0x133a4cbc6ab0b7d 0x22442e14999805e) (w 0x1adc42684829123 0x193e330864e8d6f 0x1aee2e286bb0b85 0x1b0a426c36906c1)) (q (w 0xa4e2e282930bb2 0x22824cdc30b07cd 0x1842450c7310ed6 0xaac38846118c56) (w 0x267601683e68c57 0x266a4cfc2ab051d 0x103c246499b933a 0x216642c88469343))))))) (q (q (q (q (q (q (w 0x12324d1c2fb07b1 0x17124d2c35506a2 0x1364261486190c2 0x133c0c385a4934f) (w 0xddc241418789e6 0x18c631882da9353 0x1ab4357865b1351 0x14fc2e485bc8cb7)) (q (w 0x133c01783088d5b 0x13f426a49a9899a 0x1abc4c644fd899a 0x1abe14886158c2a) (w 0x121a4d5c4eb0b3d 0x1cc447549ad8cb2 0x103c4cd47318ed6 0x26be2b785c091d7))) (q (q (w 0x125a4d8c3690925 0x2f421649b386d2 0x18d416d442d87ce 0x13240c084e88c6b) (w 0x1adc2e241818986 0x26d61ea88808d6f 0x195248fc91f05b5 0x21643bd46558cc2)) (q (w 0x10244cd46618eee 0x185630a828e936f 0x10e2428c851090d 0x12524b4c5c512d2) (w 0xd824dcc4930792 0xbec41749bb85f6 0x26f6275854a905f 0x129a4dfc15b0989)))) (q (q (q (w 0x62401144a785ae 0x6260a084a48047 0x5e2127c13f049d 0x4ec0bf41798276) (w 0x129625d858682ff 0x16221d7c2d5075d 0x50425445878976 0xc2616883088953)) (q (w 0xeca126c13f0499 0x4f40de43b385aa 0x6fe09e81be837b 0x7020e1c13d0385) (w 0xb541d641c1827a 0xec616a83b0875b 0xc2a0bec13b02f9 0x4fc125430b85a2))) (q (q (w 0x162625d858a8497 0xcf20e2c13d0389 0xb4c19d433d85a6 0x162e169885c8677) (w 0x14ca27cc4b709f1 0x12e429745338972 0x13ee25b84fa8a5f 0x258a42ec13d1205)) (q (w 0x4d40d4490385a2 0x139625784e48353 0x6aa181c2c90605 0x12bc27341ab826a) (w 0x13a625784e889cf 0x8fa2bec4b30af9 0x4dc11e423f826e 0x149e2588526847b))))) (q (q (q (q (w 0xe8a1d0c2cd0741 0x4d40d343a3859a 0x5a60998168834f 0x127224fc139093d) (w 0x4e4250449d8272 0x174e03c85d28943 0x180a4b1c46f130d 0x118c2484603826e)) (q (w 0x68e09a81a2930f 0x26424b7c2cb12dd 0xb344bc49c188de 0x17362e6800292f3) (w 0xa2e7c5cf0005 0x17940a240038b96 0x17962f381448b97 0xb6a0a2c5e90289))) (q (q (w 0x18cc16d45e78c5e 0x171636185c485b7 0x177a2f4c6a70cc9 0x1a9c2f745df8d4e) (w 0x179635485e48bdf 0xa2f3c6a90bcd 0x1a6431840038d32 0xb6e34082da8c5f)) (q (w 0x17322f1c6570bc5 0x195c31a45cd8cae 0x17d630e85f48c63 0x173a303c61d0c0d) (w 0x4ec00b45cf8c3a 0x52e0a580168277 0x5a0a0c141002d 0x4f400b41318262)))) (q (q (q (w 0x4fe09f8016827b 0x5a0a4c149002d 0x1d4c00b461d8e9a 0x18d63af80168c67) (w 0x5a32bc75b002d 0x1d8c00b46658e1e 0x1a663ab80168d03 0x56200bc6cb002d)) (q (w 0x3c0ac40098012 0x4e0098158801f 0x127a0acc73d02b1 0xb3c24e449f859e) (w 0x128616784a0893b 0x127224fc4ad093d 0x12b4250449d895a 0x1a9e3e0874e8943))) (q (q (w 0x12a2354c2d70311 0xb5c0a044a9896a 0x4c639d81308283 0x56230ec7bf0c39) (w 0x1f0c31941598f82 0x18d63e786348c67 0x199232bc7cb0cad 0x1f4c34046658e32)) (q (w 0x1a663e386988d03 0x18c200bc6d5002d 0x26ea1f6c3f707da 0x147429f46c38662) (w 0x169c3bc84d90d97 0x10ec329863c8e1f 0x1de41b483310d86 0x1c4407284950b4e)))))) (q (q (q (q (q (w 0x18f622183c908c6 0x1b0a39ec9b10e1d 0x13ec2a8474d86d2 0x24bc47681dd029a) (w 0x1cf43bd874d0e9f 0x18f435f888b11b6 0x1dac3ba82ef0efe 0x1d9c2d387790ede)) (q (w 0x18f63bb876d12be 0x1c4439ec0e5133d 0x18643a6848d08c6 0x105c35f898d1116) (w 0x1ddc3b6895f0c7a 0x1dbc3b5877505de 0x1d9c11685a70ef2 0x15b43ba82ef136e))) (q (q (w 0x169c3b581890b56 0xf2c1e784908c7b 0x1dac3ba82ef0c7a 0x18f41e0866e8c7b) (w 0x16a43b5877505de 0x3c004813e8c7b 0xdfc387877a8cdf 0x1194249870f86d2)) (q (w 0x236c30c873d0e22 0x8b423b86bf131a 0x6242b685ab0ece 0x169c3b7863d0ed6) (w 0x110c24947538eee 0x1d6e23b876e8eaf 0x1c423afc2a30585 0x110c232843901ca)))) (q (q (q (w 0x236c32a870f0926 0xe443bf86bf10d2 0x1d4c2d5876708ee 0x1dbc31e87770efe) (w 0x1d363a684928e1f 0x186439e871108ca 0x257c35f898d1116 0x1d9c4a3840f0eda)) (q (w 0x1ddc2b685ab045a 0x1dbc31e876b0312 0x62638785a70ef2 0x25aa3a9c6531319) (w 0x123422187638662 0x64c1c8847706fe 0x169c3bc863d0eea 0x26de05683ae92d7))) (q (q (w 0x1c3c0c4896b081e 0x6263b7863d05d2 0x1982387c9470c79 0x211a330c37f08ee) (w 0x1dec155896111de 0x1dd423289810e22 0x211e3bc86610eee 0x258626e84df112d)) (q (w 0x13ec33088470925 0x16ac2c48767029e 0xba43bf870f07d2 0x15bc2d3876f0c7a) (w 0x9406644fb8312 0x18ae31585c08cc3 0x222c3a6844308ca 0x257c42486bf0d56))))) (q (q (q (q (w 0x1d9c387840f0eda 0x18f43bb84fb0b56 0x15bc2d387790ede 0x212430f41898312) (w 0x18f6430854289f7 0xf6a387c28b0a19 0x6223a6c595115a 0x37408c41898b52)) (q (w 0x10ec456c063108f 0x21a4445865506c6 0x23b24afc3310d7e 0x25ae2a5855103ba) (w 0x1dec4ba867d0d7d 0xabc2e849bb8ef2 0x27161b484949387 0x3944e3c7530875))) (q (q (w 0x1d9c22184630e22 0x224c21d49c98662 0xaac22880e50b86 0xd8417884fc9397) (w 0x21a44dd86410932 0x261c49989cd8eea 0x14744e587111362 0x272419887670ef6)) (q (w 0xbbc2d585a90ede 0x1de40c4876b0eea 0x15fc4d549878b4e 0xbf4179860c939f) (w 0x464020810c93a3 0x113c4bc49d381de 0x46406e843b087a 0xbf4179806300ca)))) (q (q (q (w 0xe2c1b083630d9a 0x1cbc3b9849306d2 0x263443486530c82 0x261c24884090eda) (w 0x169c3bc83311392 0x16ac3b5877505de 0x1dbc23b85a90ede 0x218429f49878b52)) (q (w 0x275644882c49393 0x444051825d0161 0x18fc1b1425d821a 0x275e23288a88c7f) (w 0x165a4ecc4fb058d 0x81426b82c7107a 0x23424edc54f0a96 0x277600780130012))) (q (q (w 0x277e26b815b09a5 0xbcc4bc49e185e2 0xbcc4bc83da93c7 0xd8c1b0801d00ca) (w 0x21a419886410c9e 0x1dcc1b483810d9a 0xfa43bc833f0e5e 0x27961bd8542803b)) (q (w 0x279e2d383310ef1 0x1dec35dc51d0d75 0x279c4e349e98ef2 0x119438880e50886) (w 0x271e4c385ab0ece 0xda41bf83311399 0x169c3bc89870312 0x1db24e3c9c70926)))))))) (q (q (q (q (q (q (q (w 0x271c4a3840f003a 0x260200ec5a7130e 0xcc44e549cd89d6 0x1c444e6877b0a3a) (w 0x1de43ba849308ca 0x146c10289d493cf 0x2756275854b0aa2 0x1d9c4e3801d13cd)) (q (w 0x261c0c485a70b56 0x62628e863c803b 0x7431ec5a90edd 0x742d4875a803b) (w 0x261e20b89ce803b 0x271e03382ff06c9 0x17024f3c6290585 0x195434549eb9326))) (q (q (w 0x1a2e198853f086e 0x130c21b86550ce1 0x1de424d833105f6 0x27b628d854e8ce3) (w 0x22d44f7c2050b86 0x27aa4f8c98d118e 0x16f24f9c7670556 0x22d421b855f0a02)) (q (w 0x27ce2b889f28a03 0x1254221836912bd 0x110c4f985af0ef2 0x1dbc23187110792) (w 0x743be877f08ba 0x1d6c3b5877505de 0x1dac3ba82ef08ba 0x1d9c072896892bf)))) (q (q (q (w 0x1a2a4fac39913e7 0x125428e844306d2 0x1dec4fa85af0ef2 0x1a2e1cc87110886) (w 0x1ddc4f985af0ce1 0x1db41cc868b1356 0x1dbc23187110886 0x135c00e877d08ba)) (q (w 0xf241e7895f0b3e 0x19c63b5877505de 0x170439e855b0871 0x1aac30c86530d17) (w 0x3941558849131a 0xd824f9c7670e7b 0xcc44e2853f0c76 0x27cc2d787790a3a))) (q (q (w 0x1c4400e877d0ef6 0xf9c178859f09ae 0x27d62ad85c093e7 0x19c44f989ab11d5) (w 0x1dbc23183c30886 0xf241e7895f08ba 0x1d6c3b5877505de 0x1dac3ba82ef08ba)) (q (w 0x257e013813a8ce3 0x27ce17e82f312dd 0x19fa4fbc6310ce9 0x73e0e785270c62) (w 0x149e2f2867309c9 0x23422f2c38f0919 0x2562339c99d0152 0x19c4248467f8812))))) (q (q (q (q (w 0x1494291889693f3 0x744b2877c93f7 0x27e44fec3e90efe 0x27fe15288a693f3) (w 0x1dd4177867f0921 0x19fe4fc86710ed6 0x12424fcc4eb1351 0x1dd41778a01882e)) (q (w 0x19c633f86710ed6 0x1a2e22880e50d15 0x432501c9470ce1 0x2940584a0581a6) (w 0x2812052c1150222 0x135c2a54a0781e2 0x27f64fe8a029413 0xc0e2f386390605))) (q (q (w 0x27722f3c39107cd 0x247c1d146398eea 0x10dc1ad84828747 0x22ac329865f07b2) (w 0x247e35e898d10d2 0x247a4eec3770d6d 0x89431c4a0b8732 0x283e09582c2941b)) (q (w 0x1272508c4e30b25 0x94c2b0859309b2 0x18c43338a11028a 0x16f42e085250a46) (w 0x20ec45a840307fa 0x1af44c689dd0d26 0x14742de4a138ae2 0x11242b88a13142b)))) (q (q (q (w 0x1cbc3bf898d116a 0x179a509c7730ed2 0xeca2f3c43705e2 0x237250bc3e7015a) (w 0x237620386ef136a 0x13b426649b58efe 0x135c4824a19860a 0x20ec2b885910b7a)) (q (w 0xda44c688b50d7a 0x26d4434865f0906 0x1124509877b0efe 0x286e18284cc9427) (w 0x152a50ec5a70ef1 0x277250fc31d0632 0x169c3be4a21936a 0x146c1dd85bc9447))) (q (q (w 0x27c1b8836b0746 0x22d432f843b0906 0x1d8c4c688690ca6 0x1dcc51187790662) (w 0x288a512c3d50ed2 0x28242c84a279426 0xdc41b583a30776 0x10ec241809f06d2)) (q (w 0x21a441d86530cbe 0xcc43b186bd131a 0xf545128a270ef2 0x284c3bf87690ee6) (w 0xeee510877b136a 0x127a504c2fd07b9 0xf41b3850f05f6 0x199c50485c70072)))))) (q (q (q (q (q (w 0xdc41b58631116e 0x190432f843b0906 0x21a445586531232 0x1de419886bd131a) (w 0x247c1cd83931446 0x1dcc1dd891f8eda 0x26d4509872f0ed2 0x16a43be43bb8892)) (q (w 0xd3419e49b58ede 0x1dfc4b289b49427 0x2841d043bb8776 0x16fa4dac5610abe) (w 0xd0c2844a21854a 0x174433b43438692 0x288e2d6876e8693 0xeee3bf88dd0775))) (q (q (w 0x133a46ec5711429 0x124a512c4d5063a 0xa242e04a278dda 0x194c45a85630872) (w 0x110c35e898d0d26 0x1dac1748a268513 0xeec3b88a298eea 0x110c230862a9457)) (q (w 0x28b6192896a8c57 0x28ac33f8385091a 0x28ae2d683bb0ee2 0x28ac3bd851d1441) (w 0x22d43bf877d0ae2 0x18ac2d68779131a 0xeec3b8898d116a 0x18ae3bf877d0ae2)))) (q (q (q (w 0xe644fe8289129d 0x1df42b8862b0ede 0x1db41dd87710efe 0x85c43742898ece) (w 0x28862d482888c57 0xa22515c2a51071 0x28b424a4a2f8b4e 0x1dd43b586ed05c6)) (q (w 0x1dc4144801d05ca 0x10ea518ca2f0776 0x27a4198851d0e1e 0x1dbc3b38a2f0ef2) (w 0x263448c86531442 0x253a387ca310ef6 0xa2400e870f0886 0x154a144c3bb0ee2))) (q (q (w 0x28a4338470f8a36 0x1dbc1cc876293d3 0x1de44f4844308be 0xeec3b886710b5e) (w 0xa224f4c77d0eda 0x16c41444a218b5e 0x1d8c2218a269453 0x1de4514876f0732)) (q (w 0x1dac4f482e51442 0x1db41dd87710eea 0xa224f4c77d0512 0x27a64f48a218b56) (w 0x27f61dd89fd0ee1 0x110c46e85af0ef1 0xeec3b889fd129e 0x1dec4c688b50512))))) (q (q (q (q (w 0xa263bf877d13d2 0xa224f4c2fb07b9 0x14743bc42899442 0x27f2510c5a713fb) (w 0x20b43bb85431082 0xe1c19083191066 0xb02419c01d06d2 0x15ec2bc89fb042e)) (q (w 0x14fa4fec5c30b82 0x1242514c36d0a46 0x28c65138a2f8812 0x1244519c3e912c9) (w 0x1dfc3be83bb0ee2 0x118446589ea946b 0xeec3b88a350886 0x27ae3bf877d0ae2))) (q (q (w 0x28de1728319142d 0xc161728305142d 0x119433f8a370929 0x28cc45a85c11196) (w 0x27ac51a8443131a 0xa243bf877d0ae2 0x20ca33fc3bb0ee2 0x22343bd849510c2)) (q (w 0x19fc00e840d0efe 0xa261dd87710512 0xeee17184ed12d5 0x198a071c0e312f1) (w 0x27541b4848713ce 0x1bc09486cc8cff 0x220408c87310dde 0x27dc27347318eda)))) (q (q (q (w 0x60c18b845308aa 0x14fc2a184870912 0x1afc43488db0cbe 0x20ce3bd83770a3a) (w 0x1102430c5b50a11 0xba41a6893907c2 0xeec2a5896b1352 0xd3625484eb099a)) (q (w 0x26ac49c83c50881 0x12241b083e90656 0x1afc434888b0cbe 0x22841a6836909d6) (w 0x133c266802f05e2 0x1dc4144877509d6 0x12f4419876b0952 0xa242c687690ee6))) (q (q (w 0x1db21f0c7790ee2 0x1bc17d88d10182 0x19d408c8181004a 0x1da43b984530c62) (w 0x1b341b5837706e2 0xfd4377483386f2 0x234406080b30eda 0x232e08c802500de)) (q (w 0xa242c6883312ce 0xde436686bd0cda 0x115c15589f09067 0x1dec41980f30e22) (w 0x972468c36906ee 0x274c4408441078e 0x1f417d832b0082 0x18c012836506c6))))))) (q (q (q (q (q (q (w 0xcae07981191196 0x121c24484570e22 0x21a4445865f11a2 0xf843bb849b0d7e) (w 0x1dbc3be85b10ece 0xf8651187790ee2 0x1cc41a686c10eed 0x1dec092871101e6)) (q (w 0x1dd41b4848106ee 0xd921a6c76b0512 0xbc408c86c180c6 0x13ac38884cd01e6) (w 0x18c08c4881824a 0xbc401783651142 0x14fc26b84cf099a 0x236c440877b0a3a))) (q (q (w 0xa2435f88819116 0x27564f4873091a3 0x1c42195c0f30656 0x22ac445832b024a) (w 0x23443bb86bd0d7e 0x1dc43b783e1069a 0x288c3bc876b0952 0x133401781788657)) (q (w 0x3143b2434d899e 0x27343bd43e1846e 0x23463ba836906ee 0x21a432f8881090d) (w 0x234414487790d7e 0x267a440c4430512 0x3cc3b3871107c2 0xf8606e81011142)))) (q (q (q (w 0x263430c84871066 0x2752419c8690cbe 0x1204092871101e6 0x46417d86c09143) (w 0x20cc45083e10e62 0x1afc45586191116 0x1ddc24d86bd131a 0xf8622187791102)) (q (w 0xcaa360c3e90b45 0x1dac51184a907c2 0xcae3b787710efa 0x152c0c68a0d0719) (w 0x13d417743e18a9a 0x104c20582ee9067 0x22062788a1a8817 0x228622983eb0905))) (q (q (w 0xc6e266831b1351 0x108e211841b05dd 0x26ac468c3cf1271 0xd3c418499f89d6) (w 0x13d449c48318792 0x14a42a549d585ca 0x27ae278893893d3 0xb0a4f8c18d0c71)) (q (w 0xa9416249f7854a 0xd6c43089b4858b 0x24e21adc18105f6 0xcaa430c2e50642) (w 0x218424a4a1b8922 0x286c22f86710eea 0x286e144832b0ede 0x288e35e86930abd))))) (q (q (q (q (w 0x1332519c49b1245 0x14743bb853f09ae 0xf743bd82f105f6 0xfa424983690dda) (w 0x1a0c20b876b0eea 0x1de4434864f1092 0x117c144840f0eda 0x1dd449985ad0952)) (q (w 0xa2450d876f0ed6 0xbf41ef432b8656 0x12742b2809d12de 0x199c1cc872f097a) (w 0x1da43b9832d0c62 0x193c32a86930872 0xfac43486bd12da 0x1df41cc8a0b07e2))) (q (q (w 0x1dc4195844909fe 0x14ac0c386389437 0x161417483e10a22 0x13ac4d589390b4a) (w 0xe4433946398eea 0x1cc406e80ef0872 0x196432a8711090e 0x112442488690e7a)) (q (w 0xcac3be86738eda 0xc1431c877b06ee 0x10bc1448a1b0eda 0x16bc3b387710656) (w 0x18e617d83de860b 0xcac434864f0732 0x232c4e047118efa 0xe4421c80dd0e62)))) (q (q (q (w 0x1dec36689d51336 0x1dac339837706f2 0x21a432a82890eea 0x1ddc388876d0efa) (w 0x1d9c182832b0892 0x19c2182c7710b5e 0x280a338c2e505d2 0xa24338877513d6)) (q (w 0x1dda388c3050ce7 0x21a432787110c72 0x18e6195877d0732 0x1dd449c831d1405) (w 0x1db4338842f142e 0xcac18282890c72 0x14742ab86ac860b 0xcc43bd89bb06ee))) (q (q (w 0x1df419584490ec6 0x147c306431d8ef2 0x142417f82f5007a 0x1ddc24d84c30a1e) (w 0x24644b1831d09d6 0xe5c1cf86550cda 0x1d8c43486bd131a 0xa2439787690ee6)) (q (w 0x11243bc83310efa 0x1dea18ec4d70656 0x16f428d851d07c2 0xb94174856f0b0a) (w 0x1aac49c859f0b4a 0x1de414487751092 0x1dc418e832b0892 0xf86339831d860a)))))) (q (q (q (q (q (w 0xbc417d8a170ed9 0x130c26b88f28b0b 0x126c35e866d0b0a 0x1df421783e10eee) (w 0xa2419583050ef2 0x2702182c31d0ce2 0x1db420a86ef0256 0xfa43be82891416)) (q (w 0x1dc41958449060a 0xf861cc89a2863b 0xfa4434864f07b5 0xc74207876d0732) (w 0xcac3be83050512 0xc7637689e8860b 0x1702195c68907c1 0xc7c1dd43e191ce))) (q (q (w 0x258c06e8730885f 0xcc443489c10caa 0xc141ea85a70ef2 0xc122c2c3e90ee2) (w 0x161448f46398b4e 0x1cbc3b487730892 0xfa43b883050aaa 0xddc36545858c7a)) (q (w 0x16162c283048ce7 0x120c2de83691209 0x1a2622486590d56 0x13ac4d5856f1092) (w 0x161414489dd0ef6 0x2872356c7710892 0x1dec34186cb8ce6 0xa2426b84eb1092)))) (q (q (q (w 0xd82388c771060a 0x27c1d183710622 0x1d8c28f8963076e 0x16f42d387790662) (w 0x190432a859f0ade 0x1dcc42488690d56 0xa2418285550ed2 0x1ab43b884490b0a)) (q (w 0xe444cd46ad8e22 0x1dea398c7790ec6 0x212434187710d96 0x1cc2365c30509ae) (w 0x1dac36584f50b4e 0x11242c28289060a 0x1ab6356876d0ee2 0x167c2b78a210b79))) (q (q (w 0xa2418285850d5a 0x212435587710892 0xedc18883a28d97 0x2832398c48306c2) (w 0xde42a986cd031a 0x258c04f873106d2 0x1de419887630a3e 0x146c365877b0c72)) (q (w 0x16942b785810b7a 0x190432a86ad0b3e 0x212443486590d56 0xc142aa87690ee6) (w 0x1dc422485850512 0xe400d860c8d5b 0xe4c1cd837106d6 0x1d8c361896306ce))))) (q (q (q (q (w 0x195432084490662 0x131c50e82fb10d2 0x1af43bb866d05f6 0x1da43b984d70e22) (w 0x131e3b883050e5e 0x16162c2859f0511 0x1a242a583d71099 0x112435585bd0a36)) (q (w 0xcc43b1851d0ef6 0x15bc2de86390ef2 0x21a435586410b0a 0x131c3b884491092) (w 0x131e182863d0d5a 0x152c2a8852b13e1 0x7420e895c8b0b 0x18f61448305098e))) (q (q (w 0x1de2344c4a31101 0x1aac2de851d0c72 0x18f42cf856f1092 0x131c182801d083a) (w 0x16144b546398512 0x13d42cf85a50b02 0x1dac31c877b0dda 0x107417186710eea)) (q (w 0xa242638305003a 0x18e622184908b0b 0x131c00e841d0b0a 0x172a144c289060a) (w 0x1a2a182c4a10bd2 0x14a417744c78556 0x13dc275817a8b0b 0x17602e810a8c7b)))) (q (q (q (w 0x1582345c3f507b5 0x1702356c5770462 0x1a7c24246cb8ae2 0x84c10b85d08d3f) (w 0x137c0b084c48d9b 0x1cbe26b84d28e23 0x462398c18d0aa1 0xc54261404d809a)) (q (w 0x133419284fc8e7b 0x1da634d85908ecf 0x158a34ac64f0d29 0x9f42d2476b8ade) (w 0xe641ed477389e6 0x1dee2b888a68eeb 0x18da426c5d70521 0xbba11ec23d0c0e))) (q (q (w 0xd542a54607879e 0x13ac266488185de 0x24162d489389197 0x168248fc3cb0b0d) (w 0x2fc127425f84be 0xcd42e6424f84e6 0x15ec2bc89fa866b 0x257607687349273)) (q (w 0x1bc203ec1e500f9 0x12c09e49a38176 0x112444482c49377 0x22cc20389a29113) (w 0x21ba459c47b0f32 0xcc421d44fb89f6 0x138427189fa9347 0x2576077895c93d3))))))))) (q (q (q (q (q (q (q (q (w 0x259a4f5c6871255 0xab416149f1880e 0x81c10485ca9407 0xa9443a82c49417) (w 0x119423182ee941b 0x81c10481449437 0x1d603a8200943b 0x7fa510c22303fd)) (q (w 0xf243504a35843a 0x80442e82028d43 0x105c18e89329473 0x28ee1118200863b) (w 0x153a51ec16d099d 0x3c408c4a3f8a26 0x26de1e089b69483 0x10aa521c3310a1d))) (q (q (w 0x2612213c42705ca 0x10ae04c81950652 0x7f24c2c18b02f9 0x77c0304a4582da) (w 0x1e5a0efc10d021e 0x238a523c7930b4e 0x242c4944a4981ca 0x167a485c2ab11c6)) (q (w 0x8dc2b048d191a2 0x135c0ad884a9497 0x2352425c4cd09aa 0x142a526c14d043a) (w 0x19f42a084c503ce 0x7b2527c8db10aa 0x293c3594a518c02 0x293e2d887a28d67)))) (q (q (q (w 0x1ec44e80c11235 0x16b451c4a5380f2 0x3fc48d81010056 0x294c44e88e50182) (w 0x4fa529ca530232 0x12c51c4a558156 0x14842df4a578406 0x31c07f891a94b3)) (q (w 0x227447280c10232 0x8644f582c494b7 0x4f409d820294bb 0x31c060874494bf) (w 0x13540c5817894c3 0x49c41f4a63899a 0x11ac11b8a4e94cb 0x16a41068127120e))) (q (q (w 0x1bf448d806f0db6 0x31c05d80c11212 0x239444e8a5b0192 0x1432235ca530ee2) (w 0x11cc235467b8cf6 0x1dc606085da88d7 0x56c4b8489d8df2 0x59c0af88f491cb)) (q (w 0x23d624d855e82bf 0x7aa483c6910ac5 0x8dc13249098c02 0x17de2fb81ea9237) (w 0xa6013802909a9 0x2212527c20d0589 0x332529c0c5017e 0x295252dc005001a))))) (q (q (q (q (w 0x16fa533c273018a 0x5943fd48ef91de 0x29ae27584ce94d3 0xa324bec36912f9) (w 0x1fca536c22f054e 0x23642c24a6f8ae2 0x16fa538c54f0b0b 0x126c2b04a738a3a)) (q (w 0x29de17d836494eb 0x7c253cc37b0a89 0x5944574a7b8bfa 0x29a6534878a915f) (w 0x1c7a53ec37b0db5 0xddc1b14a7f8562 0x247648e85c49503 0x17342f94a83854a))) (q (q (w 0x2431a45f3834e 0x7f2542c811001e 0x5640078009027a 0x2a1e00780090276) (w 0x1e9c00780090e71 0x2a1e0ac8a869513 0x7fa545c5b10e89 0x257a546c1b700f2)) (q (w 0x257e0ff81fd008a 0x932544c0131511 0x2a1a126c29d0b56 0x23bc2c94a878026) (w 0x2a3e1a888ec91df 0x52a548c54d0aa2 0x4f2549c07900f6 0x7f410081af00f6)))) (q (q (q (w 0x1a7c2ca4a95843a 0x2a5e51283088d3f 0x135254cc4a309a9 0x5cc1014a9b85e2) (w 0x3f407c8748953b 0xba41c64a9f8f46 0x1cb420386e89543 0x1fd420386fa9547)) (q (w 0x2a9e45e8362954b 0xd8a554c33106c1 0x1e400b4aab8662 0x1222556c07b00ee) (w 0x115c38e4aaf86f2 0xde43734ab18892 0x12444a3846c9567 0xa742d781c0956b))) (q (q (w 0xa74055824c956f 0x192e32587749573 0x1e4255dc49b0f21 0xcb44bc4abd85f6) (w 0x3f408c4abf8666 0x2b0e03d82029583 0x2b1617182e508d9 0x253a46fcab111bd)) (q (w 0xfa42484ac7958a 0x5dc1004ac98886 0x12a42674acb8052 0xbba566c5af0b56) (w 0x802567c381070e 0x129a568c0250056 0x2a82253c5190b4e 0x1bb41dd4aa185ca)))))) (q (q (q (q (q (w 0x18fa569c2e505ba 0x123231fc4770662 0x24642854ad58dda 0x194c4d14ad7931a) (w 0xe241774ad9931a 0x285c003830a95b7 0x14744e4430b8766 0x5a40a1823e8767)) (q (w 0x2742e685ed0c0a 0x7b414682910036 0x187c421861303d6 0xa4200dc1a10582) (w 0x210c30981ed0072 0xb0400d861f0287 0x6840a1401b8342 0x5a60d0850a8287))) (q (q (w 0xaea11fc3fb0e99 0x276215cc2b902a6 0x215c35f42bb8256 0xfec37945ed8936) (w 0xfec37846058f62 0xfec340474d8f32 0x4ec53348578bb6 0xfcc1fd86fc9393)) (q (w 0x1c2c1fa880295bb 0x101c37c4adf95ba 0xc843034ae18fae 0x181e24a89470922) (w 0x2b8e17282e9071d 0x2b843f24ae5891a 0x95c1394ae795be 0x117c19c844084af)))) (q (q (q (w 0x1ff41fa87048673 0x1c241fa880095d3 0x80402381fc95d7 0xb8c4bd888c95db) (w 0x16841e5858495df 0x15922c2c5a51522 0x1a561cc87750d2a 0x2bc60c8818b0401)) (q (w 0x2a42579c0c114bd 0x16945734af589ee 0x24c424a4af787d2 0x2bee20686a095f3) (w 0x2bf605980b70e69 0x26da254c2d70951 0x12e429849b787c6 0x294e0648a528a63))) (q (q (w 0x2bf256ecadd15c1 0x4c3374ae18172 0x1dd623a87748cdf 0x2282361c4770d85) (w 0xc7c51b48a188e2 0x275617389d4946f 0xcaa1d1c2cd0745 0x4d42f9432b88ee)) (q (w 0x181e25b86068be7 0x260a57ac14d15e9 0x11e4504498382aa 0x27ee25889fa9413) (w 0x27a2444c46f1111 0x12c449c49e9895e 0x57e099815e9273 0x19ba4b0c4af12c1))))) (q (q (q (q (w 0x11c4345466f82b2 0x1a2e2398a8088e3 0x29324c5c4731315 0x11cc4ee4a4d82aa) (w 0x1d8e23b876293bb 0xf82540c7a71511 0x26641844a898562 0x1312251c8410946)) (q (w 0xde436349998936 0x2bb40eb81c295fb 0x12e42a64aff83fa 0x5ac46a454d896e) (w 0x12c4af48d582ea 0x2c0e28b84a89603 0x26c2582c0bf0279 0x3bc08c4b078886))) (q (q (w 0x1792585c0791613 0x179617282e90786 0x1332586c34909cd 0x13ac2d04b0f8952) (w 0x299c0b9813a9623 0x2fc0628a5e9627 0x2c5e0578114962b 0x2c6640d84d91051)) (q (w 0x2c6e40b84d91045 0x1a0258ec01314bd 0x2054004800f0026 0x2a5e54b84d4963f) (w 0x1f5a590c0ff0231 0x2004591c7e70eea 0x2c9e2b887e2964b 0x15b2594c2fb1035)))) (q (q (q (w 0x6c40fe45838b06 0xca619480349657 0x2ade00680a9156d 0x24c2596c3990abd) (w 0x136453c4b2f88ca 0x20542b888109663 0x1a042b88a849667 0x2ccc004800f0026)) (q (w 0x3c0098140950b 0x4ea59ac4b50012 0xf142c34b378026 0x2cee1bd86e49673) (w 0x1fd259ec5711049 0x1fca59fc72d08a2 0x9825a0c72b08a2 0x1e625a1c3c7078a))) (q (q (w 0x1d343c34b458ae2 0x2d1e26c85928e9b 0x172649485c91255 0x2d2615982410539) (w 0x1dd25a5c5af0951 0x9042c34b4d87f6 0x14b42a74b4f8492 0x2d4649984170dda)) (q (w 0x1b2a5a4c0f71691 0xbec26449939326 0x247e48f85a496a7 0xfdc2c84b558b42) (w 0x16fa4fdc9fb13d2 0x14742b884d90d66 0x3140ba8a968d67 0x99a5acc4a916af))))))) (q (q (q (q (q (q (w 0x24c41f34b5b846e 0x10fc37c86f70e02 0x117c22e82ef0632 0x251437b846b0e02) (w 0x12542354b5d88f2 0x117c4988b5d16bf 0x1bdc2358701128a 0x22725aec4790df2)) (q (w 0x176a5b0c3d5018e 0x1a625b1c0bf018a 0x2024009800f0012 0x4c004813c96cb) (w 0x68433d886c96cf 0x2da6275834c8cf7 0x1f9a5b5c49b0fd9 0x65c0fe4b6d8662))) (q (q (w 0x24dc4ce4b6f82b6 0xd3c1c649378016 0x1e8c4f886f2933b 0x112c3a249f188d6) (w 0x1d225b8c6650e92 0x2dce00780130012 0x2dd6091811f0d89 0x454087804300c1)) (q (w 0x2aa623b8aa896ef 0x5a555caab0f25 0x1fe45b94b79801e 0x4c004863296e7) (w 0xd8a5bdc805001e 0x17122ffc1ed0bfe 0x59440e49099212 0xc7c4154b7d8f32)))) (q (q (q (w 0x181c2d24b7f8632 0xca5c0c4210b46 0x167a019c323011a 0x205a046c4bb096e) (w 0xd941b182fb0662 0x1e4c0b288169707 0x21ba5c2c1ef10da 0x1ed44bd48919122)) (q (w 0x10443ed871b08ca 0x299e5768a66970f 0x2882576c3cb0851 0xdec0c44b8980ee) (w 0x2136426843a9717 0x7342b8857b0609 0xb0a0e6c5c10b86 0x18a445a81cd08fa))) (q (q (w 0x18c20e6c5c5131a 0xab44e1430588a6 0x2e3607788849387 0x2e3408c4b8f816e) (w 0x110c1f4848e971b 0x6ae01d81aa891f 0x212434183771255 0x115422986369723)) (q (w 0x7ac0d581ee9727 0x1976201865c8357 0x26a2182c4550609 0x29025cac4cd0632) (w 0xd744954b9780ee 0x3d4442435d92ea 0x2e6604f83a281eb 0x16de2c985b70a81))))) (q (q (q (q (w 0x292e3f18b271495 0x10c621883b91241 0xc22490c0770231 0xa651284d50052) (w 0x1f7a512c67d0a15 0x3bc4a04b9b8312 0x2e7e21085a2973b 0x2a425d0c37710a5)) (q (w 0x2b5a5d1c87703ae 0xe2c2a74ad78a3a 0x2e9e102886e974b 0x2b3a5d4c52b0e81) (w 0x12545d5c49108c6 0x2ebe4eb897b175b 0x1be25d8c21914f1 0x1b5c44281270166))) (q (q (w 0x2ece03b807b00f2 0x22125dac04b1109 0x2ee603c8bb78166 0x2ed25ddc8991091) (w 0x2ed605481ff15a2 0xb0c5d98119174e 0x16a41528bbb0c3e 0x170c282843a9777)) (q (w 0x1be45c7871a977b 0x46405481270242 0x26c44954b8f9766 0x110c22488db0fae) (w 0xa9443788910c4a 0x2eec3cf48918a3a 0x187c4528b5a9777 0x1f8c5dfc2a50586)))) (q (q (q (w 0x223c5ad4bc18f0e 0x46406e828f0c2e 0x1f8c11b8bc11766 0x1e7c3c382a51776) (w 0x2eee4c386ec8c2f 0x12525e0c02b1471 0x110c4d74bc3959e 0x1b5c1118bb4935f)) (q (w 0x2f165d98b8f0232 0x4624c2c0271309 0x28045134bb99772 0x2cc05b8b8c9403) (w 0x1dc5da8118971b 0x22125dacb8f0dae 0x2e345dc807901da 0xf3408a4b8d816e))) (q (q (w 0x124c20c8ace9773 0x8dc30a4bc78922 0x16941e589829793 0x22fc43b8b110b0a) (w 0x1f743da87db0fc2 0x16161078a2a8797 0x9a247fc51b11fd 0x7344b2498382ca)) (q (w 0x13fc2d387e31496 0x1f5c152873f0fb2 0x11ac27d86bd0d26 0x127c52187d4839b) (w 0x282c3f185e90b52 0x6845418a6d046e 0x24642ec81cd0fbe 0x18444c18209131a)))))) (q (q (q (q (q (w 0x13ec3ec873f0b8a 0x185c3b687e508d6 0x3aa0e6c79f0f0e 0x18a44fb40eb8662) (w 0x18444c14a4b8b8a 0x13a25e5c7dd0b8a 0x2f3626284c90626 0x2f3e29483831379)) (q (w 0x21dc13e827b1751 0x81410787e10796 0x292c09586f909f6 0x5a21e5cbcb097a) (w 0x17a443b849f0a36 0x8141078a0b0fc2 0x2a0c536823709f6 0x24641e587df0342))) (q (q (w 0x1f642e2898d0bb2 0x7345e584bd0e7e 0x1e1c3cf846b0fae 0x12520e6c6170eda) (w 0x1b5c1c589b914e2 0x814107820d0fc2 0x1f8a1e5c7b50fb6 0x187c45285a716b6)) (q (w 0x7341e588a590de 0x1e7c3c386170eda 0x170c28f896094e3 0x1aac11785790b2e) (w 0x2124541884f0d36 0xd541774ba9854a 0x2f462a788d91797 0x154c04c81e30a61)))) (q (q (q (w 0x22643508325064e 0x125422183e91752 0x1b5c1c589b9144e 0x21c4102820d040e) (w 0x1ecc0b288730fc2 0x6843da873f0fb6 0x127c0b440998fbe 0x17342e586670a42)) (q (w 0x29b411b82350b8e 0x184c33c8143051a 0x21c430f816302ba 0x50e0d082a510de) (w 0x153c4dc8bcb144d 0x1f8436b8ad30716 0x50c102820f041a 0x29c43ef80990fba))) (q (q (w 0x1f6c3ec87b30fca 0x1db43c387b50e7e 0x2663cf8617039a 0x1e1a0f1c5a70fc5) (w 0x154a1e5c3cb114a 0x10841aa83570856 0xe2c24a84931266 0x83c10687e10dae)) (q (w 0x10ae3da87db040a 0x10ac43881650285 0x2641e587df0342 0x1cfc3ec87b3039a) (w 0x1e7c30b876d0f0e 0x58c0ae860e8133 0x17020a1c199033e 0x68448e41cd8892))))) (q (q (q (q (w 0x185e2d488988797 0x24ca438c9331119 0x21ce249849508ca 0x26aa452c5ad1131) (w 0x15cc2b0491d8636 0x15ce3338145093a 0x2f42538c38b0925 0x2e437c4ba98792)) (q (w 0x11ac424861f141e 0x2643cf82a50fae 0x2f4e05c80989797 0x2f5613a82770e81) (w 0x153c2a8852d1065 0x14b41c18ada8a5b 0x168447f85528707 0x23fe0d0828c9067))) (q (q (w 0x262a56dc17514cd 0x2d44424bd78892 0x2f6603486d6816b 0xe2627683890aa1) (w 0x143a276c20f1071 0x2f6e24d898d1232 0x2f362e886771799 0x22945eeca4b0f3d)) (q (w 0x130c188859097bf 0x14844b084310623 0xee405082330686 0x23d453a86cb0b7e) (w 0x19e434788b51076 0x187c31086230cd6 0x2c9c16180a18936 0x1f643d986170fc6)))) (q (q (q (w 0x1f943cf82a50e7e 0x2f7c3ef87dd17ba 0x23d62d48b588863 0x2f7421888a51132) (w 0x1b5a218c0990eda 0x2296529820d1282 0x125230bc61717b9 0x124c5acc9b917a2)) (q (w 0x1f8410286d70716 0x28435982c5149e 0x1f6c3ec87b30936 0x28615287b50e7e) (w 0x56c45285f70589 0x12a406288a3152e 0x1f7c05087dd0342 0x185c3f18b2717be))) (q (q (w 0x2f2c3f2843117ba 0x26fa050c0990f3e 0x153c4198aff09ae 0x17de44c8bdc8863) (w 0x185e2d189af0919 0x24cc20b83b10671 0x185a359c7b50fb6 0x2c4c35985a50a92)) (q (w 0x1ed410e8bd5017e 0x187c33c835c8a93 0x14b21aec62511b6 0xea2296cb51125a) (w 0x22c219ec885067a 0x1174062833d00f2 0x2f5429686ed06fe 0x24fa19ec7b50fb6)))))))) (q (q (q (q (q (q (q (w 0x56c37684c5082e 0xcf619e8a670862 0x1f6c1ae87e10a92 0x22d430f866b0f6a) (w 0x1f7c3ee849b0c42 0xd7604c85a90fc6 0x2641d4c0ff14a5 0x1ed43ed833c8863)) (q (w 0x22d430f866b0862 0x1f7c3ee849b0c42 0xcf604c85a90fc6 0x1b5c0cb807703fd) (w 0x1f8428e82190a16 0xd7424d8205067a 0x1e7c1528bcb0fba 0x16a421887e30fbe))) (q (q (w 0x26219ec61f0cf2 0xcf4161435d91ea 0x1e7c15285f706ba 0xcf65ee8bdf0142) (w 0x374529894117b1 0x6842158a0d11fa 0x2f7c3ef833d0eda 0x2643cf82a50142)) (q (w 0xcc448b40a19796 0xd760b5824e867b 0xe04215c9330921 0x49c37c44318926) (w 0x289c36b84190a5b 0x1ed43ed8a710922 0x17de27d879e8a93 0x185e23186ed10e5)))) (q (q (q (w 0x83436b838b16b1 0x1f6c2a48bc50eda 0x2842fb82050f6a 0x47438d45499796) (w 0x2f1c52986f901de 0x2e3c5d986d70232 0x1f7a2fbc7b50fb6 0x1f94448896503c6)) (q (w 0x2f2c24883e90f3e 0x78e3ea85490fc2 0x10c4210852d0dad 0x19ae24887b50fb6) (w 0xda40f185ad1735 0x19ac2a487e10926 0x1db41078bcb0142 0x2845e580990bee))) (q (q (w 0x1f8a0f1c5490fc2 0x22d42d385f78d96 0x21bc44886210fbe 0x1e7c15285490fc2) (w 0x2e02359c7d50886 0x2b3c439483384f2 0x47436b871b08c6 0x1f6c41986f9024e)) (q (w 0x2b3c43e48918f6a 0x47409086f90dae 0x117422f871b05de 0x228e3da87db08c2) (w 0x8141078bb50ed9 0x22443f288a30d66 0x2845e5809903c6 0x21f20f1c5490fc2))))) (q (q (q (q (w 0x274c5294549870e 0x10a408e83cd0e36 0x124433588830df2 0x2262335c263129e) (w 0x2640f1866b1146 0x1fd2050c0a11796 0xbc426941e38892 0x1ace4f688268cd7)) (q (w 0xb1a441c98b104d 0x81457a4891842a 0x186e17d861a9147 0x76443b48a58cda) (w 0xddc37148b183c2 0xf3c5a748f586f2 0x212430f8282922f 0x24fe10d81fe925b))) (q (q (w 0x56c33549af835a 0x5640078b668cd7 0x59417d85ec937f 0x283603486e493db) (w 0x23f6106806911f9 0x13e02785151425 0x1b6226dc20f09b5 0xac439445158892)) (q (w 0x1edc3b187c49427 0x27c2e34a4f859a 0x1ac1af843b086e 0x13ac2d2435f80da) (w 0x17041a381ce94cf 0xb4426641cf8b7a 0x3dc07a4aff85ae 0xb0c4338a1281eb)))) (q (q (q (w 0x2d464e18b9281ef 0x2d66004801316f1 0x2c5b3c2d114c5 0x83c4ec4b7985ae) (w 0x2ece5a785a29737 0x27c00185e101d1 0x49409686c68007 0x178617d89a681d3)) (q (w 0x269e13d85810b45 0x16925dac3f30b2d 0x20c408649239246 0x240098664978b) (w 0x4c32b4bcb801e 0x225a5e8c00f0012 0x225e3f487430f6e 0x298a5eac4490fdd))) (q (q (w 0xe543064bd985e2 0x2f7e0e889be97bb 0x208a4ccc1651331 0x207a5f0c7b10342) (w 0x24a25f1c7ad0342 0x4ac3834be58d56 0x3c004874497cf 0x20345e84be98026)) (q (w 0x2fae17d881897a3 0x1ec25f4c7eb17d1 0x101c3624bed880e 0x121424383790dce) (w 0x2d6636e8b5897df 0x2dd437481290d8d 0x2fb65f686f296eb 0x1c0a5f8c44917dd)))))) (q (q (q (q (q (w 0x112437d4bf387ea 0x1adc28a812917eb 0x1ade23d8ae711ea 0x2774383811f0e51) (w 0x17de2fb87e497ef 0x42c08883d10161 0x14545528aae97f3 0x1b92557cbef17e2)) (q (w 0x25944124bef86f2 0x2fee25b84cc97e3 0x2a9a5f8cbf1104d 0x2cda553c65906f2) (w 0x2cde00781590012 0x1364474c84911d1 0x2ffe2778a9097fb 0xf9601683e51205))) (q (q (w 0x29ca600c4d90765 0x206440d88170ae2 0x300e28e899494e7 0x1f825e5c7231795) (w 0x1fc2602c70707ea 0x29241558c079252 0x302657487de9493 0x1ade47a86b710a5)) (q (w 0x302e37983f50f3d 0x132606c06f1641 0x2fdc4b3404d80de 0x25c191803497ef) (w 0x2ff432b43238126 0x1b9a607c6330d02 0x6541944c1180d2 0x860108032832b)))) (q (q (q (w 0x2d8a019c0bb16c1 0xb9c56943298172 0x2d8e0088a5295a7 0x2ada53bc47914ed) (w 0xb745774ab78156 0x11ce239865c95df 0x2c3232ec2e710c1 0xf042f24861895e)) (q (w 0x50e09b81428bcb 0x183a586c4751705 0x5541c1460f826e 0x11be237864a8707) (w 0xd7a325c47913d9 0xb9c577435f88ee 0x268e23b89a293db 0x1a5232ec31f0cb9))) (q (q (w 0x15345d4447588ea 0xe0e11283828d2b 0x29da577c37906c5 0x3145824b8386f2) (w 0x2ea60eb89be960b 0xf2c30a80e50e4d 0x305628e87fc9827 0x140632986910a01)) (q (w 0x194e53c863b14ed 0x11d253ccb9d0e91 0x8b414e4c178936 0x12544dc84289833) (w 0x306e4a4838f0853 0x1e7a60ec92b0f55 0x114438a4c1f8c0a 0x215c6074c218f42))))) (q (q (q (q (w 0x308e1e0844090af 0x464612c0490881 0x1242614c0ff184f 0x289a5dcc4631772) (w 0x1fb2615c4910832 0x30b61ee877505f6 0x29da617c36914ed 0xdec3294c3186f6)) (q (w 0x1b443d484d900d2 0x194e3cf87b10f5a 0x1c12619c13b152d 0x1fba61ac7df07f6) (w 0x4fa609c3cb1826 0xfcc3d14c37848e 0x259458c479f8f3e 0xfec3814b1991d2))) (q (q (w 0xaac5394c398fba 0x2c6658c8bf094e7 0x30ee16882e10859 0x29ce3d48a730e49) (w 0x15b2551caa30e3d 0x65c1484c3d845a 0x2dfc24a4c3f83fe 0xd72620c40d158e)) (q (w 0x2b4c177435d829e 0x310e2d6845d08be 0x2dca2f0c49b0bc1 0x31163a08b1f07e6) (w 0x209c3f083f30ffd 0x31263cf87b0988f 0x30ee16e82d51875 0x2c6623d8ae71631)))) (q (q (q (w 0x2ab2625c0791581 0x4ac3794c4d825a 0x2b9c03786b6989f 0x2ac45fb46b788f6) (w 0x11ec57386b71612 0x2fc42b46b78b52 0x2c642d580a10d6e 0x1eba35bc0b90192)) (q (w 0x195a42bc2c3054a 0x2f405a4b19973a 0x3e40788664816b 0x2e42ed4bf781fa) (w 0x3bc05c86e898a3 0x3142629c12b024a 0x2f42ed4c558152 0x52c0678284817b))) (q (q (w 0x30ec05e89c9028e 0x30ee0958c50817b 0x208a61fc5d9187d 0x209c10785af1722) (w 0x16143bf4b918efe 0x1adc5c887b1104e 0x16c43fa477f8bd6 0x19645eb88269723)) (q (w 0x2e4635b8b911092 0x3146424861f0ebd 0x11ec5d080b315cd 0x1adc3bf8681104e) (w 0x1adc3bf86810186 0x1cb262bc0fd0eff 0x315c3d88c5101de 0x1cb262bc6b70efe))))))) (q (q (q (q (q (q (w 0x1a043d88c5101da 0x1adc5c8877f18ae 0x3e407e86808eff 0x31465ce86809723) (w 0x4b439686e7017e 0x1ade35b877f024a 0x11ec4b380b915cd 0xf4c089477f9562)) (q (w 0x2e4573899098af 0x8745f4499188f6 0x1e454689131692 0x24b43b74b49836e) (w 0x2e744c886d91692 0x1dfe06486b70efe 0x15841cf83470479 0x2c9c1568501132a))) (q (q (w 0x1af4349898d0bee 0x1f643d988490d56 0x1c451045f78fc6 0x2f606180bc80e3) (w 0x112424d85f710a1 0x100c3ee87e30fbe 0x98c4e083f307fa 0x1dfc23d80bd050e)) (q (w 0x8f205ec5ab0b5e 0x114c2c8856109ba 0x259c1a185711406 0x1fa43db828704c6) (w 0x1a4c41d849b0136 0x2464424861f0d7a 0x2a9211ec7ed131a 0x1fbc11e83f3016a)))) (q (q (q (w 0x1dfc3a287f30b5e 0xf7205ac5ab017a 0x270205ec7751652 0x2d406480a107e6) (w 0x17de06480a0847b 0x5ac0fe477f87e6 0x14ac52647b78442 0x8f452587a09323)) (q (w 0x8f62d880b5816a 0x215a526c3790da1 0x8f4424861f12ca 0x2a9411e877e954b) (w 0xea205ac0b50b52 0xf244cd423d87aa 0x4b409586c48753 0x30ec05c89410eff))) (q (q (w 0x2ca605a8aa5817e 0x2ca4629812b18a9 0x126c52140b5816a 0x2e457389c09653) (w 0x1fd4552847b0192 0xe745ee4b49816a 0xf6c18082f9073b 0x259c327834507ba)) (q (w 0x1d84414886910a6 0xdc40e88130fa2 0x11ec05c8ae70fca 0x2d434085a90192) (w 0xbe605f8b49154a 0x16b4180c0251471 0x2a960b980050b62 0x1fb22f2c5e50761))))) (q (q (q (q (w 0x13645d84b4988ee 0x2fa623b87f097bb 0x29ba61dc4770db1 0xa9447f4a6f88ee) (w 0x314e23c8a5291ff 0x2262121c2430b05 0x31562d485838192 0xf9a62cc40f0119)) (q (w 0x1f9262dc2d505a2 0x2e41424c5d88f2 0xa160a581471392 0x309c2f2c5e508d5) (w 0x3144a680ff1282 0x2c844a64c2798aa 0x29ca590c0c5017e 0x1a0c62e895b1662))) (q (q (w 0x21b42fc8843116a 0x16b4108865312aa 0x18c03c85b112b2 0x250423089571642) (w 0x2fc4a68c2701fe 0x3154062846b12b6 0x19741c745f98192 0xce449984950ca7)) (q (w 0x4407f89410bca 0x2fc4a5846b129a 0x3242fc8c55018a 0x12dc3a745e58b06) (w 0x12e42a545f992d6 0xac4453474f896e 0x260419285f89087 0x2264235849308be)))) (q (q (q (w 0x124c23549579296 0x1a840088c5292b3 0x16b44ab841d12b2 0x252c44c846b0bca) (w 0x4400a894c92af 0x11ac4ab849494e7 0x2fc614894c92af 0x226422e80c50782)) (q (w 0x11742488b2188d6 0x252c53989570dda 0x11ac2f280c51132 0x11dc3d045e58192) (w 0x1d9e5fd876692af 0x16b425484951206 0x31444c85e50b52 0x13c4482490388d6))) (q (q (w 0x11741778903083a 0x1794235895908be 0x314539894b1132 0x13c4621849289e3) (w 0x11ac44c894b14e6 0x1502278c5e5018a 0x3242784903841e 0x241623b871c89e3)) (q (w 0xec44a680ff0881 0x31459080bf0b16 0x32444c894b09e2 0x2536248846a8b17) (w 0x16b4587458b8b16 0x117417783210632 0x29cc44c858b08be 0x1794062846b1296)))))) (q (q (q (q (q (w 0x160c2d480c909e2 0x160e47385be89e3 0x103440a87d305dd 0xfa42ca458b881e) (w 0x210e53788428bcb 0x2c00880150bf5 0x29ce09086c491cf 0x18b41f485a71085)) (q (w 0x11ac2088945023a 0xac408e88a69087 0x2c865998723161f 0x1f3c3328571161d) (w 0x1a840058011002a 0x11ac23083e91642 0x162c2088b5d0b52 0x1a86235840908be))) (q (q (w 0x1474587c4770fdd 0x24a43aa4b2197d2 0x276c5f44b3193d2 0x15e41aa8a4f1662) (w 0x22d42e188a70af6 0x165c15884430c42 0x4744b986231076 0x239c4988465120a)) (q (w 0x1a8431683e90c12 0x2564235841116ba 0x24c423289051086 0x1a84235860911ce) (w 0xdec4f5462392b2 0x2d7a350c21914ca 0x30435346238c46 0x47405d89449087)))) (q (q (q (w 0x24a435a862912e6 0x11e404c48a78562 0x254449d849292b3 0x11ac311894b1132) (w 0x47409386c68c47 0x276e53986e892a3 0x27ae37181270e0d 0x125223bc4770fe5)) (q (w 0x293e2358623081a 0x8642e44a659132 0xac42b883e094e7 0x2d762d48a649663) (w 0x255223cc4790fc5 0x152c4ad88dd0b5a 0x1a7445a85bd0a36 0x2d7423c85710bca))) (q (q (w 0x2d7c4a783250886 0x3174532862308d6 0x8644f24479949e 0x188e15889288bcb) (w 0x235a4aac127002d 0x256e0ab815104fe 0x27963678bb10f29 0x2562527c4eb0635)) (q (w 0x29962d8895989e2 0x1c543d586230f59 0x2d760c28af48c47 0x2d7e5b484eb099e) (w 0x11ac24a840f1131 0x252c4a94b6988f2 0x125420e840f0926 0x11e65b4846b08f2))))) (q (q (q (q (w 0x56c2658c3d1175 0x16cc4ab82030556 0x1e406e80fd0096 0x241427889430bd6) (w 0xf9c4cd83cf1436 0xbbc1e180c10bf6 0x122c44c893711ce 0x11e41a7860908d6)) (q (w 0x241415588fc8997 0x30ec08d8b0f0342 0x251423c846b0716 0x29bc54448bb920a) (w 0x46c45d89570b56 0x2414221838b1876 0x18b405d89451436 0x1824235889911ce))) (q (q (w 0x22ee265875b08f2 0x37407e890b12ad 0x22ec1c78be91282 0x286c4828443161e) (w 0x24dc47380c10bf6 0x1824235848b1132 0x132c3ad8479069e 0x2d2447288349177)) (q (w 0x2fa428182110342 0x11ac1c38c3b070a 0x140e278894308f2 0x1d6c03c8b091881) (w 0x3044ab85fb0a06 0x22ec51b80c70b56 0x11e42358b0f1132 0x2b044ab45038c5a)))) (q (q (q (w 0x1a142ec88b51492 0x2c84037853f0d1a 0x135c2fd838f17d2 0x167c3ad80c11356) (w 0xf0c1e784cb11d6 0x286c1778937120a 0x239c3048b0f06d2 0xd3c235848b0886)) (q (w 0x132e44c850308f2 0xc642cf856707cd 0x132c51b85678642 0x11e4235848b0a06) (w 0x28c423544cb9132 0x140e47386091132 0x85c10984e1112d 0x15ec46d892b0a7e))) (q (q (w 0x1894228845b08b2 0xac44b988a70b06 0x226423c8369023a 0x31c5ce85fa88b3) (w 0x22640608459120a 0x2c8431686a11876 0x2c3c265850317d2 0x140e208849088b3)) (q (w 0x22642358459128a 0x140c23544598996 0x30406385fa8a07 0x103c248453f9132) (w 0x226423584590bf7 0xf3c2b644598996 0x286c24844cb8786 0x1a162d484588c4b)))))))))) (q (q (q (w 0x1a361c2893b1461 0x2a223adc47908d6 0x1ca437188358242 0x110c22e8461159e) (w 0x442453c47908d6 0x1dec14f8a1301e6 0x24c4567835313d6 0x25341f484110812)) (q (w 0x209c4128b3d114e 0x44623c846b0eb6 0x16c409389ff0f39 0xcc2b8838b002e) (w 0x1f4c3e787cb07d2 0x2c008801518b6 0x11e423586850222 0x20d4391411188b2))) (q (q (w 0x1d6e235844308c2 0x27fc3bdc5b10f4d 0x140c1f48701024e 0x2ccc36e875b0922) (w 0x205440685a90716 0x116423c846b0222 0x1d6e11b88f68223 0x1e7439a83e90ae2)) (w 0x4462d87d30f9e 0x41ac4f10016 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,205517995937372217347250667526),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,18943669410322359421730861338883121186),(14,1094498417932353582),(16,114910240563337),(17,109962371203209),(20,1040455773099180175),(25,14429536280),(38,13624287371),(39,15906463915),(46,6936754980772325261457),(56,1085463728873414795),(58,792729752825897095),(62,648596970684858415),(70,16711983320),(76,117660227911766),(80,14362820694),(82,66498742345067553988214924),(90,74961887142613322434355294),(94,103372086837062067309707351),(113,16617195862012035563948715911860674566),(116,85771571437601),(117,85233218223848497688494090),(122,7896048723000072126550),(123,1441283832623259680),(136,1117021364877656159),(152,80273610948643),(157,873790146729820294),(158,873792345753075846),(159,873796743799586950),(160,124804368777350),(161,247607957310063223079140941863),(162,14905419600110310195234),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,107214464712872),(175,2089335797133173826439968242941962),(180,13355929156955920621615),(184,1085494518957400233),(188,819750800968704134),(189,1035923583082487942),(190,1035927981128999046),(191,1035927981531652230),(192,7302553858654636807934968194465862),(195,1121523315976634537),(196,508965588073840688),(201,75264635363109006095352008),(202,128103306305670),(209,2170465435547780508135207559380998),(211,10994520702001000833034),(212,10994736874783114616842),(213,747805852612901954708832616486),(222,837765199746654346),(223,1053944579064430763),(224,1053937981860438154),(225,1053944578930204810),(226,1053944579064422538),(230,1711431636585504828),(231,63140682836628136580608174587552268354),(239,66498447057536491931697290),(241,1117012562409168989),(261,13577348635934796931113),(286,120410953146523),(287,4464634535077372117017),(289,8966135550450710536373),(293,837769598330101906),(294,56826413423925238221193362),(295,8929061902373466046630),(299,1103483076057931942),(302,8117522241875204046988),(303,1121523863249158325),(320,136351858475160),(321,175925014822929),(322,9150458859502760444038),(324,11677712430),(329,423370803921633306),(348,12685099164),(349,53332622573593),(354,175925820260384),(365,14794739153262386675778),(380,74961887142624318423048286),(384,8633913992245169700999),(385,2069053393575331976329668780900358),(386,14942313113000029519938),(388,117661167575174),(389,599232500292505206097327055048),(392,931039112868096016611281748041),(397,8560329705974532849858),(398,616566986015765833424005963970),(401,53198934853679317580349574),(404,12282052632),(405,517970588104065111),(410,122407687177019236001398790),(412,8302021236950171861131),(413,128657491853515),(414,13355929156955450859567),(417,1630361895557636173),(420,13318999609771288756258),(422,8560329705972183711912),(429,152227352245898735853383168925775443311276603399633691749269512264),(430,8929061902373466005673),(431,7890714018136336801451453955981327),(446,13577312604388663763017),(449,9187564032778806075537),(452,1085494517279621265),(462,19109680895795185690677187267669344262),(464,12470404365078758055954),(465,282280555275775397087943393298),(468,69521389057112789134934210),(470,1089990970954121427),(471,981902380739747986),(472,1089988771796639890),(473,508965588745044048),(477,1085496168560591049),(485,3948026603128125538351),(496,63777848918048),(498,1777863),(502,122408203798455938494070850),(517,9187505488733838868674),(529,9187505488733100589209),(531,1117015867454570648),(532,9150598488137800417432),(533,9187505493132220924098),(534,614085967264501865862003212471),(535,1085496168560664777),(536,9187505493132220842129),(556,15705260127),(564,123160135155868),(565,1835103),(567,34760196396652087829258272),(568,1540284404713799705),(569,1585333595798052896),(570,4243192539750364536882),(571,133055537627231),(572,1704031),(583,123709017530457),(590,194620672491619),(591,194621209362531),(592,194621209395299),(593,8966176093294126874824),(594,136355885498580),(595,1062978720112394410),(596,16242262243),(611,940939013525358918276846411805),(613,1094498969097773234),(621,1657386792527863855),(626,13282160193960348811304),(627,13282196222757367775272),(628,13282196226605859799080),(630,508958438966288416),(632,1499231),(636,1080992019110232232),(637,6308716592),(638,74962256293719262832951494),(640,1032477055856009047308482863186),(641,120960708714591),(650,981863890114289680),(659,2271889873848535090615370251567138),(662,963853888912629777),(663,131957302050988),(664,130307833176236),(665,131957301805228),(671,14630862943),(676,123708548259985),(678,16175112368),(691,9187573042178493653193),(697,549957784193497929607120731413282958934050),(702,13724918087124272185396),(705,63778922659872),(706,508958438899179552),(707,134706416484532),(708,136355885252788),(709,8302012232500166361208),(731,113652604392411076950990896),(738,3539038),(739,14351864145614343323654),(740,4169446096401391386672),(741,14315123789751604543522),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,129204361674891),(746,1914089222441615402),(747,2842939),(748,3547451),(749,684627416971264024),(751,3186971),(752,108203325485551235583762519),(753,3318049),(754,202317723697169),(755,856719797112265680849350508615),(756,3187043),(757,11745312907),(758,4243233078744483151910),(759,3186987),(761,163425616307353245215308726278),(762,3350827),(763,12483747926),(764,74962293200719307437867208),(765,136904298954967),(766,2482270),(767,28412708573288342992797710),(768,3547439),(769,282280554095039643588122443794),(770,9150422813659485626426),(771,1103510016911671490),(772,15369715807),(774,2028448957264014187361744988487686),(775,2028404386284037923462673126735878),(776,3547447),(777,3383611),(778,423371354281492506),(779,75264524628598619060584605),(780,3416379),(781,13208332681419566800943),(782,80273610948709),(785,114856808354489730037678138),(786,8412728726288393060509),(787,29319919527920163138961440),(788,3547457),(789,175929444229161),(790,136354072559711),(791,14647165200672710262850),(792,14942313105852063088706),(793,1035908187906162790),(794,1089951383434608754),(795,15052993570294320398402),(796,15101263965),(797,3023183),(798,9187564044322335940742),(799,58829979648014),(800,3514703),(801,3187027),(804,3023191),(805,4243233078744013266991),(807,3514711),(808,3383643),(809,9187568551772603121808),(810,3514715),(811,1080944184179867760),(813,14056927944257194131544),(814,136905439715529),(815,3514721),(816,963870386017157263),(818,702641815480746012),(821,127558851551271),(822,3449191),(823,1026919683100868776),(824,123709353738286),(825,1657386792460812385),(828,3383659),(829,32644945066125572801159182),(830,3481963),(831,616566985867583821208428707872),(832,1116972981198831736),(834,16309370975),(835,3023169),(836,9187573052624927908041),(837,1504264404458881038),(838,72846193360509346443305154),(839,3383667),(840,3416435),(841,3449203),(842,8892326058356624605360),(844,1053922586415644778),(847,36574286124868480227016736),(848,62129587822609),(851,125903880405126),(852,15705358563),(854,1666395090622799925),(855,423371354281426970),(857,9150521906047507890285),(859,74962256289190918019096670),(860,833263249520951440),(861,508965588073939004),(862,3440734),(863,3473502),(864,136905573728345),(865,12322906983029065572432),(869,1711434386572542012),(870,15089945614031377539106),(886,8892357587952331268290),(903,1085495067505197165),(904,13208413748962376736809),(919,127006881923177),(920,1085495067505270953),(922,819735405792378934),(924,837749804301860922),(926,13208332681419164295238),(928,963869287847886934),(930,981864992377716826),(932,1008886590141939808),(934,9150548930945954291766),(935,16175112400),(937,2842718),(939,15101198429),(941,4464634546622311129143),(943,175925820129309),(945,58830046847058),(947,9150666051479267909830),(948,1855549574715605080),(949,1666466560019677234),(952,968357492030488600),(953,1121523315305160857),(954,1540294300586934359),(957,15369723962),(959,83572548182049),(975,8265105217604838694970),(987,1085468127255675049),(1045,1094495120471548102),(1046,95667176218673),(1047,12322934004627232448586),(1048,1026942225639678146),(1049,1121520015293997209),(1050,74962330008619819006574687),(1051,9150621011627119288416),(1052,51681073430560),(1053,3449209),(1054,3088705),(1055,175929444007953),(1056,1094503917638443206),(1057,125908510916742),(1058,36574286124868479958515744),(1059,1163291),(1060,3383390),(1061,8523413684429370622007),(1062,232760536037143348928926007322),(1063,66528238878808),(1064,436900847076114464),(1065,436900846807679008),(1066,3481959),(1067,1441284934148702240),(1068,4464634545523806421080),(1069,226507516444776),(1070,1053944579265749130),(1071,13651108582383788974135),(1072,297137347494716228791800496162),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,175929444130848),(1076,3506270),(1077,6308683826),(1078,11142315338119512449038),(1079,21475319856),(1080,75264524628598617919791298),(1081,9187505493131415535773),(1082,1445688469694529562),(1083,1121528814205984944),(1084,1044962122311065775),(1085,1121523865665077401),(1086,123709018415257),(1087,3121505),(1088,596757225045801650684908077250),(1089,106394622792077815088644128),(1090,963850593868234838),(1091,6715272446999947296814),(1092,3579078221850168655904),(1093,3481935),(1094,132506252411081),(1095,3449143),(1096,175924612169745),(1097,3121499),(1098,837755852756664378),(1099,539769061058762446553242501160),(1100,14631485535),(1101,3481903),(1102,684623018655924248),(1103,64080595611984007657504902),(1104,1585320400987529296),(1105,1121528814071259185),(1106,15532622434706970304559),(1108,123709823754385),(1109,3449175),(1110,221199),(1111,3800452647788931833870),(1112,1121528813870096557),(1113,1116992769656299574),(1114,3416445),(1115,14315123807345938333762),(1116,102814740168794),(1118,3383631),(1119,9187528005075795230806),(1120,1040432130981970062),(1121,8486484121853924925523),(1122,8929260079443331440723),(1123,51680267993117),(1124,1035930179346415677),(1125,1121528813870399686),(1126,128653330300989),(1127,15503745190),(1128,9187568547375831818456),(1129,8634085096041432768608),(1130,614091105974070521880817033383),(1131,16711983288),(1132,132505715417264),(1133,3481969),(1134,14020070494803673833564),(1135,123159933321309),(1136,131957301846188),(1137,11585037195888474431514),(1139,14631329887),(1140,66527433572440),(1141,75264118786712700272050370),(1142,130307833036972),(1143,544999333834850364),(1144,1445688469694595098),(1145,1121529363693240532),(1146,131951059804241),(1148,132506990542897),(1149,11142315338119445266446),(1151,1414189110826254383),(1152,1666398390298755122),(1153,1657386792527921199),(1154,119857237188636),(1155,1878064824006098994),(1156,423364756406353958),(1158,8892393616199057277072),(1159,1693419987928932440),(1160,1400971),(1161,96218677321870),(1162,11585073225236054728730),(1163,1103503417291497651),(1164,3416427),(1165,1396179110363324454),(1166,616567892931491474929736138946),(1167,9187582063672540201140),(1168,11745312913),(1169,108208048306936699987705926),(1170,131953073455153),(1171,131951059410991),(1172,1711429987989159996),(1173,1657386792460615728),(1174,51680200884241),(1175,74962293209726508034818248),(1176,8412728726839155589314),(1177,9187505493132019597506),(1178,123709823754443),(1180,299616854756740847033538379810),(1181,8412728729038447247554),(1182,1693419988130127897),(1183,788225053955334286),(1184,10335953035),(1185,119858982019126),(1187,15101264077),(1188,1117016417008984216),(1190,14765719647),(1191,15101296841),(1192,85771570913305),(1194,5387097863744825597977),(1195,119859250454586),(1196,14362820703),(1197,136904567079064),(1198,819741454247182390),(1199,7158129430352400441490),(1200,2454431560583041301546289728946210),(1201,1558298803491651610),(1202,66528171769944),(1203,436900847076180000),(1204,423388948615282714),(1205,1085496168627699916),(1206,53332421525578),(1207,247615514018863101733507317766),(1208,127007620407462),(1209,21475098653),(1210,1630365194696540234),(1211,1121528813870252208),(1212,2028466291749516060052333485178886),(1213,8412728726838417309849),(1214,132502963167313),(1215,132505110650929),(1216,8892384613399460028624),(1217,170431214968879),(1218,1049465169229701263),(1219,9187573055923462873301),(1220,14698127502),(1221,1585329197751697440),(1222,3407966),(1223,436900846807285789),(1224,9150670557278186627245),(1225,544998783139414076),(1226,63778922938460),(1227,226507180834876),(1228,108203104088588605979025455),(1229,8486475169637500256450),(1230,1008927826593251472),(1231,75264561580636860640370904),(1232,1121520017039089872),(1233,1558304301117038618),(1234,130307229155533),(1235,1121529912375025817),(1236,8560329705974331408578),(1237,1121530463808970968),(1238,15200554017583746646048),(1239,842269349196734606),(1240,15101296721),(1241,123709823844433),(1242,916177787583101432530488442964),(1243,14631510227),(1244,15101239504),(1245,873792346357121158),(1246,1121528814205984976),(1247,1026919682631098536),(1248,53332421574688),(1249,1842027227269890082),(1250,15101263953),(1251,12322888963682014994439),(1252,7158165463545855164550),(1253,3984920108318981578781),(1254,75264524655623515829674192),(1255,9187573055923462799573),(1256,2028456387322249135360833805762570),(1257,120956816359563),(1258,1121529364297220297),(1259,123708816728209),(1260,6308626464),(1261,702645114417455128),(1262,62128917282904),(1263,127006881423399),(1264,127000640020519),(1265,2028466291749516060051783729364998),(1266,13577884602226021564470),(1267,29058629664),(1268,299615645683329272013247643682),(1269,1080947483117223969),(1270,132506252288153),(1271,14020610977884839313457),(1272,67706708771828323725033504),(1273,247615514129584100224161562642),(1274,14020043460559512240179),(1275,21475319840),(1276,75264524642109967228797122),(1277,511804786775567017320404041085301027045410),(1278,63144820470472317848695823777978089506),(1279,544999332492304416),(1280,9187564041576979857602),(1281,21475270688),(1282,8117544759873340907660),(1283,8117544776366216650892),(1284,188022394642439),(1285,14315123789751940145186),(1286,1089950282311655439),(1287,175928370495513),(1288,1693419988130340905),(1289,131951865233469),(1290,1711431637659377756),(1291,8929206035155875692742),(1292,1085494518957662409),(1293,8412728729037172129949),(1294,14905419600110645796898),(1295,132506990485703),(1296,1085463728873414798),(1297,522480785271013458),(1298,1914089222441812010),(1299,8892357587952868163778),(1300,202317723664461),(1301,51681006321696),(1302,8892384605151780503753),(1303,123709823836373),(1304,8892357587952868188354),(1305,13208918158718316372038),(1306,1085463729074946190),(1307,1089990971021205705),(1308,8633913992245169733770),(1309,1085463728604979342),(1310,1044962122311000233),(1311,1085496716772638891),(1312,12550643854),(1313,1630361895557619754),(1314,1040428282691272873),(1315,100063209406518),(1317,6308716576),(1318,837748702038335546),(1319,75264524642109967430238402),(1320,1950085030084952078),(1321,12282052694),(1322,106664641511558),(1323,8633913992245169840270),(1324,1711431637256339501),(1325,117659959230603),(1326,4169446089802912104465),(1327,7158124910807975280774),(1328,119861196963930),(1329,8523413684433464967302),(1330,14698594399),(1331,1121528813870317752),(1332,8486511180284925698087),(1333,1121528813870399654),(1334,1414162722278776874),(1335,1089990964712218719),(1336,132506252443793),(1337,4169446096401391386641),(1338,13651113095330943262770),(1339,1504258906229702670),(1340,8264848490437457002592),(1341,423364206314962958),(1342,1008885488952279121),(1343,123155772080189),(1344,837768498281513018),(1345,51681006338090),(1346,9150675030637351862389),(1347,8412526042313250930856),(1349,842253403929231450),(1350,102816149790859),(1351,130307833077932),(1352,1085496168627437740),(1353,873797845257437327),(1354,8892204438074592379026),(1355,1040455773099180166),(1356,1094503917571063974),(1357,127008760971335),(1358,824254950485901447),(1359,1008891537675518010),(1360,123159598211216),(1361,9150593952648576835612),(1362,120408805597319),(1363,13023838216884811079694),(1364,1504261105521393734),(1365,827014675118119710667733123086),(1366,96217066496016),(1367,871584749101188862989887586336),(1368,119857237205085),(1369,1116971880478941265),(1370,1013429777423040668),(1371,846779545961201811),(1372,6936818044912748806298),(1373,8486321992267675230262),(1374,1035927975692394550),(1375,247615514129579596624601300998),(1377,96218677297287),(1378,121510666248348),(1379,123709689503900),(1380,15100256345),(1381,1040455770549117063),(1382,1044962120163614886),(1383,8412728724089973784721),(1384,11812593799),(1385,1085496168560730313),(1386,72846193360509896266252482),(1387,508965588342390826),(1388,481936843349909530),(1389,8523269561548874842287),(1390,1008923974476701785),(1391,1117015863091470423),(1392,10268786742),(1393,131955691233424),(1394,8855450586257519452304),(1395,1117015867252736089),(1396,8634085116382599127127),(1397,8929233021562488823895),(1398,9150688561780017922200),(1399,12322861942083848118286),(1400,128104850071694),(1401,7932973746239615090822),(1402,1121528814071316649),(1403,8560298174177856389209),(1404,8412728725739174199490),(1405,68917073748282960992985282),(1406,702640713217220636),(1407,15571148995),(1408,7158129430351393734795),(1409,16242204843),(1410,106664910217354),(1411,15100256337),(1412,10537255051),(1413,11745337483),(1414,100953940049925980071526414),(1416,1121530463808970936),(1417,7158165463547801387146),(1418,873798944769032330),(1419,8117414168678488023180),(1420,8855144300796162654320),(1421,9150639029324163661929),(1422,4624869764775942602002249773301894),(1423,1116991675178483832),(1425,103371422700298190545748056),(1426,103372086810108647520862296),(1427,1089988765688963158),(1428,13355960682153648021546),(1429,1058442681200779430),(1430,13651113095330339184727),(1431,68917073748281861346967709),(1432,544998783004704797),(1434,124806650757288),(1435,1026919682631073959),(1436,134706416476340),(1437,1089950282312196177),(1439,1117012564825276509),(1440,1089990967061004381),(1441,7859263338288086687922),(1442,1116992770998689846),(1443,1693419988130340967),(1445,16242204859),(1446,12618117945200271351833),(1447,1103498469489172659),(1448,247617327739620402908436430882),(1449,1612345298024849446),(1450,1121529363692978356),(1451,1040455773099319471),(1452,810742502202146832),(1453,170432020308023),(1454,1121528814071259303),(1455,75264524655623515695136942),(1456,118207701663768),(1457,13087727702),(1458,1053941280395296874),(1459,8523413682784197525638),(1461,8486484121854260568154),(1462,1008926170479853643),(1463,96768767647783),(1464,67707889381477186628796509),(1465,1008905284121591904),(1466,702645114417979425),(1467,66498447197157976588845200),(1468,127006680727726),(1469,1035926881885814886),(1470,9150620988537844391975),(1471,1094495120404390089),(1472,1121520015294005401),(1473,12322888965331752198158),(1474,747786514375139103323181146126),(1475,8302030247994227081244),(1476,132502896590993),(1477,508965588073578513),(1478,963866538062061654),(1479,963866533296349201),(1480,1116995522328051832),(1481,15052993577442286829634),(1482,8560329705974331482306),(1483,102816082534545),(1484,282280555275775397087943393307),(1485,62128715587616),(1486,10537279627),(1487,1121530462734844057),(1488,508960090515767328),(1489,75264524655624065786445995),(1490,1085497267669303441),(1491,21476286523),(1492,1067478468093370536),(1493,68917073725759463754014865),(1494,8412728726287990104209),(1495,8412728714190879137937),(1496,202317723664401),(1497,75263602219316446341030067),(1498,1693419987324903511),(1499,963854442158932054),(1500,1013427026764472460),(1501,616567590700032066023480500418),(1502,7708172336237054321208571025776666),(1503,63225878470688),(1504,8633913992243559088263),(1505,8412728726289198366865),(1506,564566249851460306447029665932),(1507,8412728728487013326993),(1508,4243174508307478405146),(1509,810742502202245148),(1510,487304290122605574901487157182466651111458),(1511,9187564045425673085073),(1512,1080962878159519856),(1513,117660227674198),(1514,1053962166686457949),(1515,1585329197751689248),(1516,8523413675636834746439),(1517,4243233078744483184682),(1518,1657391190909968401),(1519,1026919682966642856),(1520,9150639005135377129515),(1521,8855491099955487432747),(1522,1855545176065015868),(1523,1080947480969617441),(1525,1080990361923018823),(1526,9150422813660022513722),(1527,1089950282312065105),(1528,9150675063618673557592),(1529,8486186877131357364311),(1530,981868288160800792),(1531,102814740168732),(1532,56826155056903920744022156),(1534,544997684231782488),(1535,8892384612846214152361),(1536,4464621031426389426256),(1537,522479686363365468),(1538,8855401009271242760281),(1539,114856808282388700995469372),(1540,8634085150470546735193),(1541,7896044216647773003834),(1542,14698029195),(1543,614090803520885369427733495896),(1544,1116971880478531599),(1545,579421830598534488294473220143),(1546,1053965465691201632),(1547,34760565381073157921366066),(1548,846779545692618803),(1549,74962256266689966742110352),(1550,111229809318504038610190384),(1551,9150548933144977547322),(1552,981886983817895994),(1553,8117553800061904306330),(1554,8117553796209653702795),(1557,8892357587952868016281),(1558,103371644061172647825440855),(1559,1504317181419773966),(1560,12322934004626560786446),(1561,69823804974943134240817286),(1562,8634040080387332194393),(1563,7158178974346951868550),(1564,8486466127797655748697),(1567,130872714015405558066536474),(1569,72846304054487886520344770),(1570,74961665921321318558793817),(1571,9150666047630171045977),(1572,9150593984536695742522),(1573,12550791307),(1574,788210208736026657),(1575,837753100084658209),(1576,9150292205975515480184),(1579,74054823978158554413744268),(1580,136904567431383),(1581,14497276099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577050,get4 s2577050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc453c31907cd 0x11e4235848b1276 0x20843508708887f 0x86436848bb8dca) (w 0x236c2df892b054a 0x165434e86a3116a 0x147423c83690ae2 0x1b9c350870a8d3b)) (q (w 0x49c4ff469d8d3a 0x1c1437087ab0ae2 0x2b3c45d869d1046 0x140c24883e90812) (w 0x16c40608835087e 0x44422c847908d6 0x31c421443f8d0a 0xb9c175838f181a))) (q (q (w 0x11e40888535087e 0x2dfc32e411188b2 0x316c04684791276 0x124421fc46b081e) (w 0x11ac088840f08b2 0xbba088c45914ca 0xb0222cc80d0f96 0x169c08845038d0e)) (q (w 0x1ad43088b5a8d0b 0x1a1415584770d96 0x13c44a18443120a 0x286c3428a368d0f) (w 0x239c31689570d0e 0x11e423588990c12 0xa3a343c1110b5a 0x182c08c861901ba)))) (q (q (q (w 0x14fc1c7826700de 0xf0c15588eb1356 0x181c50d82ef120a 0x11dc4688a37046e) (w 0x239c4a189570d0a 0x122c27888990c12 0x11e623c834f08d6 0x1a1c23c843f12b1)) (q (w 0x25341f4875a887f 0x18b4342847714de 0x255c2788943087e 0x10fc23588990bf6) (w 0x10fc2d68110887f 0x11ae07e8940887f 0x44608885af087d 0x2f4221fc0c10205))) (q (q (w 0xe1c15289250b92 0x52c0a48699070a 0x227c39c814714be 0x3b41b480c7022e) (w 0xd3c221843f08c6 0x10fe08889d8822f 0xcc40d082a51099 0x83437086d90da2)) (q (w 0x44410281ff0512 0x11e64a889da88ef 0x110c1c58477087e 0x11402580ef01ba) (w 0x284c5f186ae88ef 0x7fc144820f0f5a 0xb02278c111040a 0x1c5229fc2a511e2))))) (q (q (q (q (w 0x13ec2e4c6f3023a 0x2ec23b84f1087e 0x45c077804b008a 0x125406e85ab0b4e) (w 0x44442440458222 0x1f144038142822f 0x304c44781a104d2 0x50e08886bd0d5e)) (q (w 0x11de52a81410995 0x132e55a80c1018e 0x159c3198c010d01 0x227c376897117a2) (w 0x4ec0a581490d32 0x30406386a7028e 0x118c232849506d2 0x132e08885a70996))) (q (q (w 0x50a278cc070fdd 0x1b3c36c86c701ca 0x254409086e88287 0x50a27dc20d087e) (w 0x7427d86d1054a 0x2b142f580c90176 0x132c4a085ab0b4e 0x6842ff401d808a)) (q (w 0x20243d382050662 0xda4376854d0fd6 0x30745f141438222 0x226c49381ed170a) (w 0x44414486bf11b6 0xc641f3856b099a 0xa240a1838f0642 0x17ac03183690192)))) (q (q (q (w 0x118c5848465092a 0x1142658941003a 0x7608885ab0b4e 0x1ff437083791111) (w 0x1aac4f7886e808b 0x50e42482a50c3e 0x50a265c1110886 0x30423b44fb8222)) (q (w 0xd3c2338aa1173a 0x7423480c70996 0x19442f38aa888ef 0x132e0888331117a) (w 0x1ffc36d8a7d14b9 0x15ae26589ac8acf 0x159e088856711ea 0x207c37082190089))) (q (q (w 0x23d452e40458ace 0x1f9c3f786d90fe2 0x132c32c4045808a 0x1d2434c83771316) (w 0x2e7406387450cae 0x29f45394045808a 0x1ffc3fe86db054a 0x4b449486e28acf)) (q (w 0x1b622f3c6ab054a 0x132c2f345fb825a 0x17fe09686e08bcf 0x159c47a85fb0bce) (w 0xa942658be48bcf 0x195c3a4869906ee 0x31c2f38b9d0e8a 0x169c22180c1008a)))))) (q (q (q (q (q (w 0x11600e847708d2 0x23d223bc1110ad5 0x1ce2265c3771632 0x11da2b5cb9d018e) (w 0x15aa23bc379025a 0x11dc36885ab0182 0x1eac3d084690886 0x11400e87a30b4e)) (q (w 0x22b44d1401d8b56 0xcc445e865106c6 0x44451540458222 0x1a5410289d888ef) (w 0x30406386648ad7 0x179e06e80e50bd6 0x1c9a2fdc1111495 0x122c27d4609823a))) (q (q (w 0x50a27dc01d0886 0x110c27d8467069e 0x50e088801d0792 0x19ea27dc1110ea5) (w 0xa24031851d041e 0x3942f381190e52 0x268a2f3c11101ba 0xcc42f3860b89f6)) (q (w 0x1bec08e871c8bcf 0x11622f3c5e70c5b 0xa942f384650d76 0x103420883c90886) (w 0x286c30445e78222 0x10342f388090e0a 0x248414445e78822 0x19e44d1833d01ba)))) (q (q (q (w 0x147449486ab0ca2 0x1ff43ff8567054a 0x110c0a185e70fce 0x44400e85fb0b4e) (w 0x268c14589288acf 0x19f432a86ab0a1a 0x147435f88691092 0x1c12145c3310222)) (q (w 0xa94278450d8256 0x4441f4896689e3 0x120c02286588bcf 0x44405d8be706ee) (w 0x1fc432d84f08c13 0x2ec38244f18222 0x179c27886090256 0x169c221814307d2))) (q (q (w 0x132a0a1c567003a 0x23d408c80730182 0x19444d1804501ba 0x1724418856a8997) (w 0x1e9c2068a1b0822 0x25ca278c1110b56 0x188c35a85678c52 0x286c2e4871509e2)) (q (w 0x169c2218411081a 0x10fa278c5ab0f4e 0x20c434a856b840a 0x313a2f3c5ab0f4e) (w 0x132c32c46098176 0x1e8c30484850bce 0xfa422184f108d2 0x169c3d587a1003a))))) (q (q (q (q (w 0x7608885ab0286 0x1cd442585f9181d 0xfa4245840f0192 0xb7c62d84670b16) (w 0xb441708011002a 0x7416b800b05ba 0x286a00ec1110b4e 0x17fc3fe4143911a)) (q (w 0x1a4553848688cf 0x1b6a234c11106f2 0x132e3bf86fd024e 0x29ea278c12b0e91) (w 0x1ff22f3c11102ca 0x12522ffc11115b2 0x2e7434c4609870e 0x64e04681928c47))) (q (q (w 0x196e49488931345 0x1ffa33cc11110a1 0x1a400b467b982a 0x1a1e1bb87f08d0b) (w 0x153234ec33112e9 0x14343fe46a1840a 0x1a8e03780948a1b 0x1b621c4c2230711)) (q (w 0x83c16046a78242 0x1d4e08888388d77 0x1b123adc4990d39 0x47409085db08d6) (w 0x3f44a089508eff 0x31c3bf86e90cca 0x5345ff477f8182 0x17f608885fc906b)))) (q (q (q (w 0x268c01c80670005 0x22f43288363086e 0xcc41bc84870cb2 0x5dc03a40038222) (w 0x8941138a8080eb 0x20e62088494844f 0x1352421cb9d0bb5 0x4f2183c30702ee)) (q (w 0xf0c1d44849836e 0x20640b287948753 0xf3e1e78192909b 0x1ffa35ec1110d79) (w 0x1962428c729024a 0x4444b44889822e 0x266c1d4830a9127 0x44434f43a9803a))) (q (q (w 0x32c061813c8d3f 0x32e08883d88187 0x12121ecc1110911 0x44421d44858222) (w 0x10e608884388877 0x121a21bc111086d 0x44424144878222 0xf7608883dc8907)) (q (w 0xf6a1efc11107bd 0x44421e43db8222 0xd8e0888362887b 0xd821b2c11106c9) (w 0x4441b343618222 0x122608888c686cf 0x189a44cc11112cd 0x4444b246278222))))))) (q (q (q (q (q (q (w 0x21ae088886a9177 0x1712427c111109d 0x4444c645c58222 0x21a60888868918f) (w 0x8fa35fc1110d7d 0x444149423f8222 0x131e08884c68527 0x271a472c1111395)) (q (w 0x44433f48e78222 0xa2608882888cff 0x2a0a429c11110a5 0x4441d948eb8222) (w 0x17b608885ec8767 0x2112478c1111445 0x44415d48458222 0x216608888588577))) (q (q (w 0x265247ac1111555 0x4444c948f78222 0x1856088861491fb 0x2b5a482c1111715) (w 0x4445de490b8222 0xf2e08883ca926f 0x16120c4c1110311 0x4445ed45858222)) (q (w 0x242608889089287 0x1aba457c111115d 0x4445cd46af8222 0x13b608884ec928b) (w 0x2ff24a5c1111791 0x4445f8494d8222 0x255e0888c0292a7 0x2bba4acc1111859)))) (q (q (q (w 0x44460749658222 0x25a60888aae92cf 0x263a474c11111d1 0x44428049718222) (w 0x2d608880b48a03 0x2f2496c1111259 0x44435b40bd8222 0x26360888ba08d6f)) (q (w 0x247a088c11105f1 0x2a7217ccb1109d6 0x24ec1d4491f804a 0x264e0ff8288931f) (w 0xf724cac06300d2 0x7842a749ad8c9e 0x232c1688a4e83c3 0xb5c25a86ec9197))) (q (q (w 0x272e17d8b7a938f 0x7fa4ecc02702f9 0x1f7a4c2c1fd130a 0x1f524edc331161a) (w 0x1fca4f7c7ed14ee 0x101431b49ff8892 0x2d745664a1387fe 0x2a5a511c4eb0b5e)) (q (w 0x93c0e8891f1696 0x12520e8c17515b6 0x111c243424f8d2a 0x95c588491f86d6) (w 0x7744bb425784ea 0x112400141dd937a 0x14ae29588768007 0x17340a282a10581))))) (q (q (q (q (w 0x5740b18199033e 0x18a430081ef03da 0x1cc03786348333 0x222644484828543) (w 0x2cc05b8b9d0c69 0x1c2439586e51457 0x29260958125025a 0x18d2444c3f31111)) (q (w 0x452525c0b70166 0x16bc3d740918122 0x295603c8a34949f 0x1aac2bc89e90b85) (w 0x45c474884f045e 0x45c3554a5d90d6 0x27f2537c5c314cb 0x171408b86290d56))) (q (q (w 0x16bc4104a73854a 0x203c53987af0312 0xc34221875d0f9a 0x286c4f688250432) (w 0x1f3c40881210e56 0x20a253dca491002 0x21f41b48a7b0ca6 0x1cac50d89ed08ca)) (q (w 0x20043e788110242 0x2972414c6e51492 0xb0252eca7307ee 0x15f434b8a7b8d9a) (w 0x1aac1c985c114ba 0x171408b88930c52 0x1ebc3cb8615045e 0x3f43f987e30172)))) (q (q (q (w 0x250460680bb01ba 0x110c3ae87cd101e 0x20a4515872b0562 0x45c30f47979496) (w 0x81453ec2c114bb 0xac41aa854f1507 0x2ebc24a872b12f6 0x20a43cb88250716)) (q (w 0x292440087cf1022 0x20a60068b008f2f 0x20043e78811178d 0x2812544c7971492) (w 0x1b94090872b06a6 0x1f3c408897b1512 0x292440087970922 0x1e5c52488010926))) (q (q (w 0x3bc05b86348f2f 0x484395879701da 0x1aba3cbca890dca 0x18d401581fb032e) (w 0x248405487af01ba 0x49c3728077172e 0x1e5c384811d0e56 0x50a502c2bf040a)) (q (w 0x2a261c58a710d2a 0x28143be820f104a 0x20043e78811040a 0x1cac09386e51492) (w 0x28163cb8709023a 0x2ac0f681970539 0x3c452080630542 0xb04437829f0f5e)))))) (q (q (q (q (q (w 0x45c35f861f1136 0x49c372811d0e56 0x21ba150c7970e12 0x80c0cb82a510ea) (w 0x1ebc06e86350056 0x1dc5cb89210152 0x1cac50282a10512 0x1c2409386e5023a)) (q (w 0x14c35142a18f2e 0x286c24583270542 0x1b9408e872b175a 0x20043cb8709024e) (w 0xc9e40887cf1492 0x14e02980ef0219 0x124c56783cd0542 0x1b943958bad064e))) (q (q (w 0x1e5c3848127023a 0x1f3c4088a491002 0x24ac31d83628543 0x1a8e0ba84d4864f) (w 0x24f23cbc49f1485 0xe6444948758ae2 0x29261b48aa8940b 0xa2221ec3990879)) (q (w 0x2458e4a9d83de 0x9ec4df4aa7801e 0x13ac57f427d84fa 0x24c4192831a9557) (w 0x2b3c2494aaf85de 0xc2e18583ac9583 0x13ac1d6caff1351 0x4400a80169353)))) (q (q (q (w 0x10e61cc843895af 0x1afa56cc39907bd 0x6c449f4adb91b6 0x24fe32783de8363) (w 0x231a4edc9db06c5 0xcc41934907920e 0x2bbe2d787df064f 0x2bba580c88b0d7d)) (q (w 0x1712586c0a106f6 0x16bc3ef49e793ce 0xe2c1278a70961f 0x2dc5ce8bb69633) (w 0x2dc2358884963b 0x11ae37c80a10166 0x275c21485af1459 0xe2c5d7849510e6))) (q (q (w 0x28b605087db0f6a 0x1f5c0958b1d0df1 0x4742354a2d945a 0x28b6516871b08d7) (w 0x2ada590c29f14f9 0x22140518b2100ba 0x25043b68073041e 0x28b43f08b971482)) (q (w 0x176235871b0142 0x1722eac5d50d7d 0x11ac38d80a101e2 0x1b5c09687d680bb) (w 0x2dc296446b80ba 0x972296c05d0dae 0x286c6154a2d95c6 0x34c4e94ab793da))))) (q (q (q (q (w 0x2c343ea40d3970e 0x1f84069849108c2 0x18c3b6820d156e 0x2cc5208b8f110a) (w 0x49c09086f90e36 0x1b5c235852d0142 0x1763ed87b500ba 0x1a41088aef0131)) (q (w 0xda423087d50172 0x2e343b684950922 0x2adc3f08baf0dae 0x282069c7b50fb6) (w 0x2e1c2498353140e 0x1f6c3da80d312f6 0x18a414140d3820a 0x16c422487d48423))) (q (q (w 0x121c10886628a5b 0x1b5c1bc852d00ba 0x2e343b68bd3163a 0x1212069c0d30fae) (w 0x22c5e242118892 0x96612c825e8117 0x265a12fc67d0d7d 0x622296c51d022e)) (q (w 0x27640fe47db86ee 0x174433499783fe 0x219e3b685c50c52 0x9a24e9c05d087d) (w 0x2624ecc5c50c22 0x27643c34a078b5e 0x241610c890495c7 0x20fe30f805d107d)))) (q (q (q (w 0x56c43380770401 0x1b5c21f820515c6 0x20fe08b805d107e 0x219e26b8b950aa1) (w 0x2472293c1830a4d 0x24763f284eb0f6a 0x1ed42cd89d513f1 0xc6c53349f98fca)) (q (w 0x13ac3da891d13f2 0x247641f87e10fca 0xa724fcc05d0ad5 0x1c6c14f822d01ea) (w 0x18444b982c304ca 0x2642c986a50c52 0x7fc013878700ba 0x1ed443381fd02b6))) (q (q (w 0x1742b5883f0fc2 0x3d608b885a804f 0x27e4352ca9109ae 0x2c9c5038027035a) (w 0x20fc3f08099123a 0x5342d78a90804f 0x1a9242dc997130a 0x1f8404c81b9035a)) (q (w 0x1f8404c885b107e 0x9c02e856b107e 0x265c2d78af48d4b 0x216e41f87e10132) (w 0x148411c83350289 0x142c2b0801f02c2 0x1a4c2618251098a 0x135c3a088550cfa)))))))) (q (q (q (q (q (q (q (w 0x126c4a186bf0d7a 0x6b43ef8a9115ea 0x27e442d81970372 0x1e1c3d9873f0fb2) (w 0x20fc3f080990fc6 0x1a943f280270fba 0x174417a8636803f 0x142c0b085210a3e)) (q (w 0x215433e84c3098a 0x2a4424d86bf09ae 0x65c0dc81ad0fbe 0x1cfc3ec809910b6) (w 0x20fc3f087870f66 0x1f942ba85770fba 0x9c00f856b0ae2 0x2645a587e300ba))) (q (q (w 0x9e4e18a0e803f 0x1c6c06986f91426 0x1cfc3ec845508ae 0x1f5c3b682090f66) (w 0x274c41f87e10716 0x214c33c81170c3e 0x20fc3f0838b0fae 0x34e00f836900ba)) (q (w 0x16c43ea8331161d 0x190436b806906c6 0x264069836910d2 0x3d2069c01f0eda) (w 0x22fc3f240f5964e 0x1e1c26b80f51332 0x21543b687e3107e 0x154200fc01f0d7e)))) (q (q (q (w 0x281c3ef801f13f2 0x7e069883f0fc2 0x7a069c0dd0875 0x175200fc0990b56) (w 0x112433c40998662 0xad41598a8681eb 0xcd649d849085eb 0x13161f583f10c6d)) (q (w 0x15de3cc890f0f21 0x18da2eacb010d85 0x5f21b9c37306da 0x1d4a352c2031226) (w 0xa8c3a9473f8432 0x26b443447878242 0x1e2242dc2fb107f 0xa9453748679486))) (q (q (w 0x24762b888f6921f 0x32a4a1c3851275 0x59c26440cb92f2 0x103c4c741678942) (w 0xfa449144a19342 0x126c35e885b0cda 0x114439344c985f6 0x97e12f850e9247)) (q (w 0xa4a4d0c5fd03dd 0x83c0f54293846e 0x26b61108a4483d7 0x243c2df83bf0af9) (w 0x15f608b86ab054a 0x2eca34ac8310d29 0x2d5427c82e5064a 0x19ba27cc2410492))))) (q (q (q (q (w 0x1edc0fe89d3843a 0x2b945a747b78482 0x74420785a3122e 0x904124866f09f2) (w 0x9b446b87b70022 0x11d20e8c271036e 0x16c43a28b4f0d82 0x92431a826d045a)) (q (w 0x126c123813f05c2 0x4fc13888cf0c66 0x294c12482470c6a 0x1b062d7869889f3) (w 0x171227cc24709f2 0x234c3fd48cf94a2 0x1f5c23a87e691a7 0xf042d144759002))) (q (q (w 0x1b124fccb390762 0x83c4954a0787ea 0x286c4eb842a94a3 0x29be17d8ad88857) (w 0x13e256ccadb0a89 0x6dc3db44f9818a 0x1fcc53a87ee8f6f 0x245c62b8b4e95b7)) (q (w 0xad402c8bf895c7 0x13e407e80b9048e 0x9245aa84f70cde 0x2b96120826d11ae) (w 0x22ac5928b751131 0x16c446f89410d7a 0x92406480fd0172 0xfa427c841715df)))) (q (q (q (w 0x305c3b74b0d95ca 0x1df43b687790eee 0x1b7c42d86d68edf 0x216c46283da8eef) (w 0x17410684888ef3 0x22ac3bb87790e36 0x250419c876f0d7a 0xfa400882ef084a)) (q (w 0x2e41168ae5161a 0x13d412389f901fa 0x16bc06482710f6e 0xbe446b8b5509f2) (w 0x91e124826d0482 0xce623584890e35 0x1324235c8c50ac5 0x1a4c19c8ae915d6))) (q (q (w 0x8b41028aef0d7a 0x13e42d780c90172 0x15bc124824105f2 0xce613682470b46) (w 0x15bc2a7851b11ed 0x168c2d8833911be 0x2d3c550826d048e 0xce613682470b46)) (q (w 0x16615a805915c5 0x15402885b10675 0x19bc0d980fd00de 0xe6450640518482) (w 0xbec56d8a7707be 0x154235881a80ab 0x1f8c53a87de80ab 0x1a4c3208055117e)))))) (q (q (q (q (q (w 0x16c435e88691156 0xce4246867106d2 0x2d3c174805900a2 0x91c2d1856f122e) (w 0xbe427b866f0b5e 0x904124822d16aa 0x9b446b87b70a6a 0x13e407e80c904e2)) (q (w 0x2004469847480a3 0x1ffc33d890280ab 0x91e60287fe80b3 0x1f8217cc3690765) (w 0x193c3bc805d131a 0x16202ac05510d2 0x135c1238c090ce6 0xa2408b868315ee))) (q (q (w 0x142548a9700aa 0x13e402880b90192 0x8b4124826d04e2 0x6dc03c820280ab) (w 0x15627c827100aa 0x1dd419cc6491761 0xcee40d87ed0dbe 0x2ec4261849b0dc1)) (q (w 0xbec32688db10aa 0xce405e446b92b2 0xcec23587f30dca 0x168c347876a817b) (w 0xcec5d883e90d06 0x206440d86df118a 0x7ec0c881d08673 0x3f44a08271036e)))) (q (q (q (w 0x166430341d189f2 0x13e402a8b550022 0xcee124824104da 0xcec2d183e90179) (w 0x25041208b5509ae 0x92413684f901fa 0x2f4264881e817b 0x9045aa84d70672)) (q (w 0x14427c80fd1282 0x2f6116824904da 0x2cec5d8863b0d85 0x20843f988250dca) (w 0x3f44a08339017a 0x13e40288b5509ae 0x8b4124824104da 0x3242548005152e))) (q (q (w 0x2f6124827109f2 0x18c03481d10ed9 0xdec34188bd06c6 0x1f5436b83311762) (w 0x135c05e87df0fc2 0x92402a894116aa 0x324028826d0482 0x16c42d784f901fa)) (q (w 0x15615886c680a3 0x151205ec08d1785 0x1bb42a541d1841e 0x2c4420d827e8493) (w 0x54c1c1857f139e 0x2eec0ee427f829a 0xdec1b2433982aa 0xe0e13c887a8677))))) (q (q (q (q (w 0xf7220dcaab0f95 0x236456a446b87ea 0xfcc242447585de 0x9ce02882728993) (w 0x9ca27ac4f70aa1 0x2ea20b7c16f04ee 0x10242c544f98972 0x162e00888288ac7)) (q (w 0xce20d7c1af14a9 0x153434a43399556 0x181e3a789808b33 0x266a31dc74f125d) (w 0x2bfc18d464998b6 0x193604688d08637 0x2a9a337caff1729 0x12bc293415982b2))) (q (q (w 0x9fe555827e895f 0xe721d4cc5b0751 0x316c4c7439d859a 0x2d62c680b48a4f) (w 0x2a3a338caab1445 0x9fe43b897704fe 0x12ba339c3f30d3d 0xde4422468f840e)) (q (w 0x15a62b483e68d2b 0x27ba154c2a914b1 0x2c0c26a469f93b6 0x1dae5808c308d87) (w 0x2fd23b6c20d0db5 0x1dbe1ec848707ea 0x20d23bccc4f0f45 0x29120c2c179030a)))) (q (q (q (w 0xe8a0c8ca3d0322 0x164a1d1c09f076e 0x1ede3ff8803106e 0x206615282b10e29) (w 0x1232414c22113a5 0x220241ac63b081a 0x1b6a43dc3c91062 0x3a6074871f0242)) (q (w 0xf3a440c06306cd 0xddc3d643c98792 0x13d611084f4879f 0x12141ec83711725) (w 0x36e1e880da917b 0xf4643983870855 0x275c57c89311755 0x13ac43d899e8857))) (q (q (w 0x8fe1cc823e917f 0x149a13cc279173d 0xcc41b148c5881e 0x235e0d086ae91a3) (w 0x1bea46cc49d11e1 0x245e3ea87f5127a 0x150a497c67d0a11 0x83c2a145038a06)) (q (w 0x1f542f087ec8a87 0x722f0c7f50fde 0x15544ea49818b52 0xd041a38508931f) (w 0x21dc1a889768683 0x266e507870a868f 0x274e08b861f10dd 0x275e37481250df9))))))) (q (q (q (q (q (q (w 0x275c095811d0e3d 0x1eac24d87a893b7 0x27e655d879293df 0x26ea506ca1b0925) (w 0x24845c480b70166 0x1af428388a49377 0xbec58083670bce 0x283e2a4893a914b)) (q (w 0x290c01e82ff0c19 0xd04187839f072e 0x1d8c24d89a306ce 0x19f4445833111a2) (w 0xd0643486550d7e 0x214a306c8d50401 0x2622094c3790252 0xac439248d5804a))) (q (q (w 0x203c59687d89447 0x12b625984ad0fd2 0xf6a3ecc925087d 0x24b436d4a458c9e) (w 0x2f1c1ab897a94ab 0x18ac4fd4357892a 0xcd62a4833493f7 0x11dc33c853b121d)) (q (w 0x213c1de85bc8a77 0xb044e186370af2 0x138408b86ab0c3e 0x152608b86830a82) (w 0x14e616085390b7d 0x296605f80c50cc9 0x196424185371239 0x22ec3964537822e)))) (q (q (q (w 0x12744e1852c94eb 0x138c35e8693136a 0x45c34d8593168e 0xc1445b86670c86) (w 0x29d41f984031726 0x1c84224845308aa 0x1cb42b887170e1a 0x94c2b946438e3e)) (q (w 0x164c5a384e313d2 0x148c31885250ae2 0x1af447e891d0d26 0x255c38b870d0e42) (w 0x45c34d85738ae2 0x1c7c39683fd0806 0x14dc3b447178c86 0x1c7c3218717022e))) (q (q (w 0x164a29bc72d0ae2 0x2f7424e464389c2 0x1b1c50885cb0bd2 0x1c643918ab5066a) (w 0x23c4129870d0e42 0x10041db86e9120e 0x14943218573076a 0x23f448e86830d36)) (q (w 0x255c53a83e9022e 0xcd629b872d0ae2 0x12441dbc3e91175 0x1cb429b83350886) (w 0x100643a86e8866b 0x14de07780ed0d01 0x1b822b9c51d11c9 0x261c4e346438432))))) (q (q (q (q (w 0xc642b48a188e1b 0xbbc344896b05de 0xd1c20589cf1356 0x15a62758aab0a9a) (w 0x1a2659b8b3514d5 0x169238bc40f0929 0x192227bc4f70e62 0x2e7457945a5914e)) (q (w 0xb454b472180ee 0x2362361cb030d86 0x17344b786670aea 0x1fea2bac3330662) (w 0xc040a045cd97e6 0x15f634b857c8603 0x142c47586cd0ab2 0x1afc33e851d14da))) (q (q (w 0xa9429685c50bb2 0x15f6366857c8d2f 0x141e320850706c1 0x10cc04f83dd0741) (w 0xc5c283856512ea 0x204c3e886370626 0x1afc33e88690c9e 0x14b41df88c70d22)) (q (w 0x1ec428e890f054a 0x126c430409f8c8e 0x14f404f82d90686 0x1b3448786bf0cfa) (w 0x84c3d8851d0afa 0x27e40982170ec2 0x245404f83730765 0x1a5c366857d046e)))) (q (q (q (w 0x204c3e8876113a6 0x14b41df85c50bb2 0x208c28e890f054a 0x8bc133409f8f62) (w 0x1ec42e28611013e 0xb660ad826a813f 0xc5e518894315f1 0x1d8c4d180e30e55)) (q (w 0x2abc2218465067e 0x125424989b91036 0xda417982fb05fa 0x190432a88d106ce) (w 0x203c3ae833110d2 0x12a43f987cf1022 0x2d0430540e39042 0x56c4ec43738fe6))) (q (q (w 0x123e24789a28743 0x2b32283c1771585 0x24ec615453d89ae 0x21c449d456593da) (w 0x27da323ca0108be 0x1a462e286290256 0x1c2434885b10f5d 0x11141b886368d23)) (q (w 0x247c509889910a6 0x9a222c8690cbe 0x111408b861f0eba 0x1a443f987cd101e) (w 0x10fa013c7090256 0x1df401386918412 0x124a013c7090256 0x20043e7824f849e)))))) (q (q (q (q (q (w 0x20941c58205004e 0xa0c4a2843f0dca 0x1df42e286290542 0x1caa013c0271002) (w 0x279c37282b1175e 0x1df43e788110506 0xa8408b861f004e 0x9e51580268d2f)) (q (w 0x1fca366c2a5149d 0x9c2d886e50006 0x1b343d7872b1042 0x1f343ae82a50562) (w 0x279c34b82a11002 0x28ec37240038542 0xc4c68129104a 0x31c01587e315d6))) (q (q (w 0x11ec150800300f6 0x1b92013ca4b0e12 0x1f8c57581291242 0x9c31a80f90182) (w 0x11ec0018a4b0e12 0x2a341028188804f 0x9c41283770006 0x16c44ff86788d2f)) (q (w 0x208434b807117de 0xc01381b70542 0x7cc54840278b5e 0x3f42f580028d2f) (w 0x18d405481188007 0x38c3f146cd8006 0x16c436680630182 0x18d42d780271002)))) (q (q (q (w 0x4041b940038006 0x2084520811901ba 0xe00185af004a 0x1aba013c3fb07b9) (w 0x10cc1b040e3854a 0x774275866e86e7 0x18d64e189e68867 0x38a366c4eb1745)) (q (w 0x1845dc40e3908e 0x16662cc81428dcb 0x187c150800310ad 0x41c3654003822e) (w 0x15c442c41078212 0xfa445d80028213 0xa862d3840f0e16 0x1332384c5af0de5))) (q (q (w 0x1a6c2c884d707ca 0xc2548571022e 0x103c38583e90b56 0x146c12443e58542) (w 0x14b42df84d70e0e 0x92637b87010b22 0x15c4395c5a90005 0x1c2c20483e90492)) (q (w 0x45c355869b081e 0x1bcc15282a10e0a 0x222c554424987ca 0xdec27e86bf05e2) (w 0x1bdc51847318a6a 0xaac47e475d8e02 0x7437480030ed3 0x1c043ae84431436))))) (q (q (q (q (w 0x103c385840d0dee 0x1d7612483e50de6 0x1afc398867d0eb5 0x2394374842b0d8a) (w 0xcc43ae87070a3a 0xf9437982490df6 0x103c20686f70e02 0x14b2124c2a10e0a)) (q (w 0x7445443e58ae2 0xecc1bd86c50b52 0x1c1438086f71262 0x103c38584d90542) (w 0xece38382490e06 0x1c2c38383e90211 0x1c0c1d98003081e 0xee42e041098492))) (q (q (w 0x15841198961054a 0x1aac34985910552 0x45c35e88f10d36 0x1bac001849b0ae2) (w 0x1c2c381833f0dea 0x16a400e8a308767 0x92408486f30766 0x1bdc49882a10e0a)) (q (w 0xece1f4840f0e02 0x146c24d8331125d 0x18ec00186fb0d7e 0x1c1438185ab0b62) (w 0x4243768249081a 0xecc38086f70812 0xa084c40f0542 0x1c2c2b882a18b56)))) (q (q (q (w 0x287c2d58a168767 0x1ba450d846108c6 0x16f42e0851b0562 0x42437b87010886) (w 0x42408b86ab0922 0x50c37443b38766 0x1c0422185c10556 0x1aac24881090dee)) (q (w 0xecc3798109022e 0x2b541d385a48287 0x15c40018981091a 0x42437b87010286) (w 0x42424841438e16 0x149c4c089d48767 0x50c08487010766 0xece415801c8287))) (q (q (w 0xf0c1d98c43142d 0x12521d9c48d07ce 0x2c0455445a58212 0x23f415587088c77) (w 0xf9c178863b0e0a 0x110c23183c30dd2 0xda4084870b1462 0x169438086f70dda)) (q (w 0x267c24843c38006 0x4240a187010786 0x50c34686fa8287 0x50e38086f70b4a) (w 0x1c142d4863b0df5 0xe9c1f382f10b4e 0x16941b486ed0286 0x50e08486f70e02))))))))) (q (q (q (q (q (q (q (q (w 0xca1d3c9c50311 0x1c141d38205151a 0x50c38381090b5e 0x1bc44578702874f) (w 0x56c29e8ad88787 0x3241bd83c31342 0x83c37b811900c6 0x50c38383a70dde)) (q (w 0x2d8407e89410d8a 0xf0e5bf893a874f 0xcc42b943e7803a 0x50c38385a70e0a) (w 0x14f637486fb0de6 0xa2b9c5a70e09 0x1ba4151894b0a7a 0x46406e80ff01de))) (q (q (w 0x3241d386f30de2 0x7bc335833a874f 0x2b6444d888b09ae 0x1bc445787030d7e) (w 0x1bbc492837b0192 0x18c03780790d8a 0xcc0a18707074e 0xe9e24d869c8287)) (q (w 0xa321a7c34f0ca5 0x18442ec891b16de 0x3b409e453d846e 0x2afc1b045a581de) (w 0x216c1ef83f10902 0x21a4327864105f6 0x1b417e83648ca7 0xfac23e843712de)))) (q (q (q (w 0x194a1f5c3f10902 0x19042408a7700da 0xdcc241443790d2 0xcc40b38abe86e7) (w 0x22dc2f4835f06ce 0xdcc1b8836b08fe 0x1afc32a865f10aa 0xbec1c9839910d2)) (q (w 0x176c00c865282cf 0x1bac585892101da 0x132c37e89d70dfe 0x21a4320816686bf) (w 0x1bd4375835f0dde 0x1dc20b3c6fd0dfe 0x1be41b9c0c7173a 0x132c4eb81670cd7))) (q (q (w 0xd7c01986f882cf 0x19aa1afc9d71616 0x59c1af86ef086e 0x1bf44eb86ff0dd6) (w 0xdcc4eb41678996 0xafc357435f8996 0x1ac0cf80e70332 0x111c1b584828333)) (q (w 0x6642d58c4e833f 0x66637f86f50dd6 0x176c0158a991471 0x248403b80f101da) (w 0x67c4bc81990dde 0xbc417982fd07ae 0xc1cd86ff0dd6 0xe421d41998732))))) (q (q (q (q (w 0xccc1b0836708fe 0x120450480ca8073 0x32e1b0837106d6 0xe406583310ae5) (w 0x193c32a8a5b0332 0x45c43486590c82 0x1bfc37586f10b8a 0x1c0c26586fd13ae)) (q (w 0x1be41cc800302ce 0x2fc421403986be 0xfac1ed40cb818a 0x26c320864f0caa) (w 0x1be403985db10d2 0x1bfc37583730232 0x59e5ce89210dde 0x11f41b983db0df1))) (q (q (w 0x37443488930c9e 0x275c065803902ce 0xa3201cc4cb0dfa 0x59e11b891b03ce) (w 0x83c0c485ad0e09 0x132c49086ef06ee 0x1bec4eb86fd01e6 0x12a44d441998072)) (q (w 0x22942d4870313aa 0x1be41f485ad0e0a 0x1c0c2548bd88667 0x1c1445285a9107e) (w 0x16b41afc6f10dde 0x1be437786f10666 0xe6e2d380028667 0x1c2c56f88bb06be)))) (q (q (q (w 0x24840cc87070666 0x23544c480630df2 0x275c07984cb0196 0x23aa065c0390df6) (w 0xdcc0654199846e 0x1fd2065c4cb13ae 0xf7c1cc86fb07f6 0x15542d9433387ba)) (q (w 0x1e4c4fc886686bf 0xa36307828c87af 0xb5416e840f0c91 0xfae3ba801e87bf) (w 0x1fd221bc3e9081e 0x23c2223c8230c7e 0x19f428487630b6a 0x18ea2b9c3310d7e))) (q (q (w 0x17c417f862f0e7a 0xcc412f81a70be6 0x20d22d3c6bd0cda 0x111c221880306d2) (w 0xf401d89a312c6 0xe641cb87e50b4e 0x147c2908573073e 0xe9c28488270a36)) (q (w 0x1afc12f86550cfa 0x126c3fa833110d2 0xc2d788230b62 0x204c3e8881d0b56) (w 0xc0a1d3c1e5050e 0xec2238367061e 0x13fc40987d10002 0x1b9a000c7f50662)))))) (q (q (q (q (q (w 0xd9c1ba80631442 0x17c431782f70c76 0x209c00081a70be6 0x204c3e8869d0a3e) (w 0x724434864103ca 0x19f452183310a12 0x2c7a01dc7f50d7e 0x170459f82b50566)) (q (w 0xda422341c9853e 0x20a42a789950607 0x14b42df88270a36 0x13fc08b86ab102a) (w 0x18bc17b8366861f 0x69c2f985f100ce 0xc3c2dd80990002 0x113c401842b0dce))) (q (q (w 0x204c3e88b3f0892 0x19040f287d3102a 0x1fd419887e510d2 0x12f40c88b1f038e) (w 0x153c03183028003 0x209c28d8829146a 0x2c7c0008a1511ee 0x13fc08b86ab102a)) (q (w 0x49c16340018322 0xecc10284110492 0xda417888030a9e 0x2054223836712ca) (w 0xb6410140678fa6 0x1c4373806700c6 0x13fc28d851d104e 0x19e3cc87f50662)))) (q (q (q (w 0x2cfc08980411481 0x1a0403388f70886 0x4120824504aa 0x155c2ae81c9053a) (w 0x12a40c883070076 0x19042aa828709fe 0x1714308862910d2 0xe5c1cf81170d56)) (q (w 0x12f43fa83990fca 0x1ec5c84001874e 0xda41bd86b28077 0x16c43fa84470132) (w 0x18c0fa81971046 0x19e03b86e70b5e 0x200c1dd8a0d167d 0xda41bd8379104e))) (q (q (w 0x1fd400084470ec6 0xe9c2d580030b62 0x1f4c40a806300ce 0x1b9c2d7803b1046) (w 0x1aac4fa400180ee 0xee08b86151126 0x18da033c4e111d1 0x1f6c3d6407194f6)) (q (w 0x18c34f41138f56 0x18400680b08323 0x186052835316ee 0x23c20d3cb1b103d) (w 0x23da0e3c3990ae2 0xd8a0e4c44f0a46 0x874595424193e6 0x9561d580028493))))) (q (q (q (q (w 0xa17bc5810005 0x155425243038ada 0xdd62aa8586861f 0xec21cbc5550951) (w 0x15fc001439f8aaa 0xeae2aa88f2874f 0x267a1d8c8410005 0x155432e43b38aaa)) (q (w 0x111e2aa8a368777 0xa252c5550c99 0x155454244a38946 0x14262aa89528953) (w 0xa1aec55506b9 0x7400142438486 0xc2e2aa830a803b 0x2d5213fc27f0005))) (q (q (w 0xce400145238aaa 0x155e2aa88be8673 0xa256c5550959 0x15a4001455d8e1a) (w 0x15b62aa86c28ad3 0xa1e1c3c30005 0x15541a743e787ce 0xe4d38002869f)) (q (w 0x2f1a2aac82d1539 0xcc4491457f941e 0x161e228860a8b03 0x1a6445c8bf701ba) (w 0x3e406380fd0b5e 0x12541f480d08b4f 0xda43a482c7010e 0x2ab41b18965024e)))) (q (q (q (w 0x31c05d85db00c6 0x177430f85a70232 0xcc44348641022e 0x31c36080c71516) (w 0x32439a40878182 0x17aa2d4c0c101a3 0xa42043c0870b4e 0x39422882ab126e)) (q (w 0x87c10d800e8b4f 0x1e40dd86a48437 0xda4243421f800a 0x16ce0a189d68b57) (w 0x8dc56783e7145d 0x81401a853f012a 0x162c56380dd1226 0x303449080430096))) (q (q (w 0x199438c871f00ee 0x4744a8812b0e46 0x30404385c90b66 0x158a1f3c0c70176) (w 0xb7c62d83e91096 0x5c3a4872105a2 0xcc0a081270256 0x30406383e71616)) (q (w 0x81461f866287cf 0x17aa29fc627090a 0x8dc435458b8096 0x1e2426387128b67) (w 0x15b22dac0ff01de 0x126c512456d82ea 0x2dac28545dd8d7e 0x17c635f867d0132))))))) (q (q (q (q (q (q (w 0x6fe0e1858b037d 0x162e3f383f30fe9 0x17ce0cb851b0be1 0x23ac15285590b7d) (w 0x1aac33e850b13de 0x17cc2d881170d7e 0x156628981970a36 0x213a185c30b0c91)) (q (w 0x11243fe848d07d2 0x16c43f78571123a 0x270420a850c891b 0x12843fe830b07d2) (w 0x146c25c848d1046 0x16c43f785310f8e 0xd4417482e30ab2 0xd4628981d711da))) (q (q (w 0x208c2b7827d0b45 0x1ff45ea83f311ee 0xcac1f489a51812 0x23b43f783510fbe) (w 0x146c0eb84b90b62 0x9f62898559102e 0xe7a1a8ca6f0fdd 0x14c4476844105d2)) (q (w 0x12c00681d70a26 0x75c0e180a106a2 0xd4628988690c9e 0x23ac11b80c90f25) (w 0x205c13e83510f56 0x144c2ac804f032e 0x30e061856c809f 0x7ce53581f30d99)))) (q (q (q (w 0x98213ec697099d 0xa5c14c82810146 0x7cc174830f0166 0x151c565813d0186) (w 0x9f427784f905be 0x14bc02783970382 0x144c48881c311da 0x75c0df404f83ae)) (q (w 0x13e289804f0542 0x21a2061c0990f25 0xcac3c841bf8c9e 0xe6095803883af) (w 0x31c53c427d96e6 0xa662d98794852f 0x1e621a8cb9d15c1 0x47c4b844159176))) (q (q (w 0xede1db8798823f 0x1c4c1f4812512e1 0x1e2c20783b6891b 0x303439a448d891a) (w 0x1bc436780b70166 0x117c49a41238246 0x12863c787851266 0x69400c82f30739)) (q (w 0x16d407d82910e6a 0x1ccc3c6844101ba 0x1e0415587930722 0x16b42d884a10e26) (w 0x1e3c499833f08be 0x195408b86ab0f0a 0x1e241ed85c50bb2 0x20fc434864f0eea))))) (q (q (q (q (w 0xe46246801f07d2 0x1e2c08f812312e1 0xfa43ba87890722 0x7c434864f0e26) (w 0x1ec144411f891a 0xfa408f84148247 0x193c20883ea823f 0xe7a1c8c3e910d2)) (q (w 0x3cc220810d014e 0xd2c1a983910f12 0x25ec20c8a1b141a 0x1e143c78411083e) (w 0xd4c12e40a7823e 0x22c0ef434b85de 0xba420483cd14b6 0x253c24981190696))) (q (q (w 0x2912045c0f308c2 0x7c1c8c8690732 0x1e241f48409073b 0x1e3c3c280a70116) (w 0x31c1ce439f823e 0x29c045878912ba 0xfa408f878f0f0a 0x253c249839f0696)) (q (w 0x29c08f87850f1e 0x20c44398414814f 0xfa43c2878f014e 0x2dc4ae40a7823e) (w 0xe7e10282c0873b 0xfae38982b11505 0x1bc04980431281 0x1b3c08e86f115c2)))) (q (q (q (w 0x3541f587130242 0x356389811d0de2 0x374502865b148d 0x8400f87950232) (w 0xac44dc80bb0716 0x15fc3c48bc70886 0x1e3c092878b0f0a 0x1bc409086cf0062)) (q (w 0x2ad2010c713023a 0x1e2c2bf802101ae 0x4843678785024a 0x1c4c08e86f10f1e) (w 0xc60378ae08043 0x484367811d0de2 0x36c56740d78e26 0xd5c04a40db9062))) (q (q (w 0x35401080d701b6 0x1e2c37886cf178e 0x1c4c092811d0242 0x462010c7850f1e) (w 0xc60188021073a 0xda410c8189148d 0x12442498795014e 0x1e3c096878b156e)) (q (w 0xc436780210f0a 0x21bc2d7878081ab 0xc9c3c981170c3e 0x2b84585876500d2) (w 0x21f43c4821906d2 0x2adc50d84610f2a 0x1e143c7812d0f16 0x35401886cf0042)))))) (q (q (q (q (q (w 0x1e143c78a0c8063 0xa2403181fe81ab 0x30c2a188f5032e 0x190427189390736) (w 0x21a4474884f0d06 0x22c3c48067022e 0xfa401887830e66 0xe2c3ca8369014e)) (q (w 0x1e3c3c283d10f32 0x253c06a40c38042 0xada061c0210186 0x24404781d91482) (w 0x30c5608493079a 0x23e01087850f1e 0x21bc048c2a10f01 0x170c38787948187))) (q (q (w 0x30c10282bf13fa 0x1e643c187330f1a 0x107408b861f0d56 0x286c418830d064a) (w 0x1e143c7808f0886 0x1b3a047c0a70042 0x1bc404780d7824e 0xeec312408f8062)) (q (w 0x1e3c5d680d681b7 0xc437880210f0a 0x4ac3c5408f811e 0x23e01886f1011e) (w 0x35e018812b0de1 0x1b3c3c580a71759 0x1e143c781270256 0x76601886f10042)))) (q (q (q (w 0x30a06bc0d70f15 0x76410281170c3e 0x1c422789fc864b 0xafc544879509c2) (w 0x187c35585790186 0x1e644748117109e 0x1b3c21583d10e9a 0x1e0c399878d024e)) (q (w 0x1bc401087850f1e 0x76404782510062 0x1cac192878901ae 0x1a6c2bb402183b2) (w 0x126427e4031822e 0x23e31d869d05e2 0x1e4c047872b0f11 0x1afc33e80310736))) (q (q (w 0xe2c3ca80a70f1e 0x2ebc3a68369063e 0x1e145d6842b07a2 0x216c3c840318f1e) (w 0xa2c2178794811f 0x1e4c00f874d011e 0x10a423087890736 0x29c01884930886)) (q (w 0x2ebc21583d1175a 0x29c048878f0f0a 0xc63c78785175a 0x7a047c0a70735) (w 0x1e545978ad3157a 0xda41bd8493141a 0x21a432088f506ce 0x1e2404787930662))))) (q (q (q (q (w 0xc436787850f1e 0x2463c2878f0116 0x29040478bc112b9 0x1a43b281191612) (w 0xc4367809100c6 0x29045398780811f 0x1e0c399878d00c6 0x1e5418684430f32)) (q (w 0x124450d84630dda 0x24624a878f0f0a 0x1d3417e8abf07b5 0x193c399878d003e) (w 0x21a4320836506c6 0x30c223801c8187 0x11843c4830d06d2 0x1e3c3c284911436))) (q (q (w 0x1e42048c091092a 0x30e47a876b0762 0x2dc58580b30e69 0x766034876501af) (w 0x2814480809d0ae9 0x1dac06182fd0732 0x7c0ec836306ca 0x24432086930176)) (q (w 0x1e243ca88690d7a 0xc64376830d0642 0x286c230846306d2 0x1e3424884950886) (w 0x1e143c787830e66 0x2463cc80310d9e 0x1904061c39b11e9 0x764395878910d2)))) (q (q (q (w 0x23c20f80d506d2 0xc43678091014e 0xf6c4f183dc811f 0x190432780c300ca) (w 0x64399878d10d2 0xd4c12e801f12ba 0x24cc20b8831067e 0x1b3c1f48421081e)) (q (w 0x23c43983690062 0x1e3c3c2872b0f12 0x285402286aa8033 0x110c1b4839b0f26) (w 0x185c3ca872b0f12 0x286c190859f0ade 0x1e3c3c288730922 0x36a00cc08f0032))) (q (q (w 0x23c4398019014e 0x279200cc7850f1e 0x72018c4d709d6 0x4943d1404588c2) (w 0x47437b40658e2a 0xe643b1408f8e32 0x30e1cc89068123 0x2f3206ac2a31295)) (q (w 0x6b44cb40db8412 0xfcc4a641d9829a 0x59e15f816684a3 0xa2e380811d0e45) (w 0xc7e5ac81211795 0xc8637381210e59 0x1e541f48b5f0829 0xda44294325872e)))))))) (q (q (q (q (q (q (w 0x29c3c583e90042 0x6042d689f8864f 0x19b43c6879105f6 0xdc41bb801f0d7a) (w 0x1e2c1f4802110a6 0x15ac4bb4181814e 0x102c2c683270302 0x27043c487850f1e)) (q (w 0x18c433a83770f2a 0x114c3c1878d06e2 0x844298899068a 0x606053878b07d2) (w 0xc9e1ca83bf11e1 0xfa405389c10f15 0x1b3a1abc7890042 0x1e2c429837906a2))) (q (q (w 0x47c01083e9014e 0xf8c61280d086a3 0x109c060898911aa 0x60422180f306a2) (w 0x47c01083e91132 0x6061ab80a70f16 0x1e2c1f480211319 0xc944fc4351814e)) (q (w 0x1e2c4e087890b5a 0xd4401083e9014e 0xc941ad879086af 0x19b41db858d0f26) (w 0x231c48c86bd0d26 0x1914182867506ae 0x27041a8837105b6 0x2264229878d10a6)))) (q (q (q (w 0x29c3c5802107d2 0xb6e3c18181067e 0xb6c19b852906b1 0x1e541bc86cf00be) (w 0x1e24221836906a2 0xfa44e0889910a6 0x29c3c5811f0042 0x2c2c2d4405f8302)) (q (w 0xb6e02f811f018e 0x47c16d80d70849 0x60417482e3014e 0x31343a4405f80be) (w 0xeb2053c07900f6 0x1fd206bc2e7096e 0x1e8a08fc3911176 0x2a020c0c78b16b6))) (q (q (w 0x1a4c35e42db84f6 0x240bb8a94864b 0xe5a004c0070016 0x12d406b433790c6) (w 0xcfe50386da81af 0x299c4d5825b0d11 0x200a110c221043a 0xcc434c41e383c6)) (q (w 0x37407c88b9087a 0x16bc1cb425b89f6 0x1d142b880c286a3 0xd4454b43578b62) (w 0x9141ab435980f6 0xd5e12d829d045a 0x4ec34c89050835 0xa740008245155a))))) (q (q (q (q (w 0x1ec2d7825b06ae 0x5d400f81f900f2 0x964134803083f3 0x1af435f888f11b6) (w 0x2cc200403182b6 0x1af441d88fd08a2 0xd6e09082c286af 0x15c41ab80b3122d)) (q (w 0xd5e00f86bd1076 0x18a4556835b0cc9 0xc400085c506ae 0x7e414f82f50b62) (w 0x5d40fb80d7166e 0x1e403b835902da 0x16bc12d403180f6 0x46407e82950a0e))) (q (q (w 0x96c08c407b803e 0x804546817702db 0x16bc00f8a7d040a 0x56c4ec873483ef) (w 0x164c134879883f3 0x135c35e883b111e 0x15bc18782e5075a 0x914051828104c2)) (q (w 0x16bc1cb81f90166 0x28e625817702b6 0x22ac2d88a9b0665 0x5b20fcc01f0d7a) (w 0xe5c00f81f9016e 0x28c10181b70b5e 0xac452087228147 0x2bc451e415982b2)))) (q (q (q (w 0xe5c0fb80a302b2 0x1ee018807b0b5e 0xe5c54b802d09a9 0x26a4465898e805b) (w 0x5dc625816c8147 0xc42d7801f005a 0x5d419b8b56805b 0xb61448031005a)) (q (w 0xc607d80ff0e71 0x24a207dc4510871 0xe443f5415994ca 0xa9404387a682db) (w 0x5de0aa81510452 0x7de35e883b168d 0x227a0fcc51d0bb9 0x126c2b94229973a))) (q (q (w 0x1d043f5839916f6 0xa840a8815702aa 0x2022130c0d704b7 0x32413082818b5e) (w 0x2fc1148b5884c3 0xb9c0ab828b024e 0xbb4175815502a2 0x1d02114c7010f82)) (q (w 0x5440ab815502da 0x4fa0b6c08d07d2 0x1841818053018a 0x2fc24983af0162) (w 0x55425d84b502ae 0x169a029c7c105da 0x18843098651116a 0x1c8c14589730c3e)))))) (q (q (q (q (q (w 0x1d3c0ac880c80c3 0x18402984430916 0x5b415b839b1012 0x1fac25d8279011a) (w 0x55413087a7054a 0x272c31d405382ae 0x12dc2a5836901ae 0x55c0aa87410972)) (q (w 0x138417c406182a2 0x45c30f80710926 0x110c1df844f0af6 0x18440681590a5a) (w 0x1d2c255839b1012 0x18615287eb0f7a 0x113411989fb0b7d 0x241c41d88b50c3e))) (q (q (w 0x1af4463811711fa 0x2c61cc87bd0e96 0x2c44068a830a99 0x205403082a50952) (w 0x1d0413087a700a6 0x1fac0a8815702aa 0x154c1c58b5880a7 0x5440ab8205041a)) (q (w 0x2c625c84b702aa 0x2032029c0c900a5 0x232058c20f0162 0x1e9a06bc95b0842) (w 0x35c40a80610542 0x16cc3c7406180a6 0x2b24280413f80a6 0x16bc25488091176)))) (q (q (q (w 0x2054463813f0f4e 0x1841cc805301ae 0x5440ab81550e82 0x4fc3d340538fd6) (w 0x2504012889e80c3 0x49c0788a4116b2 0x30405d87010efe 0x21c14480b1087e)) (q (w 0xbb417582e700c2 0x5540ab81510f82 0x16940ff406180a6 0xa2403b8921018e) (w 0xa9453e82050162 0x14c3e082a10f4e 0x864406406180c2 0x1c04093843f0d42))) (q (q (w 0x14c03086dd0176 0x4fe2b385c480c3 0xa2a0b6c0610e46 0x14c030816d0176) (w 0x16c42fd87a680a7 0xfa42c8406180a6 0xc9c119849112c2 0xaa42b084430686)) (q (w 0xe0c40a84a90d96 0x1e9c24d82a50452 0x16c43958aa51012 0x1ef43a584b70b5a) (w 0x1a4c41d806100a6 0x231c45a89190d7a 0x5440ab81550e82 0x11841c5831e82db))))) (q (q (q (q (w 0xfa44068491092a 0x55c2b888bb03ee 0x184029815502a2 0x5b406b88150e56) (w 0x1ec3d3416d80a6 0x133c395815b1236 0x201443c878f01ae 0x55425b84b502da)) (q (w 0x35e35e888f00a6 0x1e3c03083e71009 0xb041c5817680c3 0x2034350854b0a9a) (w 0x12e425b8061168e 0x45c30f86bd1076 0x5540ab872b0952 0x316440a815100a6))) (q (q (w 0x18606b80c901ae 0x14c53e82a50ef5 0x14e03082890162 0x1b72030c0b90451) (w 0xda411180f5025a 0x12e425b854b0a9a 0x16c43f580530ff2 0x16c4064825a8163)) (q (w 0x1e3a06bc281097a 0x2c414480d71306 0x9f206bc6bd111e 0x152c1b480f50172) (w 0x12d406b8805069a 0x14c3fc84b9096e 0x1fac0ab815502a2 0x274a058c0b10b62)))) (q (w 0x1e9c2a680d7840a 0x2ec38040b18162 0x5b602987f90256 0x147431a837d1725) (w 0x1fe43de874b0956 0x2c4406821700a6 0x2ef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116995523670302840),(1,1121515066619011186),(4,72846304054463144421294215),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,123707273224246),(13,18943669410322359421730861338883121186),(14,121510666362994),(15,14362787926),(16,12214255649),(17,109962371203209),(19,1540297598853234713),(20,1040455773099180175),(22,8523359635189950996526),(24,986390583378493498),(25,14429536280),(28,1008889885925007393),(29,4243165518150721036314),(34,1013431426622922866),(38,13624287371),(39,1941675),(40,136901748514995),(41,1876193),(42,85771571142672),(44,111230030895666729744859183),(46,14362001441),(47,119309226369078),(48,125906363400225),(50,1008908581581832225),(51,66528037503049),(56,53171411991295245658427545308035973154),(58,1040428282691068039),(61,614088082847680097930114859123),(62,648596970684858415),(67,14429937839),(69,564568668072138020313843867800),(70,16711983320),(71,107212853936161),(72,517972787194454103),(76,59380809293866),(79,9150639005135377670199),(80,14362820694),(81,9187564043226314358899),(82,66498742345067553988214924),(83,1008902533597487137),(88,1974501),(90,1035928528602734689),(94,9187491977384999534737),(97,522480784801194034),(101,123155503128600),(104,968354193495605302),(105,1558330689396105290),(106,517946396431851546),(107,1450043),(109,3991996744684384869592982791661288652735299618),(113,9529942058),(116,123155772473377),(117,85233218223848497688494090),(122,53332421509152),(123,1441283832623259680),(125,12765664862997775097882),(131,14020070494798304485403),(132,1013429227599626264),(136,9150620989089882620001),(137,8855491099954480889904),(139,413),(143,1117012562073550935),(145,9597673518),(148,53332219731985),(152,80273610948643),(157,873790146729820294),(158,873792345753075846),(159,262173),(160,124804368777350),(161,123709487775768),(162,14905419600110310195234),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,62129588371516),(175,2089335797133173826439968242941962),(179,777520040665255825968759955489),(180,13355929156955920621615),(182,15369691169),(183,1121499123834757255),(184,1085494518957400233),(187,111229624495273434266607648),(188,819750800968704134),(189,1035923583082487942),(190,1035927981128999046),(191,1035927981531652230),(192,11437990234283249131616),(194,72846414748439485005226118),(195,1121523315976634537),(196,62129588273200),(200,100953940049995807583232080),(201,9187577558973267247304),(202,128103306305670),(204,63225878470698),(207,1585320401255989325),(209,2170465435547780508135207559380998),(211,9150666053128802877545),(212,10994736874783114616842),(213,747805852612901954708832616486),(215,132502896615563),(216,1058442131310518414),(222,837765199746654346),(223,343),(224,1053937981860438154),(225,1053944578930204810),(226,1053944579064422538),(227,544998783407841367),(228,63779258458189),(230,1711431636585504828),(231,63140682836628136580608174587552268354),(232,1657386792259289135),(235,69519949760647998655356982),(236,8486344547104082747565),(238,1121528813870252205),(239,66498447057536491931697290),(240,1085481872090595501),(241,1117015867520909405),(245,1360149213027319846),(249,75264524655623515695079595),(252,517976086736068650),(261,13577348635934796931113),(264,1585320401255989280),(269,8412526042863006523531),(271,1058472368484507787),(272,75264524642111066874454191),(275,8892168412026620747834),(286,120410953146523),(287,4464634546622512685081),(288,55497297290311987246705499096362401806),(289,8338887703498350567538),(291,8855446079355061403737),(292,1085496714558021798),(293,837769598330101906),(294,56826413423925238221193362),(295,1085491219214647472),(296,544997684231807063),(298,120410953375858),(299,9187564043223428407462),(300,136904768463029),(302,8117522241875204046988),(303,58830449360938),(313,1121499123901980838),(319,616566985978867816384903127154),(321,175925014822929),(322,9150458859502760444038),(324,1425454),(326,427411269541433626037819477481425268195334),(329,517946396431958042),(331,8265109705263225643104),(332,1080963973845483579),(336,1532018),(348,12685099164),(349,6509953049),(354,175925820260384),(364,170435509936178),(365,75262495293066586417733690),(378,68915745429563624255717533),(379,136905640812658),(384,70730536107031019956355210),(385,1099002567986659442),(386,14942313113000029519938),(387,1040455773166362759),(388,117661167575174),(389,69521278381153046150840435),(392,931039112868096016611281748041),(395,72846193360509346443264194),(397,1044962122311344342),(398,616566986015765833424005963970),(399,6641602578040793202721),(400,1116978479159509025),(401,53198934853679317580349574),(402,371),(403,517967839459205205),(404,12282052632),(405,517970588104065111),(409,103372308143979643743690822),(410,1116978477213294620),(412,9187564043226246914162),(413,1504264402646474766),(414,13355929156955450859567),(415,8264825971336050040848),(416,2332742054721878788405403396096014),(417,1630361895557636173),(419,1121528813870227632),(420,13318999609771288756258),(421,4624934147330646503405674399219864),(422,8560329705972183711912),(423,9187559534127987425395),(424,15235244147),(430,6863017558368448749683),(431,128657491705971),(432,183623811153990),(433,183623811153934),(434,183623811121166),(435,183623408467982),(441,968360241749172248),(442,134704402956403),(452,1085494517279613073),(456,63228026224727),(459,15705333875),(461,1925234),(463,21476286524),(464,1368119),(465,282280555386464868729455443995),(467,136905641074802),(468,8486497689285307326664),(469,1121523865061326963),(470,1044962122311319752),(471,981902380739747986),(473,75264524642111067210317939),(477,136903225057395),(481,564568668145934015354621149298),(484,9187559539076595622088),(485,481918149437308975),(487,1080966171660525626),(488,9187505493130475708561),(491,896339319089546933522122850346),(492,1585320401054597152),(493,188022394642514),(494,188022394642502),(495,1121522766153703619),(496,63777848918048),(498,544998784414605372),(499,1040449723167072289),(502,122408203798455938494070850),(517,9187505488733838868674),(525,136904701403248),(529,9187505488733100589209),(532,9150598488137800417432),(533,8412728725738234290321),(534,614085967264501865862003212471),(536,9187505493132220842129),(537,9187564043226314358957),(539,103372345069028727178813531),(540,12765664863547799822362),(541,1558296054712582170),(542,12765664862997775466522),(543,393248),(546,123314123386406113793802265),(547,981902930294153331),(556,1080980472493310064),(563,1053965467771551777),(564,3579082722150455705617),(565,1540284404713701401),(567,34760196396652087829258272),(568,1540284404713799705),(569,1585333595798052896),(570,596756016009297068013580206256),(571,3959816224),(572,85772108693537),(577,1585320401323098192),(578,1585320401323098144),(579,1585320401323032608),(580,3221487645),(583,104580385368306145383096346),(590,194620672491619),(591,194621209362531),(593,8671014676764995158130),(594,1121523865396904051),(595,1062978720112394410),(598,1666451723256750181),(599,277330306866150144393750085666),(610,123314123386405015691821122),(611,114860719424482289627127837),(612,12987052816778924843040),(613,123155504037921),(621,1657386792527863855),(626,13282160193960348811304),(627,13282196222757367775272),(628,13282196226605859799080),(630,62126433886240),(632,8264798946442770391065),(634,1121528812326477993),(635,1121528812863619241),(637,347),(641,508966136889966640),(643,127005338452103),(644,1117024656701653080),(646,1053965468308422689),(650,981863890114289680),(657,1121523862913581171),(659,69521647356570215791648968),(661,9187564045425672847533),(662,63779258589244),(665,131957301805228),(667,1116979029653635192),(668,14020966711679276359740),(669,508960090381312032),(670,130872714015390714659561527),(671,3549773284930045095102916887576602),(676,2454451369135417437959333020500002),(682,11142617126028152455182),(683,616566985868173862585851461747),(686,75264524642110517722882162),(689,1013429227600052344),(690,8892357587952800907417),(692,9187564043225575850098),(693,1450016),(697,517972787597107282),(702,2434171436923296868801944423374882),(703,8412728727937257513105),(704,1053928080953532491),(705,63778922659872),(706,62126366777376),(707,58829979230234),(708,136355885252788),(709,9150593986729276547159),(716,72846193360510444545376413),(722,873792346491412614),(723,114860719424477891580616733),(725,1585381974309830688),(729,7718002743),(731,113652604392411076950990896),(738,432),(739,14351864145614343323654),(740,837755302798901281),(741,14315123789751604543522),(742,8486511163792654278743),(743,15089733908562725388294),(744,15089887040847405711394),(745,129204361674891),(746,481941791085092944),(747,2842939),(748,3547451),(749,684627416971264024),(750,517973337956999210),(751,3186971),(752,7261716727097430492021553269448794),(753,3318049),(754,202317723697169),(755,463901001343385614),(756,3187043),(757,11745312907),(758,517972787932479526),(759,3186987),(760,8486484121854327742506),(762,3350827),(763,12483747926),(764,74962293200719307437867208),(765,483360),(766,303),(767,8634085085595334041626),(768,3547439),(769,282280554095039643588122443794),(770,9150422813659485626426),(771,1085496168627806416),(772,123709555286161),(774,614091105974070521880817033358),(775,2028404386284037923462673126735878),(776,3547447),(779,75264524628598619060584605),(780,3416379),(781,13208332681419566800943),(782,80273610948709),(785,8633783371911648034922),(788,3547457),(789,175929444229161),(790,981870490875019297),(792,14942313105852063088706),(793,1035908187906162790),(794,1842027225860554784),(795,15052993570294320398402),(796,15101263965),(798,9187564044322335940742),(800,3514703),(801,1053921485226065969),(803,9187564041576979849410),(804,1035946675981140168),(805,4243233078744013266991),(807,3514711),(809,255045874817356928055368753158),(810,3514715),(811,1080944184179867760),(815,3514721),(816,963870386017157263),(818,702641815480746012),(822,3449191),(823,1044962122311319761),(824,1121528813870080169),(825,4464634536726975143968),(828,53332488618016),(829,1080992568462647392),(830,3481963),(831,75264524642039040540377120),(832,1116972981198831736),(834,5387097863744825712655),(835,1080983763846643793),(836,75264524642111064458494120),(837,1504264404458881038),(839,277330306866150144393750110242),(840,3154452512),(841,3449203),(842,4464634536726706257937),(844,1053922586415644778),(847,100953940049995807582715918),(849,1040455772025577647),(850,8486322025257252274310),(851,981863889644036125),(852,15705358563),(854,1666395090622799925),(855,32989308600346),(859,9150666050926625734753),(860,833263249520951440),(861,175929444237359),(862,420),(863,424),(869,1711434386572542012),(882,557137400505433956080138977418),(886,8892357587952331268290),(904,13208413748962376736809),(907,136904298914000),(917,1794162),(919,127006881923177),(922,819735405792378934),(924,837749804301860922),(927,62126433763345),(930,981864992377716826),(932,1008886590141939808),(937,4026925088),(939,15101198429),(943,175925820129309),(945,58830046847058),(947,9150666051479267909830),(948,544998783004925981),(949,508963388580306958),(950,1008885487811043375),(951,106393515591103980252037152),(953,1121523315305160857),(954,1540294300586934359),(955,1035945571703783440),(956,1008908581313396769),(959,968376734692081697),(963,32438814482449),(971,109420847483397314911625258),(975,8265105217604838694970),(987,113648177709826071799431264),(1004,131953073455136),(1036,12483526717),(1047,12322934004627232448586),(1048,1026942225639678146),(1049,1121520015293997209),(1051,9150621011627119288416),(1052,123709488234649),(1053,3449209),(1054,3088705),(1058,4464634536726706651168),(1059,1163291),(1060,7158178969948368552070),(1062,8855473083357954695207),(1063,8121122904),(1064,1080987066341130273),(1065,53332220182560),(1066,3481959),(1069,6912933975),(1070,1053944579265749130),(1071,13651108582383788974135),(1074,11142297321521979711530),(1076,428),(1077,450610),(1078,11142315338119512449038),(1079,21475319856),(1081,9187505493131415535773),(1083,1121528814205984944),(1084,1044962122311065775),(1085,72846340947973834647601346),(1087,3121505),(1088,183628039012422),(1089,106394622792077815088644128),(1090,963850593868234838),(1091,6715272446999947296814),(1092,544988887400505424),(1093,3481935),(1094,132506252411081),(1095,3449143),(1096,175924612169745),(1098,837755852756664378),(1099,539769061058762446553242501160),(1100,53332488683552),(1101,3481903),(1102,684623018655924248),(1104,1585320400987529296),(1105,1121528814071259185),(1106,3948067150367910387726),(1109,3449175),(1110,221199),(1111,463901001410535438),(1112,1121528813870096557),(1113,1116992769656299574),(1114,3416445),(1115,14315123807345938333762),(1116,102814740168794),(1117,8121114712),(1118,123323420558933362301485088),(1120,1040432130981970062),(1121,8486484121853924925523),(1122,75264118800228997450621128),(1123,416),(1124,1035930179346415677),(1125,9187564043226314383574),(1126,128653330300989),(1127,26391433527310),(1128,1504261105521393678),(1129,8634112177563386011744),(1130,14698127495),(1131,481918149437284378),(1133,3481969),(1134,14020070494803673833564),(1135,123159933321309),(1136,131957301846188),(1137,11585037195888474431514),(1139,1504258905759424519),(1140,8121024600),(1141,3959832618),(1143,544999333834850364),(1144,63779392733266),(1148,132506990542897),(1149,11142315338119445266446),(1150,66528171753532),(1151,1414189110826254383),(1152,1666398390298755122),(1153,1657386792527921199),(1154,7584178193),(1156,26391433527334),(1157,62129588420650),(1158,8892393616199057277072),(1163,113648177610738079072419930),(1164,3416427),(1165,1396179110363324454),(1168,11745312913),(1171,131951059410991),(1173,1657386792460615728),(1174,3154378769),(1176,8412728726839155589314),(1181,8412728729038447247554),(1182,1693419988130127897),(1183,235851083300934),(1184,10335953035),(1186,7583686688),(1187,15101264077),(1188,1117016417008984216),(1189,517946946456313882),(1190,66528037625944),(1191,15101296841),(1194,5387097863744825597977),(1196,12618608894186114187351),(1198,819741454247182390),(1199,7158129430352400441490),(1200,2454431560583041301546289728946210),(1201,1558298803491651610),(1202,1504255606821888014),(1203,74962256289170577322721368),(1204,106394622693016218626695200),(1206,53332421525578),(1207,247615514018863101733507317766),(1209,21475098653),(1210,1630365194696540234),(1211,1121528813870252208),(1214,132502963167313),(1215,132505110650929),(1218,8597218666330316988586),(1220,14698127502),(1221,1585329197751697440),(1223,1121528812863561843),(1224,9150670557278186627245),(1225,96768432914478),(1226,96768431890447),(1227,8486322025807343861928),(1228,108203104088588605979025455),(1229,11807033183452638486588),(1230,1008927826593251472),(1233,1558304301117038618),(1237,1121530463808970968),(1238,1085494515534741673),(1239,842269349196734606),(1240,15101296721),(1241,123709823844433),(1243,14631510227),(1244,15101239504),(1245,1085474174569488529),(1246,1121528814205984976),(1247,1026919682631098536),(1248,53332421574688),(1249,1842027227269890082),(1250,15101263953),(1252,7158165463545855164550),(1254,75264524655623515829674192),(1256,2028456387322249135360833805762570),(1257,483376),(1260,450598),(1261,123155772538913),(1262,62128917282904),(1263,127006881423399),(1264,127000640020519),(1267,491552),(1269,1080947483117223969),(1271,8634112156672665083962),(1272,67706708771828323725033504),(1275,21475319840),(1276,8634112154473641828406),(1280,9187564041576979857602),(1281,21475270688),(1282,517964540790104090),(1285,14315123789751940145186),(1286,8412728721890346549405),(1293,8412728729037172129949),(1294,14905419600110645796898),(1297,126454307012669),(1299,8892357587952868163778),(1300,202317723664461),(1302,594277717488507509180875276428),(1304,8892357587952868188354),(1305,13208918158718316372038),(1306,1085463729074946190),(1308,8633913992245169733770),(1309,1085463728604979342),(1311,1085496716772638891),(1312,12550643854),(1314,235851150450770),(1316,1504317181688242246),(1318,837748702038335546),(1320,1657386792460615727),(1321,12282052694),(1322,1008885487811026976),(1323,8633913992245169840270),(1324,100615784054812),(1325,117659959230603),(1326,321),(1327,7158124910807975280774),(1328,119861196963930),(1329,8523413684433464967302),(1331,1121528813870317752),(1332,8486511180284925698087),(1333,1121528813870399654),(1334,1414162722278776874),(1335,1540294301392265303),(1336,132506252443793),(1337,299615645351229325294250188834),(1339,1504258906229702670),(1342,491568),(1343,123155772080189),(1344,837768498281513018),(1347,8412526042313250930856),(1350,102816149790859),(1352,1085496168627437740),(1353,873797845257437327),(1355,1040455773099180166),(1359,1008891537675518010),(1360,123159598211216),(1361,9150593952648576835612),(1365,136905372786883),(1366,96217066496016),(1368,119857237205085),(1369,1116971880478941265),(1370,1013429777423040668),(1371,8892357587951122882713),(1372,6936818044912748806298),(1376,8412728728488221622417),(1378,121510666248348),(1379,123709689503900),(1380,15100256345),(1383,8412728724089973784721),(1384,11812593799),(1385,1085496168560730313),(1387,107212048482320),(1388,62129386946608),(1390,1008923974476701785),(1391,1117015863091470423),(1392,10268786742),(1395,1117015867252736089),(1398,9150688561780017922200),(1402,1121528814071316649),(1404,8412728725739174199490),(1405,68917073748282960992985282),(1406,702640713217220636),(1407,15571148995),(1408,335),(1410,106664910217354),(1411,15100256337),(1412,10537255051),(1413,11745337483),(1416,1121530463808970936),(1417,7158165463547801387146),(1418,873798944769032330),(1419,8117414168678488023180),(1420,1085491218274975889),(1425,103371422700298190545748056),(1428,13355960682153648021546),(1431,68917073748281861346967709),(1432,544998783004704797),(1434,124806650757288),(1435,1026919682631073959),(1441,7859263338288086687922),(1442,1116992770998689846),(1446,12618117945200271351833),(1448,247617327739620402908436430882),(1449,1612345298024849446),(1451,1040455773099319471),(1452,810742502202146832),(1453,170432020308023),(1455,75264524655623515695136942),(1457,13087727702),(1458,1053941280395296874),(1459,8523413682784197525638),(1462,1008926170479853643),(1464,67707889381477186628796509),(1468,127006680727726),(1469,1035926881885814886),(1470,9150620988537844391975),(1472,1121520015294005401),(1473,12322888965331752198158),(1476,132502896590993),(1484,282280555275775397087943393307),(1486,10537279627),(1490,1085497267669303441),(1491,21476286523),(1494,8412728726287990104209),(1495,8412728714190879137937),(1496,202317723664401),(1498,1693419987324903511),(1500,1013427026764472460),(1503,63225878470688),(1509,810742502202245148),(1511,9187564045425673085073),(1515,1585329197751689248),(1518,1657391190909968401),(1519,1026919682966642856),(1520,9150639005135377129515),(1521,8855491099955487432747),(1523,1080947480969617441),(1525,1080990361923018823),(1526,9150422813660022513722),(1531,102814740168732),(1532,56826155056903920744022156),(1540,8634085150470546735193),(1541,7896044216647773003834),(1542,14698029195),(1544,1116971880478531599),(1548,846779545692618803),(1549,74962256266689966742110352),(1551,9150548933144977547322),(1552,981886983817895994),(1553,8117553800061904306330),(1559,1504317181419773966),(1561,69823804974943134240817286),(1562,8634040080387332194393),(1563,7158178974346951868550),(1564,8486466127797655748697),(1570,74961665921321318558793817),(1571,9150666047630171045977),(1572,9150593984536695742522),(1576,9150292205975515480184),(1581,14497276099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac0bb85ad1011 0x1fe429d82c50892 0x2c440687a700a6 0xec06e892082ef) (w 0x1dc4c487eb0892 0x2d640928723054a 0x187c3418177025a 0x1fe45bd87a7022e)) (q (w 0x55c0aa815100a6 0xec35d82888077 0x2c440681170c3e 0x161201dc7a7054a) (w 0x2034144834d00c2 0xbc3d381510162 0x12d425b84cd099e 0x1844132402f8076))) (q (q (w 0x133c0ad80618b8a 0x8dc3c784b5096e 0x12d401788790f1e 0xbe01d87a7096e) (w 0x564224872b0fd5 0x2c440680530ff2 0xee01787a7054a 0xbc01d839b1011)) (q (w 0x251201dc087005f 0x203401d828902da 0x16c43f5403b8162 0xbc02987f90892) (w 0xfa40468c44805f 0x203402987f913ba 0x55c0aa803b0162 0x1eb2017c02f02a2)))) (q (q (q (w 0x24fc434403b928a 0xb941e2819280a7 0x23605689b7075e 0xc0a056c2371201) (w 0x10aa058c39b0d52 0xbc1774151805e 0x55e017893082ab 0x27320b6c02f0dd9)) (q (w 0xbc0094177805e 0x3e017800e8027 0x102a0c9c02f0765 0xbc51841f7805e) (w 0x8a60178a26842f 0x108a12dc02f1061 0xbc18e4261805e 0x9f60178ace84f3))) (q (q (w 0x21ca140c02f150d 0xbc5d7428b805e 0xaa601789be852b 0x2cba15bc02f1275) (w 0xbc50d42e5805e 0xbae0178bac85cf 0x149a176c02f1581 0xbc17a42ef805e)) (q (w 0xbe60178ab685eb 0x2f7a187c02f15f1 0xbc59b431d805e 0xd36017887a866f) (w 0xf421abc02f1189 0xbc2ab4359805e 0xdde017868886b7 0x28321bec02f0c19))))) (q (q (q (q (w 0xbc2b24383805e 0xe760178646872b 0x10c218bc02f062d 0xbc50043af805e) (w 0xece017857e8763 0x16621dbc02f08e9 0xbc1e143c5805e 0xf4601786168787)) (q (w 0xd2a10dc02f0435 0xbc045434b805e 0xf8e0178afa8117 0x882004c02f0011) (w 0xb9c114402f805e 0x88616f82e905c6 0x9ca120c24106c9 0x7fa015c2750056))) (q (q (w 0x97c32081971102 0xb3c16582c910d2 0xd84041843e83ff 0xb24434864106ce) (w 0x81411186d30596 0x7a413441ff83fe 0x97c320861106ce 0xb2c16488690b8a)) (q (w 0x7a60ff8289059e 0x7fe16682cf10bd 0xd860f4839b0f89 0xd840ffc32503fd) (w 0xd862d7879a864b 0x7a60f487c5064a 0x1ecc16682c900a5 0xb3658083668593)))) (q (q (q (w 0x7fe1b081ff0735 0x1f1435f867d12e9 0x1f2416782cb03fe 0x32416441e983d2) (w 0xaa20f4c1e90f06 0xa82015c02b02de 0xc6c0c3416f86a2 0x1eec09686d4830f)) (q (w 0x198c31482c683ff 0x94c2e842a98422 0x21ac4f38691040e 0x7a409582bb088a) (w 0xb2608e875e84a7 0x171a165c9f70f59 0x1ae0f4806d00d6 0x25143ca884d04d1))) (q (q (w 0x1742167c6bd111e 0xc6e0f484450d22 0xa22188c4dd0621 0x17343ee4325810e) (w 0x25dc55083aa86a3 0xfae1fa83d886c3 0x1392200c1e913a1 0x17f4436440b8cee)) (q (w 0x1ffc1238128882b 0x2fc14c44198e0e 0xa6639585b10f5a 0x90220fc8d1103d) (w 0x258a211c8690c82 0xbf4200896f01ce 0x11ac0cf839305e6 0x1d643ff824708e2)))))) (q (q (q (q (q (w 0x45c32c87071016 0x1f8443486550c9e 0xbc44ef8bea81cf 0xfec013859704d2) (w 0x540738359104e 0x45c34d87070136 0x21a432785c50c22 0x3043f082990fe2)) (q (w 0x17a43cb40e78166 0xdbc20088b7034a 0xe4c1cd8423103e 0xf741ed885b05e6) (w 0x193c40587590eea 0x1fc435f867d10d2 0xda4145419f83d2 0xfec1f788270846))) (q (q (w 0x106408c8063033e 0x3043f080e70dc6 0x202c3ac809b002a 0xa643f880b30e0e) (w 0x2fc3ca40e781da 0x187c16440e781ce 0x1ca40598707022e 0x2f9c4e040e781ce)) (q (w 0x91c3ff82990fe2 0x1eb20cfc0b30182 0x9020d2c0e70542 0xfa41f7849506d2) (w 0x190432781a50eea 0x18c06087e110d2 0x202c3ac809b0232 0x2cc38382990fe2)))) (q (q (q (w 0x67c07387ad01f2 0x67e0f481a281cf 0x173a0d1c1e907d9 0x7a431841a583d2) (w 0xa660f48636848f 0x25820afc1e902bd 0x7a400d42f383d2 0xbf60f483048037)) (q (w 0x73a182c1e90c1d 0x7a453941cf83d2 0xe4e0f484c486df 0xd021f6c1e91179) (w 0x7a42a4434183d2 0x108e0f48b508833 0x1c2146c1e90519 0x21344ec407183d2))) (q (q (w 0x1ca20f4c7950512 0x11ec01c44278242 0xf461e883b08073 0x1ea0bfc18502fd) (w 0x83423b407b810e 0x5f60a6817c830b 0x308a1f0c45707c1 0x1a40f6425b84b6)) (q (w 0x5d412b442b841a 0x10be14f89e684af 0x21ac434855b1489 0x156c1334431909e) (w 0x3bc40c42678b2a 0xbc1b0444581fa 0x16dc3d8436189d6 0x29f4341869b054a))))) (q (q (q (q (w 0x147404c4453822e 0x92c18185890836 0x70c34c874502a6 0x5040cb839b0e56) (w 0x26609e82e105aa 0x56c39c823700c1 0x50409e82d109aa 0x92e224846e80c3)) (q (w 0x114433280b90149 0x10e2052c2e10886 0x2fe2148c2910bae 0x39452c44578172) (w 0x29414880dd08ae 0x16b43a28b63054a 0x6f40a981d503a6 0x1843c286a3038a))) (q (q (w 0x4f41688141032e 0xe6c0e240618e72 0x50403080990d46 0x1d8a030c13d05a2) (w 0x2663a2866508a2 0xe6404c80f108ad 0x54c2d88b630e8a 0x6d40ea81d30d32)) (q (w 0x26609e80610542 0x1a8c0e085af00c1 0x26409e814105a2 0x6b40c583368133) (w 0xb445318aff09aa 0x794043802c814b 0xa840528a6302a6 0x18409e82d10282)))) (q (q (q (w 0x2ca43a240618132 0x2662d785b10d32 0x1cd2052ca6f16c5 0x1ce431980a50332) (w 0x2640e285ad0e8a 0x21a435f864f0cfa 0x184319813d032e 0xe6c15081c48133)) (q (w 0x5f451c40998132 0x38c39c40a58386 0x38e03181970542 0x193c0648a6f1109) (w 0x211c149417d90d2 0x6e439c817d0e6a 0x1afc33e8b290f8e 0x184319819701c6))) (q (q (w 0x4f404c874500c6 0x56c5a98b6281c7 0x28e405288550936 0x1cac2d686bf0d32) (w 0x38c2d880630c66 0x29609e80610132 0x3cc35782ab0cc9 0x29dc44240e381ba)) (q (w 0x1f4c2a783df06d2 0x19940fc87690f96 0x110c230869910ba 0x1104395804f0b5a) (w 0x65c434864101c6 0x16c439c80a50c66 0x4f403082d305aa 0x1f2c490890c82fb))))))) (q (q (q (q (q (q (w 0x1a6442e81f901c6 0x65c395804f0b5a 0x16c439c863305be 0x5f409e80610132) (w 0x5f617d82cc81c7 0xcc40be80871109 0x1a6405280610c66 0x38c3a280990b5e)) (q (w 0xcc09389f68317 0x5f421a80528333 0x1b540cc888505f6 0xa9435780dd1242) (w 0x1ce431981170c3e 0x29407187450316 0x65c09e80610132 0x158204cc01500c3))) (q (q (w 0x21fc24340a5897e 0x62e257859281c7 0xa5a0ccc1b10511 0x25043a441b18182) (w 0x31c14380c1153e 0x1024172825c836b 0x7600e84928373 0x46e396811b0dcd)) (q (w 0x6f617384470089 0x1e8a0e0c3350e51 0x1fea0e1c7fd082a 0xc720e2c6df025a) (w 0x6361008203031a 0x1104169808b0921 0x23f408d408b88c2 0xc5c1e1827d069e)))) (q (q (q (w 0x251c24a844308ba 0x46e04781430922 0x10241f182ed08f1 0x324045808f0236) (w 0x32404588190176 0x354395408b8176 0x8f401886650042 0x22c06e80ff01e6)) (q (w 0x82045c0c1018e 0x8f4018866501aa 0x31c06e80ff01e6 0xc604582550182) (w 0x31c332811d0065 0x303423c40d58182 0xe0a06ac0d50176 0x2ec230894f0696))) (q (q (w 0xb541d2803101aa 0x4ac01940318116 0xc406080c70e92 0x2ec60684ca8117) (w 0x276a018c0310116 0x3560d8808b8176 0xc405d803914c1 0xe60458b9d01aa)) (q (w 0x25404b818f0069 0xe405d84ca806b 0x8142a789268073 0x55c0de8490812f) (w 0x2ec093889c81ab 0x31c1ea80110daa 0x46e05d847881ff 0x1b420c7c0ff01aa))))) (q (q (q (q (w 0x16c0dc41bd824e 0x4244aa841101de 0x119406084970822 0x104423c405b818e) (w 0x16c1874109892a 0xca02dc0ff0212 0x3040638017024e 0x2ec10b8a2c802f)) (q (w 0xcc232818e8067 0x5c0778b090082 0xc408d80ff00b6 0x2e2414440338072) (w 0x47447e872c80b7 0x124c22182e51032 0x1a02077c40f002a 0x7407780ff9176))) (q (q (w 0x31c24a83e9081e 0x2f2a00ec0bb0286 0x5240a3811d05d6 0x316c06080c70296) (w 0x1d9c31940ef8286 0xb5c1688015129a 0x10240ab856308b2 0xe1c07783e9081e)) (q (w 0x2ec00e838b0702 0xcc01c8031018e 0xf9c1778490803b 0xe040ab83870042) (w 0x274a018c0110192 0x83c53e40ef841e 0xe2c08e87290213 0xa245ce88190286)))) (q (q (q (w 0xe4019801d0062 0x15c01a40318176 0x20e424a840d02ae 0xc40378011018e) (w 0x7601c8033003a 0xa22018c1fb0511 0xacc08540338446 0x14e42c94039815e)) (q (w 0x21ac14f8c1880af 0x74064802114fa 0x250408c8927008e 0x74043828901fa) (w 0x2ec0a8877e815f 0x22bc3198b67003a 0xa2410780c90282 0x18c0688657010e))) (q (q (w 0x30405d877f1482 0x2bc00b801d018e 0x1141f480fe815f 0x29c424a87170efe) (w 0x31c00b838b0176 0x5e057801d0182 0x8842d880d5061d 0x3f44a080bb08f2)) (q (w 0x7405780170022 0x6c200ec08b002f 0x2ec06584cb0256 0x1d1200bc017003a) (w 0x1874043828904a6 0x2ec1b980c10262 0x3042d880c90e6a 0x760da8b9d018e)))))) (q (q (q (q (q (w 0x30439c80170bf5 0x7600e80c7173a 0x1c9c05b80b30c45 0x11ec2868467024a) (w 0x56c39788e8808b 0x214c4be88e8810f 0xf401f825e8117 0xfe10e8288807b)) (q (w 0x282a057c1ad0511 0x1dd43fa406b80d6 0x3fe0eb878881ab 0x226442785b913cd) (w 0x22ac13383da8217 0x1e8208dc83b111e 0x56c13441318496 0x55e4d683768287))) (q (q (w 0x63e1b4820512ed 0x6b635e88ab12b1 0xa22098c1310f45 0x13d414441b1946a) (w 0x22ac08d80d4836b 0x46e10e81d881ab 0x7c20dcc3990ae5 0x10020e9c1350266)) (q (w 0x3ea0eac44f089a 0x178c09740fb820e 0x4be15189e6820f 0x274a0ebc5fb0f01) (w 0x20644f341d98afa 0x62e157818a83e3 0x8420fdc8bb0f61 0x164210ec7a31892)))) (q (q (q (w 0x81426b82c5107a 0x8f62b8854f0a96 0x20ec162897f0b21 0x16fc35a86b10c52) (w 0x15c4152823d0a36 0xdac22a8486847b 0x100c156818a8497 0x45c0fd89e70d36)) (q (w 0x62e3d885710e6e 0x64129c12f0e25 0x976351828884ab 0x10fa133c4c91105) (w 0xfb20c5c7a30316 0x92c239829907fa 0x4cc0f587588497 0x7ae1be82888267))) (q (q (w 0x2944105836d0831 0x1eac3d6851d041e 0x45c34187a50f62 0x1eac1f287ac850f) (w 0x17fc3f342918f62 0x1f9c5b6843c8527 0xff420181ce852f 0x1aac22480f51382)) (q (w 0x148428541cf822e 0xbe4381419d833a 0x207a155c7c30e4a 0x160a0d3c1a70a8a) (w 0x12c42df42cd8a36 0x29bc3fa42ed8966 0xcc40be430f903a 0x19a18ec063062f))))) (q (q (q (q (w 0x19e00b805d07ee 0x1ae202bc57b00ad 0x232c4bb8a67005e 0xcd6275866f0866) (w 0xbde17b827b0b41 0x153a1a7c0f50f41 0x104c0c9436d809e 0x104c4c7437386b6)) (q (w 0xd7613b835c86fb 0xa942b782cd10ed 0xbe02f89ab005e 0x4d409c890b0ea9) (w 0xe24251827e8273 0xada111c4eb0446 0x1a1a166c4910c12 0xada108c3d90422))) (q (q (w 0xade16683af083a 0xb36249894f071d 0xf2a022c0450ff9 0x1e82153c233054e) (w 0x6fc1c0c7a914de 0x73e2b881ce837f 0x1e821c1c39912d9 0xf3c1a7421d843a)) (q (w 0xe2605b8680870f 0x99c0f183f30421 0x84610f838883c7 0x1b62133c5970f61) (w 0x4a21c4c6c70b4e 0x4a637986d117da 0x15c448d80a50b25 0xfec21840a5846e)))) (q (q (q (w 0x208c0138704874b 0x1ec426387f4875f 0xf56031876a8787 0x1ea440e88c30159) (w 0xb9444682e6815b 0x10c43d84217842e 0x1dd2172c0a1183e 0x72424e86670346)) (q (w 0x1ec43d08571038e 0x68e434864f0f5a 0x5e20b5c16b0511 0x6ec144417983ca) (w 0x5ce0b982888377 0xa220e3c1fd0511 0x80c14441c98402 0x6de0db828883fb))) (q (q (w 0xa220bac1750511 0x1dc144407980f2 0x7d60fa828880ef 0xa220bdc1e502f5) (w 0x297c14442018ba6 0xf660f28a628407 0xa221edc95f0511 0x2ab414442818502)) (q (w 0xf8e589828887bf 0x18f21f2cb150511 0x2b4414443e783ca 0xfde549828887db) (w 0xa221fdca8d0511 0x21e414443fd9182 0x100e4d782888803 0xa22204c5eb0511)))))))) (q (q (q (q (q (q (q (w 0x7945af440d9322 0xc1e18382888823 0xa2203ac0750511 0x24841444413930a) (w 0x6be0d78288882b 0xa2217ac2f50511 0x7940bf441d932e 0x10c60f287d882ff)) (q (w 0xa22219cb570511 0x28ec14444359376 0x11363528288888f 0xa22180c3010511) (w 0x4144444f9616 0x114629e82888003 0x1552124c2490511 0x2124144445583ca))) (q (q (w 0x116629f828888af 0xa2210dc21b0511 0x7cc144411b8236 0x87e10f828883e7) (w 0xa22004c0090511 0x1ec144445d8a0e 0x29e053828880f7 0x7a222fca570511)) (q (w 0xd8414441e983ca 0x95e12b828886c3 0xa220c6c18d0511 0x7945bc415782ae) (w 0xd761ae828883cb 0xa22108c2110511 0xbc14442238446 0x2c0088098805f)))) (q (q (q (w 0x17600b805c8133 0x2dc059844f0e71 0x118e22589a28513 0x119600b86610231) (w 0x99c01389e104d1 0x99e3d886f30c0a 0x9c13482f1010d 0x21a4327801f186a)) (q (w 0x9e38285c50c22 0xfb2043c421128d 0x1eb2163c2c7040a 0x9463d187a904a2) (w 0x7c233c0bb17d9 0x1ea43d18251129a 0x94613187b10f5a 0x11ae05b80b312cd))) (q (q (w 0x2cc237c0a70405 0x11c609580cb016e 0x94223ac29f0ea5 0x87c23544878bf6) (w 0xa9435d81e888d7 0x4ac1f980cb08d6 0x944243805d04c6 0x1c20f4c1170c3e)) (q (w 0x28a415285790af6 0x1ffc41b87b700ce 0x1a6c0f487470fee 0x94408b861f0d06) (w 0x1aec10841e9890e 0xa9430f899b0166 0x1ec44018827022e 0x31220f4c26303d2))))) (q (q (q (q (w 0x137c36888e9003a 0x20641258635042a 0x10fc08b89e70cb2 0x17ec39b87a50f52) (w 0x8562fd87a28423 0x16c0ff42118422 0x87c0ffc4710132 0x11ae0b289d884a3)) (q (w 0xc4c1ee44718f52 0x11ac3a883dd895e 0x29f4327857b040e 0xfcc43488e9109e) (w 0x14d42388487854a 0x7a4108825100ba 0x2cc3a4448b84c6 0x2b7442d448d816e))) (q (q (w 0x5c131821f091a 0x1fec23587fb00ba 0x17ea108c2110916 0x1ec440181e904a2) (w 0x27620f4c21104c6 0x98c10881e916fa 0x10541f6889483d3 0x20644fb82118da2)) (q (w 0x10fc4f382050432 0x94608b861f0596 0xf141db807f0dc9 0x27dc110879d0422) (w 0x279c102829f1032 0x87c128840d087e 0x45c30f81e904c6 0x29c2110c94500ff)))) (q (q (q (w 0xede3ce86d1078a 0x279c102881913ee 0x884165892d087e 0x7a408b861f00fe) (w 0x88605b865680ff 0x45c34d80a5037d 0x1af434985c50c22 0x16b435e8693015a)) (q (w 0x1fe1cd807f00ba 0x17400b8c1f10b5 0xaac09086de814b 0x1b7a056c0cf086a) (w 0x814106824f0716 0xfb434042ab8f86 0x86437384150152 0x98c10f886f040a))) (q (q (w 0x1aec08b861f104e 0x1ec408b861f054a 0x1b9a1f6c07f104e 0xda41c58a770102) (w 0x1743e98205049e 0x21a430f864110de 0x1ec40f485fb022e 0x1fe1f6807f103a)) (q (w 0x10fc10281430391 0x1b420e4c5c50c22 0x10fc0e4821900ee 0x1e8c2d683868393) (w 0x225420a41e98bf6 0x19409680b70da2 0x29a1f6c7a30ef2 0x464053c4cb0166)))))) (q (q (q (q (q (w 0xa944a580dd082a 0x122e0f4840d87da 0x17ec0e4c1c90f59 0x1742d681be892f) (w 0x11c224bc5b3092e 0x125e1cd84970b66 0x98c00f8c0b0261 0xe0c3d041318f46)) (q (w 0x28fc02d43838f46 0xda41bc86d10066 0x125c2d687a3069e 0x7fc0c0449d8bf6) (w 0x127413185c50c22 0xe6c24b8263043e 0x1b4400e81f08303 0xd3c0df8379003e))) (q (q (w 0x79c135434f84c6 0x8dc475847703cf 0xd3e2e28611069e 0xd3c3d18a691235) (w 0x171430882630b5a 0x2d6c1c041818302 0x193c2e286110b5a 0x6060c0805d10d2)) (q (w 0xe6a1a7c61b0f51 0xbbc1d841818302 0xbbe3ce840f06fa 0xe061c0879d0739) (w 0x125c13182ef003e 0x1fc434864f0302 0x79c47542ef8bf6 0xbbe177839a83cf)))) (q (q (q (w 0x60403f8381092d 0x193c2d982ef00ba 0x594135407f90d2 0x1fe03f839a8303) (w 0x81410c82111031 0x8463d6843f13ce 0x12f427f85ad0345 0x9443d2805d0347)) (q (w 0x40a128c5b300fe 0x11e420a8a5b0152 0x2fb434a426b802e 0x1e8c00e86d10176) (w 0x105452642ef8f62 0x211422487a101e6 0xbbc00f8c490ce6 0xbbe13187b10f46))) (q (q (w 0xbbc40c83e10e29 0x17ec3d187b10ae2 0x105403a85a485df 0x1234265803300b6) (w 0x276a1c0c44f03fe 0xe041f0c0e9086a 0xbbe128807f05de 0x7c2b8823f0f41)) (q (w 0xbe410b86f30b5a 0x1ec4177825104c6 0x2cc42d68c20847f 0x2efc3d8823f0e2a) (w 0x10d409086d085df 0x94411f85c90e2a 0x1a9c38e423f85de 0x18a41cf845084a3))))) (q (q (q (q (w 0x8fe2d9823e85df 0x15c415284d711dd 0x1f4c28c851b15fe 0xb5c16980990f3a) (w 0xb2a11fc07f047e 0x8fc4a281170c3e 0x1740d1807e8597 0x68e2d987a50596)) (q (w 0x14d403f84bd0315 0x18440f382c48317 0x8dc08b85c50c3e 0x62e0d1823f0316) (w 0x279c10283b71031 0x8fc0f3c43f125a 0x62e2fd818b0346 0x16cc00b8c4903f5))) (q (q (w 0x3ec38a42c58316 0xbe435586550f42 0xb9408b8869072a 0x1ec402e80170346) (w 0x7942d982c50316 0xe6c03f8263047e 0x61e279818681f7 0x21dc1dd80330719)) (q (w 0x26428c418b937a 0x1e8a0d1c2d705a6 0x139a11fc5fb070e 0x17d433a81ab02ba) (w 0x14941f88393048e 0x22842418ad9065a 0xe0c107844909b6 0x1eb43d187a1079e)))) (q (q (q (w 0x5c02e84ad0b66 0x1a0c3008693047e 0x45c2e286bd0cb2 0x1fc25e84ff0916) (w 0x6ae2d680fb0b1a 0x5544d583d3021d 0xdf4555837303ee 0x8141f482a8821f)) (q (w 0x43c17483470756 0x19fc40c829f09d6 0x145c22e410f8892 0x20640878895060e) (w 0x43e3d184490cfe 0x270421a83e906c1 0x1e8c3d0810f0262 0x3ec0d58aab0b5a))) (q (q (w 0x96458b410f80fe 0x43e5df810e8263 0xd4c265813101d1 0x16c0ab83bb133a) (w 0x144428b89bd0316 0x13ac08780170146 0x43e07d807f0356 0x299c3b9827b06ed)) (q (w 0x1bca098caab04c2 0xc6c27b8a6705b6 0xab4157836907d2 0x112433f86791132) (w 0x1cdc3d287a30f42 0x16b407d807f0bf6 0x1b42087c10f0356 0x1de40968131179e))))))) (q (q (q (q (q (q (w 0x6ac08785b30f46 0x14aa087c0fb00fe 0x1fc07d81e90ad6 0x3645884131821e) (w 0x2a8408a83750756 0x76c1ad84cb01d2 0x14ac45883bb044a 0x6ac55584eb03ba)) (q (w 0x3ec08781530262 0xecc36840d980fe 0x17ec01d8210821f 0x9e425283b0822b) (w 0x454098caab09d6 0x55e07d80d900fe 0x6f41c780870de5 0x1e7414583590776))) (q (q (w 0x2cc1ef8198810f 0x1e745c0827b1502 0x135c0e8418b8da2 0x1254252818b06d2) (w 0x10843b984910242 0x1a0c04385c90e2a 0x55c2d987ad022e 0x4c403f80fb01b2)) (q (w 0xe6c03f80fb01b2 0x205c3b586e080ff 0x8dc0d088ea81b3 0x29e03b80a681f7) (w 0x8140cb82d9038d 0x1714308847711d6 0x622098c1c9046e 0xafc1f484431366)))) (q (q (q (w 0x1ec414881fb11ba 0x4c420681170d56 0x55e3d6807f0f56 0x17942e4810f06bd) (w 0x1eb428e8157010e 0x45c341879d0f56 0x16cc098840d00fe 0x43e09a8132810f)) (q (w 0x4c62fd803b010d 0x83c089c1130f45 0x4ce3d6807f010e 0xa2c2e484210929) (w 0xd1420c41358f3a 0x1ec40abc8dd0416 0x14741b48133026a 0x1eac3d6820f14a2))) (q (q (w 0x45c35586830f4a 0x1714300810f0262 0x274c099c08700fe 0x1764098813302ce) (w 0x21e04385c50c22 0x117a01dc03b0391 0x105403b81318286 0x14742f286d10267)) (q (w 0x1a0c308807f0f56 0x50e3d681170b8a 0x50c107807f0225 0x14141b141138f5a) (w 0x10ac2f2806906f6 0xda409a828682cf 0x50c10781130312 0x1cdc3d587ad0076))))) (q (q (q (q (w 0x113c110403b80fe 0x17ec01d411381ce 0x29c09881188287 0x171430880a780fe) (w 0x209a0c5c1430263 0x6ae01d80ef090e 0x6ac3ff883700b1 0x45c341814300ba)) (q (w 0x62a02cc07f0316 0xf720d5c03b01de 0x29b45da81c9840e 0x6ac4138c4713a6) (w 0x193c0d0805d002e 0x43c2ec869b10d2 0x11408b8059097a 0x1714300803b0286))) (q (q (w 0x1ffa02cc18b00fe 0x62c02c80ef81de 0x8bc43540598076 0x11fc0c4857d0317) (w 0xbb409c851d02b2 0x6ae08b86ab054a 0x32c0d5811310a1 0x7620e8c0450256)) (q (w 0x1fdc3ff867b0316 0x9a20c5c1d10e8e 0x76614681d182c6 0x39c05b8657006e) (w 0x6ac17682070412 0x4ac06582a513a6 0x45c35580450342 0x62c2e285d90c22)))) (q (q (q (w 0x21c01d80590b1a 0x62c077814300fe 0x1fc02c858d0286 0x1f2a02cc03b010e) (w 0x48439340ef928a 0x175436f418b8dc2 0x4842ea87248357 0x6a20d5c05d0356)) (q (w 0x37434c86af006e 0x172c20a85ef0166 0x18ac109864300ae 0x4e4403886f054a) (w 0x45c355869b0c3e 0x171430881328353 0x41c0a2413380fe 0x18ac02b82130432))) (q (q (w 0x41415282ed10de 0x33c355869b0c3e 0x19c22d8070819f 0xbb41df82190d8e) (w 0x564296805714fa 0x6a409980cf1032 0x4e402c847b016e 0x1a6c30f809f0076)) (q (w 0x1fc0a181170d56 0xc34221836e80af 0xbb44a48c1b059a 0x16402b8133054a) (w 0x27c01d8139002e 0x1fc0a181170d56 0x1b8c089842680af 0x15c02cc13313d6)))))) (q (q (q (q (q (w 0x20446840578286 0x1c6321886e80cf 0x21ac28e822f0af9 0x4e430f807110de) (w 0x45c35582a505da 0x15c2c6803b0266 0x50c02c807f010e 0x1c1c08e872880af)) (q (w 0x1c6107886e80b3 0x15c08b861f0076 0xf40e883048103 0x82450585e9093e) (w 0x23ac23588d7040e 0x2f8c15289d314da 0x21c040880b103e 0x43c2ec86110076))) (q (q (w 0x15c03f85c50c02 0x15e4f7834e8077 0x13a2040c1bd0de5 0x81c43240878692) (w 0x63c21f409f8336 0x18440c040cf90a6 0x1a7a083c2370b8a 0x119c624411386d2)) (q (w 0x4ce2fd81fb0f46 0x146c2dd85ab0a9d 0x2bd420e81970bba 0x187c161843f040a) (w 0x1e8c3d481170cb2 0x4cc03f82630f56 0x2bd420e41398076 0x11dc4758205032e)))) (q (q (q (w 0xec1318139046e 0x36a09cc13300fe 0x187c161843f055a 0x27c35e866d022e) (w 0x1eac4f787a902ca 0xec29a87370f4a 0x27e03f85c50c02 0x27c07d8107102d)) (q (w 0x1fc099858d0272 0x17402b83ec813f 0x1fc35e866d013e 0x3ec206809e80af) (w 0x1fc04f804500ae 0x8141e2849080af 0xb0c21f83e91032 0x27e3ce803b03f6))) (q (q (w 0x1e7404f83d103e1 0xec08b861f00ae 0xe54172409f8bf6 0xec3ce81bf073a) (w 0x15c04f805d002e 0x16e442740578b66 0x20641448bed13e2 0x45c30f87b10586)) (q (w 0xdb420e409f8f46 0xc37940db836a 0x81401f82bb1502 0xda41f481b501b6) (w 0x1cac3d080f51382 0x15c13187a3013e 0xda42ea40038076 0x93c3d0801f01f7))))) (q (q (q (q (w 0x2064102872b042e 0x1e7413182c3087e 0xc01d807f0f56 0x1ea408b861f00ae) (w 0xe2fd87a908d6 0x18c4c486530f41 0x1e8c03288a500da 0x1cdc3d283ed0f52)) (q (w 0xc03f804500ba 0x1b6098800280cb 0x49401e80eb04bd 0x17a42ef87fb093e) (w 0x4dc11a8a0b08d6 0x274c4758a6d11ae 0x1b40d082a505da 0x1aac02b804500ca))) (q (q (w 0x1fc2e285d9022e 0x48438a40658006 0x29421a82f90da2 0x194001879d0f52) (w 0x10d40c5406d8076 0x205c17d83af05f2 0x93a052c05d0f8e 0x2c2075c38b0066)) (q (w 0x21ac57683c1045a 0xe1417c83c50922 0x942083c24f02da 0x1cac08381258356) (w 0x29400b824f06d2 0x2e9c07588690c9e 0x1f0a052c1170c3e 0xda4031836505f6)))) (q (q (q (w 0xb7c04c85f9089a 0x1b4052800b05ba 0x21a4320805704c6 0xc032805d00fe) (w 0x3ec3d0406d8076 0x1743d587a9026a 0x2b44e285d4814b 0x9ac128818b0842)) (q (w 0x1fc13183d101d6 0x1b4395800300ba 0x1b601d806500ae 0x1f0c3dc831d0899) (w 0x1b400580990f8e 0x15c03f82630e56 0x11c4001c00300ba 0x11ac15589d280af))) (q (q (w 0xc032803b00ae 0x85c133801e8007 0x27c16188190512 0x187c00182630f3a) (w 0x171430881170d36 0x17ec01d88690c9e 0x82431a824a80af 0x1e943d887a3087e)) (q (w 0x15c08b86590e6e 0x19608b861f13ee 0x19402b81e70075 0x15e08b861f13ee) (w 0x1bcc09082f90e29 0x1e7407581bd0da2 0x62c17c802680cb 0x942013c01704c6))))))))) (q (q (q (q (q (q (q (q (w 0xc02033c38900ce 0x56c0ef830301da 0x2bb41e683c1045a 0x296c248886b04d2) (w 0x9c03382f905ce 0x93c1b4837f02da 0x1764355826301d6 0x5c43486550c82)) (q (w 0x187c437820515a6 0xa94177872b022e 0x15c30880a700ca 0xc03f803b0b8a) (w 0x18c04488d080cf 0x1ee402d899315ae 0x19c00580990f8e 0x21bc17782050e56))) (q (q (w 0x21a432081170c3e 0x18440538065054a 0xec02b807f0b8a 0x49c17c870a80cb) (w 0x1f4c07586e70642 0x171430880a700ca 0x102a032c0570076 0x57413440679386)) (q (w 0x16e4444831500ce 0x171430881c914fa 0x15ec5da88690c9e 0x1e7c08b869b0b2a) (w 0x14d439b87a50f46 0x5c01d8003097a 0x19e02b806500ba 0xf624f803d03b1)))) (q (q (q (w 0xbb409b85d10cd2 0x29b4103820911ae 0x16cc4e982a511d6 0xc25e80670342) (w 0x176430881170d56 0x1fc02280650b8a 0x17a401e406780ae 0x282c103820911ae)) (q (w 0x274c1528a6d0b66 0x1ec4409876117c2 0xc25e804500ce 0x1fc2e285d90c22) (w 0x1b4201ec06500ae 0x29f409082051632 0x99c17c88190e2a 0x45c34d80030f3a))) (q (q (w 0x21a432785c50c22 0xf402b805d0076 0x274035824080cf 0x235c1e586d914da) (w 0x1b241da872b0342 0xda41c5816d004e 0xbb4102820d049e 0x16cc0f282a510de)) (q (w 0x1aac30f826300ce 0x19042e285d9022e 0x19402b805d10d2 0xec03f8003007a) (w 0x93c1c586e6804f 0x1f4c4e98205041a 0x19401e80270f62 0xe8453540278076))))) (q (q (q (q (w 0xc01d807f072e 0x2244211403d804e 0x1b4428d85bd07e2 0x9fc43b856f003e) (w 0xfa410289ab0ad2 0x98c06789e7087e 0x187c01380030076 0x1cdc03f81170d56)) (q (w 0x17ec01e87a30f4a 0x113c0ff848c80af 0x5c11184cb01d2 0xc131803d00ae) (w 0x9fa032c0270076 0x4b417b86d1044e 0xe5c27587a30ef2 0xc01d80650822))) (q (q (w 0x15c03f802704c6 0x146c06b887680cf 0x231c48c806702d2 0x104424c8057008a) (w 0x1fc01d826300ca 0x2a4202bc0270006 0x1fc01e83390ad6 0xec001802709d6)) (q (w 0x1574337403d80ae 0x5c1d8817706b6 0x13ac02b8ad3007a 0x14d403f80270836) (w 0x1c12001c03b0006 0x29aa013c6e1024e 0x1a0201dc1410276 0x2fc1948745169a)))) (q (q (q (w 0x22542e4403d818a 0x1d245ce871e80af 0x4bc39640658996 0x19e05a81110a6e) (w 0x7b2035c76d0385 0x1b65f086e7041a 0xea03fc0b913b5 0xc0eb403b9556)) (q (w 0x2e456f85968113 0x1e8a04fc803106e 0x9d40c640a793ee 0x18cc1f181730246) (w 0x1a6c04f85f6815b 0x27e001878b022e 0x33e00182550f01 0x1ec43d48bdd0da1))) (q (q (w 0xc3c61c895881af 0x282074c33305f6 0xd2a076c0c914de 0x124c05c82e905be) (w 0x118407982cd129e 0x41e537874481f7 0xa12098c0bf089e 0x2fc2278133818a)) (q (w 0x32460f8596826b 0x1ec43d484d90172 0x4e605c8428826f 0x2b1c04980230061) (w 0x105405c80430096 0x1754050402380f2 0x1a6406487450c66 0x113c1458369018a)))))) (q (q (q (q (q (w 0x86c0114031817e 0x2fc60681328047 0xcec26081ee8097 0x1ea43688bb100d2) (w 0x4ee09a81f08127 0x50e36889050f55 0x32410181410051 0x5d406280bf089e)) (q (w 0x2e416487068283 0x1eaa0a2cb9d0e52 0x27a0acc6d102ce 0x45401080c50d6e) (w 0x2e4265409f8006 0x2384171803482cf 0x6ec02184a70a66 0x3140cc83e5009a))) (q (q (w 0x13603b80b9082a 0x4dc0e084c70c59 0x195441d8619116a 0x2e443486bd118e) (w 0x454010804b026a 0x2d0c12141378006 0x2b1c22f815504de 0xa3c11689490046)) (q (w 0x15c30c88190572 0xa140258137118e 0x37402686a9026a 0x105405c8077017e) (w 0x84062809f002e 0x1aea011c003022a 0x250408b861f088a 0x8406280bf050a)))) (q (q (q (w 0x8e0118003022a 0x4d4026c0b908f1 0x454001802100af 0x2e4010409f8046) (w 0x5a60018115026f 0x236c30f886f01ad 0x8c49386bf022e 0x2e741424023813e)) (q (w 0x80422f409f817e 0x10540ba807707ca 0x5b605f828481af 0x35c107881914f9) (w 0x8401180c5013e 0x114a0b9c003022a 0xccc17884d309ae 0x174434864f0b5a))) (q (q (w 0x21bc0ac4177822a 0x18c22a815b02ee 0x11e405f82851612 0x236c44d888b0c3e) (w 0x249c06286bf022e 0xc010802300ae 0x8e0b48173022a 0x8c1cd89d30285)) (q (w 0x840b98057124e 0x512011c003022a 0x1eb4062865714ba 0xc08a802101ce) (w 0x15c05c89ea80af 0x8c00181150042 0x2fc09580648047 0x2e406589db020a))))) (q (q (q (q (w 0xc0108057818a 0xe445648a0480cb 0x250406e862d020b 0xadc02e80bf1392) (w 0x31405c806506b2 0x45400180210046 0x18b453788c88287 0x187c434864f0d76)) (q (w 0xc8a0a2c05d022e 0x2fc08180430436 0x9d40a2841500ee 0xd6415b814304ee) (w 0x8c06280b900ca 0x40e08a80030042 0x65420b827d0129 0xd204ac5a10b46))) (q (q (w 0x2541d3827d158e 0x272403789410086 0x2e41ac82b7017e 0x166c05e4035818a) (w 0x9b40584043874e 0x40c01a8043011a 0x2e402c82b7002e 0x1941ac80030042)) (q (w 0x412021c1150046 0x35a046c94101ba 0x206400180210212 0x164021806506b2) (w 0xc01083590172 0x10e08a802300ca 0x17422781310159 0x1660018021017e)))) (q (q (q (w 0x249c16082a50125 0x222c44d88db0086 0x24e08b861f0d7e 0x3ec04980c500b1) (w 0x19400180210086 0x8c08a88690c9e 0xc61cd803080b3 0x9c152851d0a05)) (q (w 0x249c1458369014a 0x20cc4f580590062 0x84011806501f6 0xe6c0218003022a) (w 0x10c41989eb00b2 0x454010802300ca 0x249c4e940318006 0x10c41980810282))) (q (q (w 0xc010802300ca 0x20cc23c8031022a 0x8401180650086 0x1bda011c003022a) (w 0x2c56b81270172 0x1f1c52484948063 0x216c3dc839b07d2 0x2c20a80f3020e)) (q (w 0x10e17d80150022 0x16607984610881 0x193c30f80710085 0x1afc43481171116) (w 0x1eec018805d0f86 0x135c48140318256 0x10e0d1851b15fe 0xcc443688ad0879))))))) (q (q (q (q (q (q (w 0x226c32a80430f8e 0x45c35f88690d06 0xa9400d4043841e 0x83c021839b0f8e) (w 0x1ee401884bd04ba 0xb4416a82d700b2 0x4ac3dd873b05a6 0x1e743e580b90dee)) (q (w 0x45402e80030042 0x8c05c808f0046 0x6e00181150042 0xa9436582fd1439) (w 0x2cd2011c4771406 0x5d41ae83970492 0x1e02018c40104ae 0xc400d8003005e))) (q (q (w 0x22a017c01b09d6 0x1e2c3cc86f1080e 0x7aa018c01b0006 0x1052021c01b009e) (w 0xcc021404f8b4a 0xc400d805b00ee 0xc600d84350066 0x1b3c1bc88b310a5)) (q (w 0x1d22021c0030f16 0x2e40214071816a 0x19644b480a68117 0x22c2d681170c3e) (w 0x8f4559408b8062 0x2b9c094885306d2 0x10c064801b0172 0xc9c17984c2811f)))) (q (q (q (w 0xbec365819d0686 0x234c3fe82a51406 0x1e8c3a388030ff6 0x10c06480a1011e) (w 0x215408b86ab0c3e 0xc404586bf0cfa 0x1aac23980228063 0x8e08b861f0cb2)) (q (w 0x1ccc3c6878b0f32 0x1ec2045c0030f02 0x31405a408f93ee 0x23e08b861f011e) (w 0xc4450e83b9048d 0x11dc15285c10abe 0x143c19782a70ae2 0x1fec46987fd0342))) (q (q (w 0x1e8c3fb87471006 0x215408b86ab0d36 0x1af434986bf0cfa 0x1b6608806c8127) (w 0x22c2d6808f0125 0x314033408f8062 0x21a432f80c9043a 0xc404782150116)) (q (w 0x1c4c09787808063 0x1d4223804f02ea 0xc02d80770066 0x32421940678036) (w 0x10c2d6808b872e 0x1162021c03100ce 0x101c151844b01ca 0x1e643c486f10e26))))) (q (q (q (q (w 0x111c0ba87810f16 0x10d40198075009e 0x6c001805b00ee 0x112407181cc8067) (w 0x1e241bc8b45054a 0xc3c0878b0d9e 0x314100816c809f 0xcc027808b02ea)) (q (w 0x8c018c0310086 0x1e04399878d0f16 0x7c2011c0030f32 0x8e01180c5013e) (w 0xc3c081850d9d 0x324573810a8067 0x1b9a019c0330172 0x8c01987b1030a))) (q (q (w 0x61436d40338062 0xc401180330f46 0xc6062809e8047 0x20641aa88f90ea5) (w 0x12c01889b908da 0xe2c24a805f14e2 0xce01180030036 0x2354142804904b5)) (q (w 0x262424982290922 0x33a021c0f3017e 0x10a011c0230276 0x1b42021c01b08c2) (w 0xcc024c5fb0506 0x8e01181170c3e 0x1ea43d58069062d 0x176a019c6d10f42)))) (q (q (q (w 0x11bc1ef82f9024e 0x6c05f844f0406 0x12e0018021018a 0x13e02583e10035) (w 0x12c02780eb0099 0xc01180210036 0x3145ce84f08097 0x2fc05c84cb0196)) (q (w 0x13e00180230042 0xccc4ac82fb1871 0x170411d81d480cf 0x15c415289170186) (w 0x180417681d30666 0x1714327869b0d56 0x18c1528869022e 0xa1404080371612))) (q (q (w 0x17400b80c5013e 0x10c00d82f9017e 0xc0118021009e 0x31462840438096) (w 0x10c38581270dce 0x6c05f804f05f2 0x10e00180230042 0x8c001807f0041)) (q (w 0x206447e404b8086 0x8a027ca710886 0x6a03ac003026e 0x8c03a8479009e) (w 0x82027c04b0086 0xf0a03ac003018a 0x19542ec870b072a 0x21a42e2811d0d56)))))) (q (q (q (q (q (w 0x12c027872d022e 0x8e00d80230086 0x23aa021c44f15c1 0xd0c14c81a50476) (w 0x11344fc8793032e 0x1cd44438037043e 0xfac20280a10182 0x239c1de80430de2)) (q (w 0x1b3c1bc88530cf2 0x1e34399895d082a 0x1e0408b86590f22 0x1afc33e888b0006) (w 0x2841fa80fe806f 0x2dc37880c711aa 0xc3c580370006 0x15ac140402f805e))) (q (q (w 0x2fc22781490296 0x19401780c506ba 0xbe011801b07a2 0xde3628b830e05) (w 0x10e37d8a6f0e05 0x1e04025c0650bf5 0xc00d802307a2 0x18cc1fa885a809f)) (q (w 0xcfc3bb408b8bb6 0xde41f58036811f 0x22c5ce808f00d2 0x1afc44581170cb2) (w 0x16b403540378142 0x2e7419f87e700d2 0x1fec3a4885b14de 0x2fc434864f006e)))) (q (q (q (w 0xeaa01bc0c90142 0x26f41dd8aa1084a 0x2e7419a83970a22 0x32401b84eb0076) (w 0x6c1e880650172 0xbc02780bf0046 0x7c4017c04f018a 0x1e040178252806f)) (q (w 0x6b2027c0030042 0x234332406987d2 0x10c23c862d023a 0x2fc03a88690c9e) (w 0x1740328833073a 0x6c011804f006e 0x2b141a6404f805e 0x1941d8839d0326))) (q (q (w 0xbc02784eb006e 0x1cac011c01b0046 0x4d40188048805f 0x7c404481170c3e) (w 0xcc42248468806f 0x1263d087ab0da2 0xc010803102cd 0xdc010807f006e)) (q (w 0x15ec49e404f8006 0x81c10686030d8a 0x235c53e809d0412 0x180403688eb05da) (w 0x45c2e2869b0d56 0x9c0d0800300ba 0x4d40188081054a 0x84027839b05f2))))) (q (q (q (q (w 0x6c0118003006e 0x5c1c581388063 0xc456380030042 0x6c027802f006e) (w 0xdc0108031009a 0x840eb40318006 0xdac5cc40378006 0x10ec20283ff07ea)) (q (w 0x270407a896d0caa 0x21a419886f30892 0x1e8c3d082890f56 0xbc032839b0f4a) (w 0x122025c04b0046 0xbc032839b003a 0x1ce2027c7a30046 0x28401980c5173a))) (q (q (w 0xbc011839b009e 0x1942fd8037017e 0x2e7401d40338096 0xdc018801b018a) (w 0x13c2fd8048809f 0x12c05f8033042a 0x19401180370736 0x1944f3402f805e)) (q (w 0xf8a017c02f1032 0x16743034033817e 0x1341c58035092a 0xdc1cd89e70762) (w 0xbc1e888190046 0x22a011c01b0062 0x5406480a10172 0xc3c2800b0022)))) (q (q (q (w 0xbe01187bb0046 0x1f4c26b83f311d1 0x2840178aab075a 0xb5c00d87bb0192) (w 0x8c001878505ba 0x15444ca8c2e805f 0x1afc3c3888b040a 0xb4c16a80590e32)) (q (w 0xbc00d879d0132 0x1e1406480a10f86 0xca2018c0030046 0x1c6408b861f0592) (w 0x1e7416982d500b2 0xc3c28011005e 0xf41cd40358046 0xc3c280c90142))) (q (q (w 0x4401a88690c9e 0xc451987c6806f 0x28417d85ad0e56 0x215400187850192) (w 0x16c56b87c30d7e 0x8c005801b0132 0x284537839a8063 0x1f0c434864f0192)) (q (w 0xc43dc80030f0a 0x20c23b403d8046 0xcc42ea817d010a 0xc43dc803d0f8e) (w 0x26400d805b15ae 0x1e1406480a10f3a 0x8c3e1800b0006 0x17b40ce815e8063)))))))) (q (q (q (q (q (q (w 0x37c39582330936 0x1c6447188ff01c2 0xb542d680590f8e 0xbec3ce87bf05a6) (w 0xc3c280c90142 0x1afc33e85c50bb2 0xc401187c3005e 0xc0768784807b)) (q (w 0x1ee43e188690c9e 0x5f2024c023007a 0xcc415286af115a 0x1241cd87c70342) (w 0x284018803d0f72 0xc3c287c30192 0xda018c0230f3a 0x8c00d80311556))) (q (q (w 0x1a141028ba4806f 0xcf447d89090a36 0x1ee401b87c70342 0x1afc300867d006a) (w 0x97426a815b0b8a 0x1e143ce802f0062 0x2c1688011002a 0xc00d802305ae)) (q (w 0xa00dc5b10007 0xacc0014023848a 0xc62d78002805f 0xa01ac1010005) (w 0x3c4001403781fa 0x12614d8002807b 0xa025c0f90005 0xa84001404f853a)))) (q (q (q (w 0x196057800280b3 0xa035c1b70005 0xad4001406d8366 0x1fe45c800280eb) (w 0xa040ca410005 0x93400140839572 0x2261fd8002810b 0xa045c4030005)) (q (w 0x19c4001408d97ee 0x24e17a8002811f 0xa04ac2730005 0x4001405180a2) (w 0x26622b80028003 0xa04ec11b0005 0x1ec001409f864a 0xb6016800280f7))) (q (q (w 0xa050cc370005 0x5bc001402b8056 0xe01c8002814b 0xe63ca873f0d9d) (w 0x252053c13f0e51 0x1a02056c27702d6 0x17843f8407180e2 0x2742098a90815f)) (q (w 0x92c38889c28163 0x1fb43f782c30936 0x1e243fa87430fd2 0x45c32c85c50c52) (w 0x26205ac6bf10aa 0x208a015c0650056 0xcc44b640bd839e 0x2d605a8399017a))))) (q (q (q (q (w 0x196400f81e30a6a 0x1af434984ad022e 0x1f9a05ec09f0062 0x2f4067c7fb14de) (w 0x6c00f86bd1156 0x6b400f40bd813e 0x11f404840d7813e 0x11400f80d70b16)) (q (w 0x6c04f8031017a 0x6c35e88ab019e 0x24602c809f003e 0x374046858700fd) (w 0x33e0628110817b 0x1f7c3ea84630e35 0x12c062807081af 0x23c2038c0cf006e))) (q (q (w 0xe6419584c30b1e 0x1afc02c849b10aa 0x1fec17d87e70ffa 0x1c440180310fae) (w 0x1c6048809f0036 0x18ca048c3f50359 0x113403c80cf820e 0x24402180b30132)) (q (w 0x27c434864f003e 0x10a06fc0590036 0x2dc02c80e18122 0x7c43480df0c9e) (w 0x10e206fc01b013e 0xf406e807f16e2 0x382071c04b006e 0x2dc37d40e5816e)))) (q (q (q (w 0x1f9c1cc805281d7 0x37c02c87fb05f6 0x14e04f801f0036 0x13a035c06b1609) (w 0x1ac05080df885e 0x3c623a804e81db 0x2260448051040a 0x1ac04480c501d9)) (q (w 0x2212044c07100a6 0x264c09180ed81c6 0x21a421f8655040a 0x1640258037013e) (w 0x6c044804b0056 0x14c02b807100a6 0x1fb40fc87ee8057 0xda40c840538fe2))) (q (q (w 0x190404f84950232 0x6c038c03110d2 0x18e450240898056 0x7c015808901ba) (w 0xc435f8855015e 0x17a044c09f0036 0x1af404483e901aa 0x17e04f801b003e)) (q (w 0xc4024856b0161 0x12403480708093 0x6c00f802b00be 0x1dac32b4049813e) (w 0x18c09183df0c66 0x126024805880bf 0xf7c31983d50cad 0x2cc05b84090232)))))) (q (q (q (q (q (w 0x268c58385d480d3 0x2dc03f86990c66 0x37404f801f0056 0x1c627d804b006e) (w 0x5240a382f9063d 0x7c059806907ee 0x48c0158415013e 0x162044c4090232)) (q (w 0x193c044801b00ce 0x7c08c800110d2 0x1c2024c049013e 0x162033c0490062) (w 0xd4434864f01d2 0x27c00f80670092 0x19e04f8a5a8093 0x171431482c70405))) (q (q (w 0x19c02f807180ce 0x17e04f801f00d2 0x14c4f38a6f1445 0x193c040844d032e) (w 0x14e04f801f10d2 0x17c40cb80ab01bd 0x14c03180d90a3a 0x105402f800701ce)) (q (w 0x27c00f80310036 0xaf4042405380b2 0x10240a5805f8132 0x19e1e880b3016e) (w 0x124029809d00e2 0xfdc02f40698056 0xac1e880690246 0x17e029809d0092)))) (q (q (q (w 0x5840e5851f112d 0x10fc59485f10462 0x2334511886b04d2 0xf5c1fc83ef13ce) (w 0x11340cb81ad0086 0x1844434864f003e 0x27c35f867d0b8a 0x7d401180f08087)) (q (w 0x6d406d8013040a 0x10c0318113013a 0xf44033805f000e 0x1904029809d00b2) (w 0x27c015801b10d2 0x1fa003c0310092 0x124405b8443140a 0x10f2009c0dd0842))) (q (q (w 0x1c72011ca050b02 0x21a432a802312e6 0x10e00f85c50c52 0x1c01a803d01ba) (w 0x1e02c809f0062 0xfa4029c1130929 0x21a4320801f035a 0x27c08c806300b2)) (q (w 0x17e018801b0056 0x281422184370921 0x27c00f80130c5a 0x17c02c803d01ba) (w 0x21a432780070056 0x8aa003c0490036 0x1a009c09300ea 0x11e44f3404980d6))))) (q (q (w 0x13c14f813500bf 0x12400384150172 0x1e413881fc80cf 0x31402480670142) (w 0x12c0994049800e 0x1260038049006e 0x13c14f801300bd 0x2b403584150172)) (w 0x9c0070092 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136349039394862),(1,815237854552858764),(3,126456857804846),(4,8892371074009248358446),(7,98967590600843),(9,8855473089959454523438),(11,1761313),(12,123707273224246),(13,219),(14,123159732002961),(15,14362787926),(16,12214255649),(17,104580717175516689578254362),(19,1053925885352951841),(20,1040455773099180175),(21,126458871169070),(22,1040449173210423342),(23,12685058205),(24,235),(25,873799495061684270),(26,1794203),(27,1269899),(28,8855256889681630380064),(29,9187564043220945027206),(30,1286299),(31,132503030833198),(33,579421832738753170392305893402),(34,128657893703713),(36,136354878472238),(37,1269907),(38,100615784103969),(39,103366039781530),(40,16711606451),(41,827014676889597183123152093198),(42,85771571142672),(43,15033884705),(44,114),(45,132502560841774),(46,704545),(48,94018043199622),(50,11611234350),(53,106664910217262),(54,11611234443),(58,12684992669),(59,9731956782),(61,9150625492140961980462),(62,648596970684858415),(64,1286286),(65,846776797584769178),(66,6936795525814429106322),(67,2434166482744992814041768730624034),(69,95117487751214),(70,10402971676),(71,136905372786857),(72,8486484121853589381145),(74,136901547188390),(75,1062963870932803631),(79,1761326),(80,873798945037435014),(81,9187564043226314358899),(82,227),(83,131951865233440),(90,337598992569941670252330718297272082948128),(94,10402971755),(97,522480784801194034),(101,123155503128600),(103,846820508149265966766803017815),(104,968354193495605302),(105,1558330689396105290),(106,127248593081348227167084599),(107,856725237389674878262953295898),(111,97867944640544),(112,103371644061192990199914583),(113,104580348519880385402658903),(114,103371644061183644351078487),(115,16107331696),(116,846825948758500391322938925143),(117,119855827861528),(118,7018268385895430890647957315567731),(119,131954481946656),(123,1441283832623259680),(131,846816878715439945267786080343),(135,166042362306595),(139,413),(143,1117012562073550935),(146,69521278110898028798410785),(158,873792345753075846),(159,262173),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(168,1013428126678753425),(170,116561924391106),(171,4237642503471832211468370902673337354524418082),(184,1085494518957400233),(186,127005875298350),(188,819747502366441519),(189,1035920284480225327),(190,56630687907854),(191,8892384585907574980655),(195,1121523315976618153),(196,62129588273200),(197,1053928084376207393),(207,264949393471234821048244518918),(211,911198831170347113478928072752),(214,1035947768780882007),(215,132502762119214),(216,1085462629361762350),(220,517972787597107287),(226,1035951069262037025),(227,96768433111086),(240,1085481872090595501),(242,127006680727599),(249,75264524655623515695046702),(267,1085491219684409501),(302,1040455772025577518),(321,175925014822929),(322,9150458859502760444038),(329,8634085152665811779610),(330,1013416579323601041),(331,856722215074679958388804870170),(359,1080990366620311584),(373,1013428676434567313),(380,1085491218274820249),(388,117661167575174),(389,69521278381153046150840435),(409,103372308143979643743690822),(410,9187564043226314358928),(411,98967590600871),(416,284758551601791844287768707086),(424,8486511197880870289497),(427,9187514500331542864072),(428,1121520015293784209),(435,183623408467982),(443,9187564043223227007144),(446,1121528812796452979),(459,15705333875),(465,282280555386464868729455443995),(466,544998782669348889),(468,8486497689285307326664),(484,9187559539076595622088),(488,1121528813467484317),(492,8523413684433464639535),(493,7158129427602614665262),(499,9187564044321865908271),(510,1040432130646196270),(516,10335903790),(520,75264524655623515695136815),(522,10335952942),(527,100954161428880808236154894),(532,9150598488137800417432),(534,614085967264501865862003212471),(535,1548320),(536,131951059394592),(541,1558296054712582170),(542,12765664862997775466522),(543,393248),(554,11142482000992471924750),(558,127005002620974),(562,819739804778512417),(565,6912663599),(569,1585333595798052896),(572,85772108693537),(578,1585320401323098144),(580,3221487645),(583,104580385368306145383096346),(598,1666451723256750181),(613,123155504037921),(630,62126433886240),(644,1117024656701653080),(650,981863890114289680),(657,1121523862913581171),(738,432),(746,481941791085092944),(755,463901001343385614),(758,517972787932479526),(768,3547439),(776,3547447),(788,3547457),(790,981870490875019297),(793,1035908187906162790),(800,3514703),(804,1035946675981140168),(805,4243233078744013266991),(807,3514711),(810,3514715),(811,1080944184179867760),(815,3514721),(828,53332488618016),(834,5387097863744825712655),(837,1504264404458881038),(839,277330306866150144393750110242),(841,3449203),(844,1053922586415644778),(854,1666395090622799925),(861,175929444237359),(862,420),(863,424),(904,13208413748962376736809),(922,819735405792378934),(930,981864992377716826),(932,1008886590141939808),(937,4026925088),(939,15101198429),(945,58830046847058),(951,106393515591103980252037152),(954,1540294300586934359),(1047,12322934004627232448586),(1059,1163291),(1066,3481959),(1069,6912933975),(1076,428),(1077,450610),(1095,3449143),(1100,53332488683552),(1105,1121528814071259185),(1106,3948067150367910387726),(1111,463901001410535438),(1112,1121528813870096557),(1126,128653330300989),(1127,26391433527310),(1128,1504261105521393678),(1129,8634112177563386011744),(1133,3481969),(1135,123159933321309),(1171,131951059410991),(1173,1657386792460615728),(1174,3154378769),(1184,10335953035),(1186,7583686688),(1187,15101264077),(1188,1117016417008984216),(1202,1504255606821888014),(1204,106394622693016218626695200),(1209,21475098653),(1221,1585329197751697440),(1226,96768431890447),(1228,108203104088588605979025455),(1233,1558304301117038618),(1240,15101296721),(1248,53332421574688),(1261,123155772538913),(1267,491552),(1269,1080947483117223969),(1281,21475270688),(1282,517964540790104090),(1320,1657386792460615727),(1321,12282052694),(1322,1008885487811026976),(1325,117659959230603),(1332,8486511180284925698087),(1336,132506252443793),(1343,123155772080189),(1355,1040455773099180166),(1361,9150593952648576835612),(1365,136905372786883),(1368,119857237205085),(1370,1013429777423040668),(1379,123709689503900),(1385,1085496168560730313),(1387,107212048482320),(1395,1117015867252736089),(1406,702640713217220636),(1425,103371422700298190545748056),(1458,1053941280395296874),(1464,67707889381477186628796509),(1486,10537279627),(1500,1013427026764472460),(1515,1585329197751689248),(1540,8634085150470546735193),(1561,69823804974943134240817286),(1571,9150666047630171045977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x17e0248051000d 0x9d415e80bf0291 0x4c1e8804f0066 0x1c062806b00be) (w 0x4e204802b0092 0xae06280cf14a5 0xdc02588690c9e 0x1c00d80590026)) (q (w 0x1d40178336800f 0xbe01f81e08027 0xfc04180a907b5 0x7cc04783771162) (w 0x1c0188059072e 0x12605984788067 0x1c032845d0291 0x22a02fc04b006e))) (q (q (w 0x9a401c406780ee 0xe5c54b815b053e 0x117401886bd111e 0x27c016806500ce) (w 0x9943674039800e 0x8b4073843f0432 0x223c01c804f010a 0xe5c54b86bd02b6)) (q (w 0x19402f845d0062 0x27c016806702a6 0x1d40244039800e 0xe420480830292) (w 0x19402f845d00ce 0x27c003802d02a6 0x9943c4403980b2 0x10bc027822d0186)))) (q (q (q (w 0x7c2e286110ae2 0x56c0d880010036 0xb4032803f038e 0x1d423c4001813e) (w 0x52400080b30106 0x17c03380330012 0x54c0a68065035e 0xe404f8007005a)) (q (w 0xe5c014400180b2 0xb403283fd0062 0x1c0008175013e 0x66c043400180b2) (w 0x1e45785e70306 0x67a004c4d70a81 0x15c438885610472 0x1a4c35685e7000e))) (q (q (w 0x5942f683130d7a 0x1e35f88551332 0x197c239868f0b25 0x280c08b869b10d2) (w 0xb62b885c50c52 0x148a019c9450001 0x2541f3817b029e 0x294428e81568073)) (q (w 0x1fc43fa87ef041e 0x43c08b86ab0d06 0x1a4c25685c50c02 0x69a01fc0170d7a) (w 0x9403e404994a2 0x18a407b405f8232 0x61c0bc40658b8a 0x2f5c3a44067952e))))) (q (q (q (q (w 0x1ff2034c7450cae 0x2514073406b8c96 0x197c00d894100d2 0x462034c00110d2) (w 0x10c4034807180e6 0x262c53f40698002 0x21a4053865f09da 0x1a401a803d11be)) (q (w 0x12043fd40698002 0x19c0c481ad00e7 0x22bc01880a5008a 0x8402e8017041e) (w 0x1de08c802500c6 0x195c096806f0dc5 0x46401280770ffe 0xc40cf8c0880ef))) (q (q (w 0x4ac1078b23119e 0x21ac0ae81630462 0x39c05980cb04d2 0x1a4c25680770136) (w 0x171435e864f0c22 0x18c010801710d2 0x1a4000801b0232 0x2dc32a80e280ef)) (q (w 0xd401e89db10d2 0x15c03b407980ba 0x10fa034c06900f2 0x25143ff8827005a) (w 0x180408782cf097a 0xb600080690b8a 0x3243f08c470ee9 0xcc3f888690c9e)))) (q (q (q (w 0xb601680690036 0x11401480730311 0x7bc0ad8031014a 0x180406a820f115e) (w 0x400d85c50d7a 0x18c034801700ba 0xb403c80210232 0xa462385088053)) (q (w 0x15c016801700d2 0x11ac3194029805a 0x2016c03b01a2 0x24b428a40338822) (w 0x2bf2034cab1173a 0x1041e3810d12e6 0xea4324830b00de 0x226433c83e90232))) (q (q (w 0x1714314837d00d2 0x1e2c534826880d3 0xcc2e2861100d2 0x40168031072e) (w 0x2d92016c01b0052 0x1cd431980310c96 0xec0a581470292 0x146c04b403b8002)) (q (w 0x2bf415884890b86 0x1aac46f867906d2 0x228c0074069822e 0x21414f80750ea6) (w 0x11c02080690006 0x1a64a080310232 0x1a436283790edd 0x7c434865f0122)))))) (q (q (q (q (q (w 0x25040188397066a 0x234c0dc87fc80d3 0xe5c19a80690fce 0x7c01d80311282) (w 0xa4000801b005a 0x21a432780e0805b 0x1c0c32587048077 0x1ac3fd40698de2)) (q (w 0xe5c019803b0f16 0x30400f801b0062 0xa4000802d0166 0x22644b98aa2805b) (w 0x197c4b4801d11be 0x2ec2e2862910d2 0x29fa01dc02d0036 0xa0c16186db003a))) (q (q (w 0x171431480010076 0x1ae0bf8a968077 0x2d43a4894114a9 0xec00f84ad00d6) (w 0x1af43498031072e 0xa429a80010036 0xe5c035403b805a 0xec01480c10062)) (q (w 0x24403440738002 0x7c03980310036 0x401d80b30182 0x1e2c1d286fc80d3) (w 0x30400f80691006 0xb6016803b0166 0x2dc00f8ae7023d 0x21a432780e48077)))) (q (q (q (w 0x6c1cb80290066 0xb401880c7003e 0xb400d80c70076 0x1fec051803a8067) (w 0x6c063801f0c96 0x1e2c01883970ffa 0xa4000802d0066 0x37a019c0c9005b)) (q (w 0x144015800f00da 0x9dc434864f017e 0x4051803904ea 0xb4018801b072e) (w 0x25a2007c0330052 0x2b9c1428b231282 0x197c32780b9017e 0x6c019800f10d2))) (q (q (w 0x3e01680c5005a 0x10a016c13f0119 0xd401e80dd018e 0x324018800f005a) (w 0x12c01b80ec805b 0xfd40754033806a 0xa4c24280d7140a 0xe6434865f0caa)) (q (w 0x2ac43fe82970fad 0x21a432a80330072 0xf406e8031005a 0x132a007c00f006a) (w 0xa2016c28500de 0xc41cb802500d6 0x400780170232 0x2e4051802c8067))))) (q (q (q (q (w 0x5c0148033017e 0xe5c0078119004a 0x22940e240298062 0x192c1a8402d80ba) (w 0xb44a080cf0166 0x18c02e80170042 0x6b402b8119004a 0x21a4327801b0052)) (q (w 0x1740008031008a 0x3e0078079001e 0x20a014c3e901a9 0x52409e814b057a) (w 0x1544f3402d9282 0xe60008033925a 0x544371403b805a 0xec10b892d128a))) (q (q (w 0xee0668001001e 0x2ad4248838b0791 0x3a40d683e9092a 0x193c563830907b2) (w 0xbaa022c01f10d2 0x11400c83590052 0x7c35e801b072e 0x66000800f0182)) (q (w 0xc401d800d00be 0x4f406f400d8002 0x1b5a00fc00d0142 0xf440194029925a) (w 0xee000800f0862 0x13a022c9410861 0xcc0408013008e 0x5c454b894104e2)))) (q (q (q (w 0x15400d80e880ab 0x21a432780450052 0xe5c00f89410076 0x4018800d0192) (w 0x2006c00d017e 0x34038800500be 0x2dc14a802c800b 0x3600780b90166)) (q (w 0xa7c04280030065 0x1042e286290586 0x2cc05b807d008e 0x3400080b90232) (w 0x642324003800a 0x340018119004a 0x30cc01540058062 0x21a43278005017e))) (q (q (w 0x250401883970036 0xc08c8025002e 0x18a435d89ea800b 0x144027829f0b8a) (w 0x1f4023801714b6 0x4640028001004a 0xf44026400d8006 0x1f452d800f001a)) (q (w 0x1408c8001004a 0x1342006c003002e 0x9c0ad851d0012 0x18c4f5892708aa) (w 0x11e40098bb88013 0x2b4c4a48a9702aa 0xccc178800902e2 0x3c52d800d01d2))))))) (q (q (q (q (q (q (w 0x10400b801b072e 0x464002802500fa 0x171430088690c9e 0xc400081170d06) (w 0x14a004c00300ba 0xe5c031842100ce 0x21a432080170036 0xc400780090172)) (q (w 0x40018119004a 0xc641ec8048801b 0x249c01f838f083e 0x1a0c4348641072e) (w 0x62a009c369022e 0x4c17c806b024a 0xfa424a894706d2 0x2e4010800d01aa))) (q (q (w 0x400d86bd0012 0x18c02e8017001e 0x140018119004a 0x192001c031072e) (w 0x8c3164005807a 0xd5c021400980ba 0x240028a710822 0xe5c06e88690caa)) (q (w 0x3601e8035158e 0x314009c0bd0d31 0xdc0078001001a 0x3601880030096) (w 0xf400684790071 0xdc009400d8006 0x31c05e40138096 0xe2c4668ac70852)))) (q (q (q (w 0x1954004800513ce 0xd401e80dd10d2 0xc4001800f0002 0x11e40194005801a) (w 0xc0008005007a 0xc05b80128003 0x602c80310002 0xb7400040038016)) (q (w 0x2616a8000800b 0x2005c2d10001 0x44000400d85c2 0x4600a8000801f) (w 0x200ac73b0001 0x4403040178f7e 0xf6200cc00f0006 0x294005800304c6))) (q (q (w 0x23444d887ba803f 0x1d8c32084430d16 0x1ed402c839910d2 0xcc432b801f01a2) (w 0x6c3dc80310f8e 0x3c00880030002 0x1954423843c8043 0x3443da805910d2)) (q (w 0xcc40108063003e 0x6c3dc80310f8e 0x3c00880030002 0xc40098414803f) (w 0x81449540138006 0x2b5c1bd88d1132a 0x1afc32088db0026 0xc43e3801f10d2))))) (q (q (q (q (w 0x432b801b0f72 0x4400780030032 0x402e80ee8027 0x7c0838058803f) (w 0x1f0c434864f0036 0xc00780110026 0x123c42d401f8002 0x1eec56b841501ba)) (q (w 0x1954417836906f6 0x21a419885d50c82 0xc404f87c70f6a 0x1f0c00d87b9003e) (w 0x400186570026 0x792009c00f0022 0x2c0008aab085a 0x16004800d000a))) (q (q (w 0x1d8c21d83a31131 0x743e18b710682 0x195402e87b5000a 0x2b5c468836b06e2) (w 0xcc4434864112ca 0xc43e3801b0f72 0x5400b87bb0026 0x40088003001e)) (q (w 0x6c4e087b8800b 0x2600087bb07e6 0x11fc3b1839900b1 0x1f0c55587d30012) (w 0x1904468800502fa 0x6c3dc833110d2 0x1eec00980310f8e 0x2dc44d140058002)))) (q (q (q (w 0x18c08c80dd007a 0x195400d87b9000a 0x3c01887c710d2 0x1600080110006) (w 0x2c052800307b1 0x14d424d80068013 0x1ee4198836705fe 0x1f0c43486410036)) (q (w 0x1f1c06880c90012 0x5c00a80130062 0xc008800f0002 0x1d5c3b1400780b2) (w 0x1c3da80590732 0x6c3dc88d106d2 0xc43e388690c82 0x34a003c001000a))) (q (q (w 0x1a1453881190886 0x1954002800700c6 0x6c3dc833110d2 0x3c00980310f8e) (w 0x1600080110006 0x54c01780dd0109 0x97402c807b087a 0x5f41b487c31556)) (q (w 0x6c3dc833111a2 0x1ed443486550c82 0xc43e38005013e 0x2c00880190026) (w 0x1222003c001014a 0x20410287190242 0x2b5c0038063132a 0x64009800500b6)))))) (w 0x30002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h28 h31 h32 h39 h55 h59 h61 h62 h75 h79 h80 h95 h96 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577050 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4138,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1180 u95 95) u119 119),Z2239,Z3543⟩,⟨Z361,(R Z1443 u96 96),Z2453,Z3823⟩,⟨(R u79 Z660 79),Z1766,Z2706,Z3933⟩,⟨(R u18 Z974 18),Z2052,Z2995,Z4034⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,Z2268,Z3615⟩,⟨(R u1 Z426 1),(R u32 Z1501 32),Z2513,Z3861⟩,⟨(R u32 Z791 32),(R u98 Z1837 98),(R u62 Z2762 62),Z3953⟩,⟨Z1038,Z2086,(R (R Z3119 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z221 65),Z1262,(R Z2324 u111 111),Z3686⟩,⟨(R u79 (R u75 Z551 75) 79),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2604,Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64),Z3996⟩,⟨Z1072,(R u98 Z2145 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4090⟩⟩,⟨⟨(R Z296 u66 66),Z1337,Z2359,Z3763⟩,⟨Z626,(R u98 Z1732 98),Z2664,Z3913⟩,⟨Z926,(R (R u39 Z1979 39) u55 55),(R (R Z2934 u59 59) u61 61),Z4013⟩,⟨(R u82 Z1120 82),Z2198,Z3445,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),Z2250,Z3572⟩,⟨Z373,Z1453,(R Z2460 u64 64),Z3830⟩,⟨Z675,(R Z1794 u103 103),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R u82 Z999 82),Z2056,(R Z3016 u126 126),Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1229 u96 96),Z2273,Z3619⟩,⟨(R u75 (R u65 Z443 65) 75),(R u62 Z1509 62),Z2539,Z3868⟩,⟨Z795,(R u98 Z1841 98),Z2782,Z3957⟩,⟨Z1046,Z2097,(R u127 (R u125 Z3162 125) 127),Z4059⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R u62 Z2332 62),Z3716⟩,⟨(R u79 (R u75 Z557 75) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2904,Z4000⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3318,Z4095⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R (R Z1366 u11 11) u28 28) u31 31) u59 59),(R Z2378 u126 126),Z3774⟩,⟨(R Z639 u15 15),(R u98 Z1739 98),Z2673,Z3918⟩,⟨Z941,Z2011,Z2946,Z4020⟩,⟨Z1141,Z2223,Z3495,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4148,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1192,Z2256,Z3579⟩,⟨Z395,(R (R Z1471 u31 31) u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3835⟩,⟨(R Z721 u80 80),(R u34 Z1801 34),(R u125 Z2731 125),Z3943⟩,⟨(R u82 Z1009 82),Z2064,(R (R Z3092 u59 59) u64 64),Z4044⟩⟩,⟨⟨Z184,Z1239,Z2277,Z3635⟩,⟨(R Z509 u66 66),(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨Z830,(R u39 Z1866 39),(R Z2804 u126 126),Z3982⟩,⟨Z1053,Z2114,(R u127 (R u125 Z3166 125) 127),Z4063⟩⟩,⟨⟨Z244,Z1288,(R u62 Z2339 62),Z3733⟩,⟨(R (R Z590 u11 11) u28 28),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3902⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z4005⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3328,Z4099⟩⟩,⟨⟨Z329,(R u75 Z1381 75),(R u63 Z2388 63),Z3791⟩,⟨(R u79 Z647 79),Z1746,Z2681,Z3923⟩,⟨Z952,(R u39 Z2016 39),(R u62 Z2966 62),Z4025⟩,⟨(R (R Z1155 u31 31) u55 55),Z2228,Z3521,Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4154,Z88,Z88⟩,(R u32 Z1202 32),Z2262,Z3595⟩,⟨(R Z405 u80 80),(R u125 Z1491 125),Z2488,Z3854⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1826 98),(R Z2749 u119 119),Z3948⟩,⟨Z1025,Z2076,Z3111,Z4048⟩⟩,⟨⟨(R u1 Z205 1),Z1251,(R Z2299 u61 61),Z3644⟩,⟨(R u79 (R u75 Z544 75) 79),(R (R Z1549 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,Z2872,Z3986⟩,⟨Z1064,(R u34 Z2122 34),(R u62 Z3196 62),Z4084⟩⟩,⟨⟨Z281,(R u82 Z1325 82),(R u62 Z2348 62),Z3758⟩,⟨Z607,(R u34 Z1719 34),Z2652,Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z2921,Z4009⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3339,Z4116⟩⟩,⟨⟨(R u79 Z340 79),Z1430,(R u63 (R u39 Z2399 39) 63),Z3801⟩,⟨(R u79 Z656 79),Z1754,Z2696,Z3929⟩,⟨Z964,(R u39 Z2020 39),(R u62 Z2977 62),Z4029⟩,⟨Z1167,Z2232,Z3538,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4139,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2240,Z3553⟩,⟨Z362,(R Z1445 u96 96),(R Z2456 u64 64),Z3826⟩,⟨Z669,Z1770,Z2707,Z3934⟩,⟨(R u18 Z983 18),Z2053,Z3001,Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,Z2269,Z3616⟩,⟨(R u75 (R u65 Z434 65) 75),(R u32 Z1503 32),Z2525,Z3862⟩,⟨Z792,(R u98 Z1838 98),(R u62 Z2767 62),Z3954⟩,⟨Z1039,Z2088,(R (R Z3120 u123 123) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z225 65),Z1265,Z2329,Z3697⟩,⟨(R u75 Z554 75),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64),Z3997⟩,⟨Z1074,(R u98 Z2148 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4092⟩⟩,⟨⟨Z300,Z1341,Z2368,Z3764⟩,⟨Z627,(R u98 Z1735 98),Z2665,Z3914⟩,⟨Z934,(R (R u39 Z1982 39) u55 55),(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u82 Z1121 82),(R u75 Z2200 75),Z3473,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1189,Z2252,Z3574⟩,⟨Z383,Z1455,Z2472,Z3831⟩,⟨(R Z718 u80 80),(R Z1795 u103 103),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R u82 Z1000 82),Z2057,(R Z3017 u126 126),Z4041⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1234 u96 96),Z2274,Z3620⟩,⟨(R u75 (R u65 Z446 65) 75),(R u62 Z1510 62),Z2541,Z3873⟩,⟨(R u32 Z796 32),Z1852,Z2783,Z3958⟩,⟨Z1048,Z2102,(R u127 (R u125 Z3163 125) 127),Z4060⟩⟩,⟨⟨(R u65 Z237 65),Z1282,Z2333,Z3719⟩,⟨(R u75 Z558 75),(R u34 (R u1 Z1666 1) 34),Z2636,Z3899⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z4002⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3321,Z4096⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z1367 u11 11) u31 31) u59 59),(R Z2379 u126 126),Z3784⟩,⟨(R Z640 u15 15),(R u98 Z1740 98),Z2678,Z3920⟩,⟨Z948,(R u39 Z2013 39),(R u125 Z2955 125),Z4021⟩,⟨(R (R Z1151 u31 31) u55 55),Z2224,Z3496,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1197 32),Z2257,Z3589⟩,⟨(R Z400 u80 80),(R (R Z1473 u31 31) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3837⟩,⟨Z722,(R u34 Z1802 34),(R u125 Z2735 125),Z3944⟩,⟨(R u82 Z1011 82),Z2065,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4045⟩⟩,⟨⟨(R Z190 u66 66),Z1242,Z2281,Z3637⟩,⟨(R u79 (R u75 Z539 75) 79),Z1532,(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1867 39),(R Z2805 u126 126),Z3983⟩,⟨Z1057,Z2115,(R (R u125 Z3175 125) u126 126),Z4081⟩⟩,⟨⟨Z275,(R u18 Z1293 18),(R u62 Z2341 62),Z3735⟩,⟨(R u75 Z595 75),(R u98 (R u65 Z1692 65) 98),(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R Z2911 u128 128),Z4006⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3333,Z4100⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1389 u95 95) u123 123),(R u63 (R u39 Z2390 39) 63),Z3794⟩,⟨(R u79 Z648 79),(R u39 Z1751 39),Z2682,Z3924⟩,⟨Z960,(R u39 Z2017 39),Z2969,Z4026⟩,⟨Z1156,Z2229,Z3524,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1211,Z2265,Z3596⟩,⟨Z406,(R u125 Z1493 125),Z2499,Z3858⟩,⟨Z788,(R u98 Z1827 98),Z2753,Z3950⟩,⟨Z1027,Z2077,Z3113,Z4051⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R Z2300 u61 61),Z3680⟩,⟨(R u79 (R u75 Z545 75) 79),(R (R Z1550 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1899 u103 103),Z2875,Z3990⟩,⟨Z1065,(R u34 Z2125 34),(R u62 Z3197 62),Z4086⟩⟩,⟨⟨Z282,(R u82 Z1329 82),(R u62 Z2349 62),Z3759⟩,⟨(R Z617 u80 80),(R u34 (R Z1729 u2 2) 34),Z2653,Z3909⟩,⟨Z917,(R u39 Z1959 39),Z2922,Z4010⟩,⟨(R u82 Z1114 82),(R (R Z2193 u11 11) u59 59),Z3341,Z4117⟩⟩,⟨⟨(R u79 Z343 79),Z1436,Z2435,Z3803⟩,⟨(R u79 Z657 79),(R u39 Z1763 39),Z2697,Z3930⟩,⟨Z966,(R u39 Z2021 39),(R u62 Z2978 62),Z4030⟩,⟨(R Z1176 u95 95),Z2233,Z3539,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2241,Z3560⟩,⟨Z363,(R Z1446 u96 96),(R Z2458 u64 64),Z3827⟩,⟨Z671,Z1780,Z2710,Z3935⟩,⟨(R u82 Z997 82),Z2054,Z3007,Z4037⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4162,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1224,Z2271,Z3617⟩,⟨(R u65 Z437 65),(R u62 (R u32 Z1504 32) 62),Z2537,Z3864⟩,⟨(R u32 Z793 32),(R u98 Z1839 98),(R u62 Z2768 62),Z3955⟩,⟨Z1043,Z2091,(R (R Z3122 u123 123) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z231 65),Z1267,Z2330,Z3703⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z3998⟩,⟨Z1075,(R u98 Z2151 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4093⟩⟩,⟨⟨(R u39 Z304 39),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2370,Z3765⟩,⟨Z628,(R u98 Z1736 98),Z2670,Z3915⟩,⟨Z935,(R (R u39 Z1983 39) u55 55),(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨Z1129,(R u75 Z2205 75),Z3488,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1190 32),Z2254,Z3575⟩,⟨Z386,(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3832⟩,⟨(R Z719 u80 80),Z1799,(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨(R u82 Z1007 82),(R Z2059 u103 103),Z3071,Z4042⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1235,Z2275,Z3632⟩,⟨(R u75 (R u65 Z447 65) 75),(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨(R u32 Z797 32),(R u39 Z1854 39),Z2795,Z3959⟩,⟨Z1051,Z2111,(R u127 (R u125 Z3164 125) 127),Z4061⟩⟩,⟨⟨(R u65 Z238 65),Z1285,(R u62 Z2335 62),Z3721⟩,⟨(R u75 Z562 75),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z4003⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3325,Z4097⟩⟩,⟨⟨(R u39 Z319 39),(R u75 Z1370 75),(R Z2380 u126 126),Z3787⟩,⟨(R u79 Z645 79),(R u98 Z1742 98),Z2679,Z3921⟩,⟨Z950,(R u39 Z2014 39),(R Z2962 u123 123),Z4023⟩,⟨(R (R Z1153 u31 31) u55 55),Z2226,Z3505,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1199 32),Z2259,Z3591⟩,⟨(R Z401 u80 80),Z1481,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3840⟩,⟨(R Z723 u80 80),(R u34 Z1811 34),Z2736,Z3945⟩,⟨(R u82 Z1012 82),Z2067,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4046⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2294,Z3639⟩,⟨(R u75 Z541 75),Z1534,(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1868 39),Z2859,Z3984⟩,⟨Z1058,Z2117,(R u62 Z3194 62),Z4082⟩⟩,⟨⟨Z276,(R u82 Z1322 82),(R u62 Z2343 62),Z3739⟩,⟨(R u75 Z599 75),(R u98 (R u65 Z1694 65) 98),(R (R Z2646 u119 119) u123 123),Z3905⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z2912,Z4007⟩,⟨(R u82 Z1108 82),Z2170,Z3335,Z4114⟩⟩,⟨⟨Z332,Z1424,(R u63 Z2394 63),Z3799⟩,⟨Z650,(R u39 Z1752 39),Z2690,Z3926⟩,⟨Z961,(R u39 Z2018 39),(R u62 Z2971 62),Z4027⟩,⟨Z1158,Z2230,Z3525,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1212,Z2266,Z3613⟩,⟨(R u1 Z423 1),(R Z1494 u95 95),Z2511,Z3859⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R u62 Z2755 62),Z3951⟩,⟨Z1032,Z2080,Z3117,Z4052⟩⟩,⟨⟨(R u1 Z211 1),Z1256,(R Z2302 u61 61),Z3682⟩,⟨(R u75 Z548 75),(R (R Z1552 u96 96) u126 126),Z2594,Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u103 103),Z2878,Z3992⟩,⟨Z1070,(R u34 Z2128 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4088⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2356,Z3760⟩,⟨Z618,(R u98 Z1730 98),Z2655,Z3911⟩,⟨Z922,(R u39 Z1960 39),Z2932,Z4011⟩,⟨(R u82 Z1115 82),(R (R Z2195 u11 11) u59 59),Z3432,Z4118⟩⟩,⟨⟨(R Z349 u103 103),Z1440,Z2448,Z3806⟩,⟨(R u79 Z658 79),(R u39 Z1764 39),Z2699,Z3931⟩,⟨Z967,Z2028,Z2989,Z4031⟩,⟨(R (R Z1177 u95 95) u119 119),Z2235,Z3540,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1184 32),Z2242,Z3561⟩,⟨Z372,Z1447,(R Z2459 u64 64),Z3829⟩,⟨Z674,Z1792,Z2719,Z3936⟩,⟨(R u82 Z998 82),Z2055,(R Z3012 u126 126),Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2272,Z3618⟩,⟨(R u65 Z441 65),(R u62 Z1507 62),Z2538,Z3866⟩,⟨(R u32 Z794 32),(R u98 Z1840 98),Z2776,Z3956⟩,⟨Z1044,Z2093,(R u127 (R u125 Z3161 125) 127),Z4058⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2331,Z3706⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z2898,Z3999⟩,⟨Z1076,(R u98 Z2152 98),Z3317,Z4094⟩⟩,⟨⟨(R u39 Z307 39),(R (R (R (R Z1364 u11 11) u28 28) u31 31) u59 59),(R Z2376 u126 126),Z3773⟩,⟨Z638,(R u98 Z1737 98),Z2671,Z3916⟩,⟨Z936,(R (R u39 Z1984 39) u55 55),(R u125 Z2944 125),Z4018⟩,⟨Z1130,(R (R Z2217 u111 111) u123 123),Z3489,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1191 32),Z2255,Z3577⟩,⟨Z389,(R (R Z1470 u31 31) u61 61),(R (R Z2483 u80 80) u111 111),Z3833⟩,⟨(R Z720 u80 80),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u82 Z1008 82),(R Z2060 u103 103),Z3085,Z4043⟩⟩,⟨⟨(R u65 Z130 65),Z1236,Z2276,Z3633⟩,⟨Z497,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R Z799 u15 15),(R u39 Z1855 39),(R Z2801 u126 126),Z3981⟩,⟨Z1052,Z2112,(R u127 (R u125 Z3165 125) 127),Z4062⟩⟩,⟨⟨(R u65 Z239 65),Z1286,(R u62 Z2337 62),Z3722⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4004⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3327,Z4098⟩⟩,⟨⟨(R u79 Z328 79),(R u75 Z1375 75),(R u63 Z2385 63),Z3789⟩,⟨(R u79 Z646 79),(R u98 (R Z1745 u66 66) 98),Z2680,Z3922⟩,⟨Z951,(R u39 Z2015 39),Z2965,Z4024⟩,⟨(R (R Z1154 u31 31) u55 55),Z2227,Z3517,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4153,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u32 Z1200 32),Z2261,Z3593⟩,⟨(R Z403 u80 80),(R u125 Z1482 125),(R (R Z2487 u80 80) u128 128),Z3849⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 Z1813 34),(R u125 Z2744 125),Z3947⟩,⟨Z1023,Z2070,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4047⟩⟩,⟨⟨Z194,Z1248,(R Z2297 u61 61),Z3641⟩,⟨(R u79 (R u75 Z543 75) 79),(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z2871,Z3985⟩,⟨Z1063,(R u34 Z2119 34),(R u62 Z3195 62),Z4083⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R u62 Z2345 62),Z3756⟩,⟨(R u75 Z600 75),(R u98 (R u65 Z1695 65) 98),Z2647,Z3907⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z2920,Z4008⟩,⟨(R u82 Z1109 82),Z2172,Z3337,Z4115⟩⟩,⟨⟨(R u79 Z334 79),Z1429,(R u63 (R u39 Z2396 39) 63),Z3800⟩,⟨Z652,(R u39 Z1753 39),Z2691,Z3927⟩,⟨Z962,(R u39 Z2019 39),(R u62 Z2972 62),Z4028⟩,⟨Z1161,Z2231,Z3536,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2267,Z3614⟩,⟨(R u1 Z424 1),Z1500,Z2512,Z3860⟩,⟨Z790,(R u98 Z1836 98),(R u62 Z2761 62),Z3952⟩,⟨Z1037,Z2083,(R (R Z3118 u123 123) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1259,(R u125 Z2308 125),Z3684⟩,⟨(R u79 (R u75 Z550 75) 79),(R u32 Z1620 32),Z2598,Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R (R Z2880 u55 55) u64 64),Z3995⟩,⟨Z1071,(R u34 Z2134 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4089⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2357,Z3762⟩,⟨Z624,(R u98 Z1731 98),Z2656,Z3912⟩,⟨Z924,(R u39 Z1962 39),(R (R Z2933 u59 59) u61 61),Z4012⟩,⟨(R u82 Z1119 82),(R (R Z2196 u11 11) u59 59),Z3441,Z4119⟩⟩,⟨⟨Z353,(R Z1441 u96 96),Z2450,Z3816⟩,⟨(R u79 Z659 79),(R u39 Z1765 39),Z2700,Z3932⟩,⟨Z969,Z2051,Z2994,Z4032⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3542,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
