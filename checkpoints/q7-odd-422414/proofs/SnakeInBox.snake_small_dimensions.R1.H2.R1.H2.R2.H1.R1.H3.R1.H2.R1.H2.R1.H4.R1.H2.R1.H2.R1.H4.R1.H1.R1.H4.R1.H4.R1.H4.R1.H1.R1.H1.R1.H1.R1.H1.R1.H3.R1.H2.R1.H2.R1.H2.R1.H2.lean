import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876035) (lf 90119) (lf 90119)) (lf 56628540153895) (lf 7181393995) (lf 9298240007367613317292)) (node (lf 17043571204103) (lf 15906218155) (lf 133605361361107) (lf 68727262249020)) (node (lf 17044108140551) (lf 102816619585683) (lf 990912328639266970) (lf 3228003)) (node (lf 10403094669) (lf 8389107765) (lf 2007269) (lf 133051511095326))) (node (node (node (lf 2617368583) (lf 131956025983066) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 7315628109) (lf 132506990543024)) (node (lf 96217938911371) (lf 97318524510375) (lf 16443416787) (lf 3260675)) (node (lf 100615985504407) (lf 16443154611) (lf 123709890978005) (lf 86871082516496)) (node (lf 18144022454295) (lf 581699) (lf 7047274537) (lf 1876131))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 5369315342) (lf 16309182643)) (node (lf 792713258540826760) (lf 62125695688721) (lf 6510288981) (lf 3326245)) (node (lf 972861642219094152) (lf 12282388647) (lf 9298167940976811344076) (lf 138548129792016)) (node (lf 53328528793625) (lf 1745101) (lf 58830449360938) (lf 123156980039726))) (node (node (lf 13624254603) (lf 129204361715851) (lf 132505178579089) (lf 1103514964915290292)) (node (lf 14161191059) (lf 1466419) (lf 123709622493337) (lf 3260741)) (node (lf 10671579275) (lf 32438948806682) (lf 1859683) (lf 133051108442136)) (node (lf 1466531) (lf 5973286983) (lf 68727060930605) (lf 128655075131446)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 99740291233316286277107722) (lf 62129454063665)) (node (lf 25840603750411) (lf 15906349229) (lf 1089990970819895490) (lf 139104664395965)) (node (lf 3691192343) (lf 6863008549520194945170) (lf 120410617757850) (lf 3342697)) (node (lf 14832328845) (lf 139100906021045) (lf 56631493189671) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 15369764960) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 13758980237) (lf 64329148555347)) (node (lf 783713206178758790) (lf 792729753094504590) (lf 14564368533) (lf 3350935)) (node (lf 819738705199775878) (lf 12685058197) (lf 139103053766869) (lf 100065222246416)) (node (lf 17594266632214) (lf 1630403) (lf 132506789404873) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 128658296356966) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 6510223437) (lf 8389566579)) (node (lf 936845489248239752) (lf 7583703057) (lf 794713) (lf 3309867)) (node (lf 972878684850651272) (lf 101717107974297) (lf 53332287299617) (lf 95667712540696)) (node (lf 2214797329) (lf 1630279) (lf 129758144512202) (lf 128654538260526))) (node (node (lf 11476885643) (lf 8633913990596238000266) (lf 132506252353681) (lf 1892535)) (node (lf 12013756563) (lf 63225475784723) (lf 1008925627771322520) (lf 3293515)) (node (lf 14698111123) (lf 102816351084699) (lf 106994141370980030466244642) (lf 95668115193886)) (node (lf 1417379) (lf 7047159881) (lf 139104396091627) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 1053954476615417994) (lf 62129386946608)) (node (lf 2080497671) (lf 26941189349415) (lf 5973385299) (lf 139104597278908)) (node (lf 30238650327047) (lf 1482805) (lf 68725987057755) (lf 3342701)) (node (lf 14832607373) (lf 16980091061) (lf 56631426072614) (lf 1597475))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 15906611405) (lf 63779392602162)) (node (lf 44533509398543) (lf 96768768655502) (lf 5973368903) (lf 3244321)) (node (lf 396334361072549908) (lf 30239992635415) (lf 16980353243) (lf 119856431841296)) (node (lf 87421510402190) (lf 696393) (lf 1080992018976014504) (lf 16241680498))) (node (node (node (lf 2885804043) (lf 131957099724906) (lf 2885804043) (lf 2885804043)) (lf 90067113590792198824411146) (lf 7584096337) (lf 8389566549)) (node (lf 3422740499) (lf 97318524493969) (lf 729113) (lf 3277107)) (node (lf 32437673615371) (lf 1531963) (lf 53332220182560) (lf 13087473688)) (node (lf 10625756950164884619280) (lf 843847) (lf 129207784521898) (lf 102266795671606))) (node (node (lf 112711552835723) (lf 4094009387) (lf 6107603027) (lf 950376)) (node (lf 10268876947) (lf 63225878437907) (lf 50033349713947) (lf 3162451)) (node (lf 102815008776339) (lf 103366643761306) (lf 8929278099347788546210) (lf 13087522846)) (node (lf 1876137) (lf 15638077641) (lf 139104127639725) (lf 15369453626)))) (node (node (node (node (lf 873787397950750854) (lf 14630559834) (lf 873787397950750854) (lf 873787397950750854)) (lf 100617059360903) (lf 6241755211) (lf 132506789224625)) (node (lf 96216999387275) (lf 26391433527334) (lf 7852466261) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 7852236853) (lf 68725987057741) (lf 3252619)) (node (lf 120958896783500) (lf 491568) (lf 1044962122311188646) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 5436432399) (lf 16443662515)) (node (lf 114910844559503) (lf 3288719401) (lf 5906251798) (lf 3195173)) (node (lf 119309428007063) (lf 30239925518358) (lf 15101305037) (lf 126453501706256)) (node (lf 10671538318) (lf 1745091) (lf 58830516477995) (lf 102266258800686))) (node (node (node (lf 5033517067) (lf 138554572243056) (lf 5033517067) (lf 5033517067)) (lf 102815948431499) (lf 62128917192777) (lf 139104664576181)) (node (lf 5570453523) (lf 132503030800529) (lf 6510288969) (lf 3350935)) (node (lf 50031738707979) (lf 32439015923739) (lf 15101296856) (lf 15369175064)) (node (lf 417827) (lf 126457260597442) (lf 62129722712109) (lf 123157516910646))) (node (node (lf 918828891648401546) (lf 7315365933) (lf 7718264915) (lf 68727329366109)) (node (lf 954862087250813074) (lf 100617462112403) (lf 50033282596890) (lf 3244381)) (node (lf 120409073901723) (lf 4094124085) (lf 958565) (lf 15369224222)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 9298240007368016167116) (lf 133053390143546))))) (node (node (node (node (node (lf 155655) (lf 1597541) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 6107521035) (lf 1974385)) (node (lf 1140973575) (lf 12685025453) (lf 120410819158163) (lf 68727262117948)) (node (lf 30238650343447) (lf 133603213631667) (lf 120960977617050) (lf 3309923)) (node (lf 12684845205) (lf 8389107757) (lf 1892455) (lf 138549069316126))) (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 14027432139) (lf 132506722107568)) (node (lf 96217938911367) (lf 97318524510351) (lf 14295916693) (lf 3285391)) (node (lf 100615582834823) (lf 12685090997) (lf 123709890977997) (lf 9663963152)) (node (lf 18144022454287) (lf 614467) (lf 7584161865) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 5369282574) (lf 133605898215603)) (node (lf 936828446616682632) (lf 7583703085) (lf 729173) (lf 3162407)) (node (lf 972878684850667668) (lf 12282388631) (lf 1843297) (lf 86871619387416)) (node (lf 2214846481) (lf 1876173) (lf 130307900334283) (lf 11677769774))) (node (node (lf 10403045515) (lf 129205167022219) (lf 132506252353737) (lf 1135041811574325428)) (node (lf 10403111059) (lf 32439284441139) (lf 123709622395033) (lf 3293509)) (node (lf 12550660251) (lf 103916399648939) (lf 63229100089443) (lf 138548666662936)) (node (lf 1859747) (lf 7047028807) (lf 110016382146554406048989228) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 129207314784459) (lf 62129655578704)) (node (lf 2080497675) (lf 15906218125) (lf 981901281160872082) (lf 139104127525053)) (node (lf 30238650327059) (lf 8929061901273753084066) (lf 1810525) (lf 3178861)) (node (lf 14832607387) (lf 12685107373) (lf 57181517660230) (lf 12215148598))) (node (node (node (lf 2582715319200744800263) (lf 126458870415456) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11879653543) (lf 14832771277) (lf 64329148424243)) (node (lf 1187857) (lf 96768768688294) (lf 16443482325) (lf 3211543)) (node (lf 819742003734659206) (lf 16443220149) (lf 14832853205) (lf 102264245534736)) (node (lf 17594266632206) (lf 1663171) (lf 132506789404841) (lf 16107044899))) (node (node (node (lf 900812294652559497) (lf 131956831289446) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831894059) (lf 7583965261) (lf 7852679253)) (node (lf 1204243) (lf 91882494582086001678942224) (lf 6510288921) (lf 3211569)) (node (lf 1269787) (lf 101717107875993) (lf 53332488683600) (lf 100065759117336)) (node (lf 53328528744465) (lf 598087) (lf 129758144512170) (lf 131953073193006))) (node (node (lf 13624369291) (lf 8633913991695749628042) (lf 1008921229187940496) (lf 16242229430)) (node (lf 14161240211) (lf 32439284424723) (lf 1794139) (lf 3342667)) (node (lf 12550627467) (lf 846779546229620890) (lf 133606435250403) (lf 100066161770526)) (node (lf 1482915) (lf 14027399367) (lf 132507057873101) (lf 119859250413626)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 127005338443943) (lf 1053962173196812426) (lf 132507057856721)) (node (lf 3154239495) (lf 26941189349391) (lf 6241820755) (lf 139104060407996)) (node (lf 2080563207) (lf 4094074931) (lf 68725718605909) (lf 3285391)) (node (lf 103364428988556) (lf 16980091053) (lf 15638257891) (lf 1597603))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 15906480269) (lf 63228495937586)) (node (lf 44533509398537) (lf 96218677297294) (lf 5973368855) (lf 3293473)) (node (lf 396334361072549896) (lf 3691397158) (lf 139103322218709) (lf 123154966773776)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 1925227) (lf 16912449571))) (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 6510223377) (lf 8389566517)) (node (lf 5570224147) (lf 132503030849705) (lf 6510288981) (lf 3309875)) (node (lf 50029859659787) (lf 33539064487979) (lf 123709890961617) (lf 119856968712216)) (node (lf 1335331) (lf 581639) (lf 1941613) (lf 12214362166))) (node (node (lf 11611021453) (lf 7315234859) (lf 7718215763) (lf 950360)) (node (lf 12147957909) (lf 92484965266054652776169490) (lf 50583642456138) (lf 3277139)) (node (lf 120407194820755) (lf 846779546229620890) (lf 827491) (lf 119857371365406)) (node (lf 1482925) (lf 14027399305) (lf 139104396091597) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 15369715802) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 7315497035) (lf 132506990739664)) (node (lf 87420906365063) (lf 26391433527310) (lf 7852499029) (lf 3187075)) (node (lf 87421443301523) (lf 12416622771) (lf 12839366271999406669900) (lf 3187075)) (node (lf 990895282450497676) (lf 491552) (lf 1908841) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 15705350250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 5436399631) (lf 134706483585203)) (node (lf 97316510998665) (lf 62125695688745) (lf 5906153494) (lf 3227941)) (node (lf 119307280490633) (lf 12416639155) (lf 16980386013) (lf 128652524994576)) (node (lf 87421510402190) (lf 1679561) (lf 59380809351242) (lf 11677491246))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 129205167038635) (lf 101553901350691461164236816) (lf 139104664330421)) (node (lf 10134659219) (lf 797232803100295312) (lf 53332287234073) (lf 3178821)) (node (lf 10404224882845061103626) (lf 32989308665898) (lf 15101296848) (lf 126454038577176)) (node (lf 811043) (lf 109964519030918) (lf 68726792478797) (lf 12214640694))) (node (node (lf 1171471) (lf 11879686315) (lf 6107586579) (lf 68727329366077)) (node (lf 1237015) (lf 102816485367955) (lf 121510733439131) (lf 3342685)) (node (lf 120409073868947) (lf 4094124077) (lf 1876195) (lf 126454441230366)) (node (lf 1368103) (lf 1663051) (lf 9298240007368016167084) (lf 138550948364346))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876163) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 7181262859) (lf 62129722695729)) (node (lf 2080514063) (lf 15906250925) (lf 133604958691475) (lf 68726725247036)) (node (lf 2080579607) (lf 133602945163411) (lf 120960977551514) (lf 3342691)) (node (lf 14832328853) (lf 11658900734477227950124) (lf 57731273482279) (lf 11677319203))) (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 14832738507) (lf 1085497268139327664)) (node (lf 711647915559436422) (lf 97318524477583) (lf 14832836821) (lf 3293443)) (node (lf 100615985488019) (lf 12416622741) (lf 139103322218715) (lf 10939924496)) (node (lf 18144022421519) (lf 680003) (lf 7584161833) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 16912449637) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 4966629390) (lf 1099011914909499570)) (node (lf 936845489248256140) (lf 3288670225) (lf 5973385241) (lf 3211559)) (node (lf 7969822186296669536392) (lf 12282290327) (lf 53332555800609) (lf 10200834072)) (node (lf 53328528793617) (lf 1876181) (lf 130307900137643) (lf 15369355310))) (node (node (lf 11476787339) (lf 6862972516324592599178) (lf 123709085524113) (lf 1990887)) (node (lf 12013723795) (lf 63225610018867) (lf 123159866671304) (lf 3342661)) (node (lf 14698143899) (lf 103916399648923) (lf 106993846205060452603936802) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 110016824868412175078228012) (lf 133053121708086)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 88859811120682653817520134) (lf 129207314768011) (lf 62129655578672)) (node (lf 3154239499) (lf 8707709976289488486540) (lf 1089987672217763986) (lf 139104597410012)) (node (lf 2080563219) (lf 8929043885775664726162) (lf 53332555817045) (lf 3244397)) (node (lf 14832279693) (lf 139100906021037) (lf 57181517660198) (lf 12482723875))) (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 12416524455) (lf 15906513101) (lf 63779392733266)) (node (lf 26940249612303) (lf 792729753094504590) (lf 16443416725) (lf 3277079)) (node (lf 1253401) (lf 9002857885867424759956) (lf 139103053766861) (lf 9664225296)) (node (lf 17594266599438) (lf 1728707) (lf 132506789159081) (lf 16107462768))) (node (node (node (lf 1138699) (lf 133056342933606) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 6510223433) (lf 7852679221)) (node (lf 1812111379) (lf 97318524526737) (lf 729161) (lf 3309873)) (node (lf 32437673615379) (lf 101717040857256) (lf 53332488683552) (lf 102264782405656)) (node (lf 6509830169) (lf 6912811079) (lf 1062978719843958954) (lf 133052584837166))) (node (node (lf 13624500363) (lf 1417261) (lf 1080978823225868432) (lf 7852597337)) (node (lf 14161436819) (lf 63225878470707) (lf 51133398278219) (lf 3211601)) (node (lf 14698111115) (lf 103366643826858) (lf 8634112179769926238370) (lf 102265185058846)) (node (lf 1417385) (lf 14564270279) (lf 132507057873069) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 1679437) (lf 132507057856689)) (node (lf 3154370575) (lf 26941189316623) (lf 7852433491) (lf 1139544861982818492)) (node (lf 3691241495) (lf 7852171315) (lf 68725718605901) (lf 3309941)) (node (lf 120956615032972) (lf 1135011022429913260) (lf 15638257831) (lf 14630469667))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 8707854109071898132620) (lf 16443662563)) (node (lf 114908697059469) (lf 1450033) (lf 5973270551) (lf 3326241)) (node (lf 101715094462613) (lf 3691397142) (lf 15101305045) (lf 9664503824)) (node (lf 10671571094) (lf 1646787) (lf 59930565173323) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 7583965201) (lf 112434676543674628493180980)) (node (lf 3422773267) (lf 132503030849681) (lf 53332287332377) (lf 3326259)) (node (lf 50031738740763) (lf 33539064487963) (lf 123709823844560) (lf 123155503644696)) (node (lf 319523) (lf 6912794631) (lf 68727060930667) (lf 13087719478))) (node (node (lf 13758505101) (lf 4094042157) (lf 63228026200147) (lf 852056)) (node (lf 14295441557) (lf 92487031319405306755432466) (lf 50583642456090) (lf 3293523)) (node (lf 102815008776331) (lf 102816283967642) (lf 860261) (lf 123155906297886)) (node (lf 1876141) (lf 15638143177) (lf 139104396091565) (lf 128655343566906)))) (node (node (node (node (lf 1006706695) (lf 126458467762266) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 6241787981) (lf 132506990739632)) (node (lf 96216999387271) (lf 26391433494542) (lf 14564368595) (lf 3195139)) (node (lf 100615582834835) (lf 12685058227) (lf 12839492372788973043788) (lf 3219847)) (node (lf 120958896734348) (lf 4026925088) (lf 7584161895) (lf 1876003))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 5033746447) (lf 16309313747)) (node (lf 114908697043081) (lf 3288719377) (lf 5503500310) (lf 3260709)) (node (lf 119309428007061) (lf 12416639143) (lf 16980353237) (lf 131951059927056)) (node (lf 18144022437905) (lf 1745097) (lf 59380809351210) (lf 13087653934))) (node (node (lf 10403029131) (lf 102816082649227) (lf 132506252353741) (lf 1135041812513980628)) (node (lf 10403094675) (lf 1080961229026328744) (lf 6510288921) (lf 3195205)) (node (lf 10404369013426299748362) (lf 32989308665882) (lf 15101264080) (lf 128653061865496)) (node (lf 1368227) (lf 1646665) (lf 68726792478765) (lf 15369420854))) (node (node (lf 17043571204107) (lf 12684992683) (lf 7718199315) (lf 68727329235005)) (node (lf 17044108140563) (lf 133603213615283) (lf 121510733373595) (lf 3318163)) (node (lf 120409073868939) (lf 8389107771) (lf 1908965) (lf 128653464518686)) (node (lf 30239724216359) (lf 6107537483) (lf 8855504637150434525356) (lf 14631329882))))) (node (node (node (node (node (lf 1138823) (lf 15435874371) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 58829979607051) (lf 62129722499121)) (node (lf 3154255887) (lf 12684992653) (lf 133605361344659) (lf 139104664527069)) (node (lf 1677910023) (lf 133603213598867) (lf 990912328639266970) (lf 3211625)) (node (lf 12684845197) (lf 12685107381) (lf 57731273252903) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 15033213024) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 15906480331) (lf 1990771)) (node (lf 783705509597364358) (lf 96218744414351) (lf 16443449557) (lf 3326211)) (node (lf 100615985488007) (lf 16443187381) (lf 15101305051) (lf 95667175669776)) (node (lf 17044242358287) (lf 811075) (lf 108807456308923179341512744) (lf 15704342563))) (node (node (node (lf 110512261177481) (lf 16913309820) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 1712209) (lf 2007157)) (node (lf 936845489248256136) (lf 7583703081) (lf 6510288969) (lf 3162411)) (node (lf 972878684850667656) (lf 828762948696850582) (lf 53332555735073) (lf 10939990040)) (node (lf 6509830175) (lf 1026937276964864194) (lf 129207851638955) (lf 126455514972206))) (node (node (lf 13624270987) (lf 8633859947400709554314) (lf 132505178546321) (lf 1990839)) (node (lf 14161207443) (lf 63225878454323) (lf 119311240331416) (lf 3244363)) (node (lf 12550627475) (lf 103916399583387) (lf 106994141352965631956762658) (lf 10940039198)) (node (lf 1384611) (lf 7047094345) (lf 110016824881924623227781164) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 981896882577490058) (lf 62129655382064)) (node (lf 25840603750407) (lf 1433647) (lf 1744981) (lf 139104597409980)) (node (lf 3691175955) (lf 8929061900174174208146) (lf 53332555817037) (lf 3309933)) (node (lf 14832607381) (lf 16980091067) (lf 57181517430822) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 14027432077) (lf 63779392733234)) (node (lf 44532435656719) (lf 96768768688270) (lf 9003002018649834406036) (lf 3244315)) (node (lf 48930482233367) (lf 1499191) (lf 14832853197) (lf 13087408144)) (node (lf 17044175241230) (lf 1859779) (lf 1049465172316979368) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 7583965257) (lf 68727329415253)) (node (lf 1812127763) (lf 132503030849709) (lf 5973286937) (lf 3162419)) (node (lf 50029859659795) (lf 101716906541208) (lf 53332488618016) (lf 10201096216)) (node (lf 6509830161) (lf 6912811079) (lf 129758144315562) (lf 138550143057966))) (node (node (lf 9731940491) (lf 3288703019) (lf 1728595) (lf 7785480280)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 51133398212635) (lf 3342673)) (node (lf 14698373275) (lf 103366643826842) (lf 8929260084949279064226) (lf 10603749406)) (node (lf 1482921) (lf 14564335817) (lf 139104127639757) (lf 12483076154)))) (node (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 5436448843) (lf 132507057660081)) (node (lf 87420906365067) (lf 25841409253391) (lf 6241853525) (lf 1139544861982818492)) (node (lf 3691175943) (lf 4094074901) (lf 68725987057749) (lf 3342709)) (node (lf 120958896783508) (lf 4094042145) (lf 15504007335) (lf 14631067738))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 5436432455) (lf 16443662547)) (node (lf 114908697059465) (lf 3288719405) (lf 5906251846) (lf 3178789)) (node (lf 119307280507029) (lf 3691298838) (lf 139103322218701) (lf 15369109520)) (node (lf 10671571086) (lf 1679555) (lf 59930564976683) (lf 100067235512366))) (node (node (node (lf 5033385995) (lf 133057014022256) (lf 5033385995) (lf 5033385995)) (lf 129204361732267) (lf 62128917192781) (lf 139104664576213)) (node (lf 5570256915) (lf 132503030833297) (lf 5973385241) (lf 3277117)) (node (lf 50031738707987) (lf 33539064422427) (lf 123709823844560) (lf 10201374744)) (node (lf 352291) (lf 127007083520135) (lf 62129722712141) (lf 119858981978166))) (node (node (lf 13758734477) (lf 7315267629) (lf 63227623530515) (lf 2072701)) (node (lf 14295670933) (lf 102816619602099) (lf 50583642390554) (lf 3342675)) (node (lf 120407194820747) (lf 1548349) (lf 893029) (lf 10604027934)) (node (lf 1876149) (lf 14564270217) (lf 132507057627309) (lf 131953878499386)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 7315529805) (lf 1085497268139327664)) (node (lf 96217938927759) (lf 25841342136334) (lf 14832804051) (lf 3227907)) (node (lf 87421443301511) (lf 12148170901) (lf 12839492374438441812044) (lf 83572547584016)) (node (lf 1302559) (lf 393248) (lf 7047274569) (lf 1335397))) (node (node (node (lf 92919001325703) (lf 16108003440) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 5369315398) (lf 16309313715)) (node (lf 114910844559501) (lf 7583703087) (lf 1777753) (lf 3309861)) (node (lf 828746454143238280) (lf 100617327796375) (lf 16980353229) (lf 133050571571216)) (node (lf 2214846489) (lf 1876169) (lf 59380809154602) (lf 119858445107246))) (node (node (lf 11476770955) (lf 129205167055019) (lf 123709085556881) (lf 1135041812513980596)) (node (lf 12013707411) (lf 1080961228892078224) (lf 5973286937) (lf 3227973)) (node (lf 10671579283) (lf 32989308600346) (lf 123709823844560) (lf 131951596797976)) (node (lf 1400995) (lf 5436416071) (lf 68727060930637) (lf 126456051843126))) (node (node (lf 1140973579) (lf 11611234445) (lf 102158438020455122562727954) (lf 68727262249052)) (node (lf 1677910035) (lf 133602810945683) (lf 120960977617098) (lf 3162467)) (node (lf 8043618172539877081226) (lf 68723570860085) (lf 1941733) (lf 131951999451166)) (node (lf 56628003282983) (lf 7181279307) (lf 9298226494919463764140) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217616482bf0e4d 0x162a42fc451087d 0x1632430c3a1074e 0xf1a431c1d503b6) (w 0x2174308486587de 0x21a62ce882a90cf 0xdba435c1550351 0x5543f6486d8296)) (q (w 0x21c60e3855090df 0x2192439c59d0cdd 0x1c6438648758846 0x17961d985e50dbe) (w 0xa6243bc25f0565 0xafc1cf4879840a 0x21f60af81b690f7 0x21fe3b4825f0ed9))) (q (q (w 0x22061d583af0b91 0x71c441c1550355 0x219e2ce8866910b 0x1cca443c24b0535) (w 0x62444c1c70386 0x1b3a445c1e1060e 0xdf41cc46cf8e36 0x194c1bf8680911b)) (q (w 0xaec2d2860c911f 0x21b61bb886c8577 0x224613e82810d1d 0x71c449c37d0735) (w 0x225e2f4861a912b 0x15642ad849d10e9 0x1b7a44cc5050a06 0x146c1d986f90e32)))) (q (q (q (w 0x226e2f485c88a37 0xdba44ec4e30ab9 0x28400c489f871e 0x1edc3ea878b1143) (w 0x205445087ce9147 0xd2c09f48a18f6a 0x229e231855c914b 0x22a60b4816d0031)) (q (w 0x22ae3f4878f0fd6 0x1e5e3fe87970031 0x22ac0b7816702d6 0x1ed440a80189157) (w 0x1e6c3ff8018915b 0x1fa43c780188f37 0x22be0af81610f1f 0x1b041d986a90dc9))) (q (q (w 0x14dc29983c69163 0x1e863d080189167 0x5cc45ac1770031 0xeac1d684fe916f) (w 0x15fc2c0868c9173 0x22f6071812a9177 0x1e2e3ea878b0031 0x1f6245fc52d078d)) (q (w 0x1a8c36848c18992 0xeca351c6bd05ea 0x160434748c38db6 0x1ed40fc48c58afe) (w 0x1aa436047b5908e 0x2840db46a983ca 0x231e08d81b48d83 0x5c43cb48c982e2))))) (q (q (q (q (w 0xaaa465c17902ea 0x2840dd48cd84be 0x173a468c175119f 0x11e440e48d384be) (w 0x163a46bc84d11ab 0x1ef400c48d98b3a 0x158c3be48db8f0e 0x20b246fc78111bb)) (q (w 0x97415748e18ac6 0x18741f885ae91c7 0xf1427248e58c42 0xfd431148e7877e) (w 0x46c45a48e987de 0x22d60dc81b7023e 0x302475c2bd073d 0x17fa02fc05f00ca))) (q (q (w 0x8ec311861d085a 0x7cc1a648ed83e2 0x1940db48ef83da 0x23ce0b2850891e3) (w 0x215a47ac3ab075a 0x15fc2ff48f78c42 0xc6c191836e91f3 0x23f638d869891f7)) (q (w 0x23fe0f280050d6e 0x19ca480c245049a 0x137433949038c96 0x241e125829e920b) (w 0x12484c6490f05 0x6da34cc69b0d32 0x1924318469b82ca 0xac413d82689217)))) (q (q (q (w 0xddc1cd490d8566 0x7740ef82b2921f 0x140a486c90d1223 0x8142c8491382f2) (w 0x78c2bd856e922b 0x1a403585d0922f 0x18841f8846a9233 0x19c2e8491b8c3a)) (q (w 0x167433a491d80ca 0x24862f485ca923f 0xaba491c6470d19 0x17a4346492584be) (w 0x199c334856e924f 0x22fe29488be8adf 0x2242494c0e70369 0x1982495c1f30cc2))) (q (q (w 0x174c491492d894e 0x24ac13349238c5a 0x1a4c195868c9257 0x9f414182ae925f) (w 0x24ce11582ae9263 0xacc11580370441 0x1a41594935855e 0xbb41ae4937921a)) (q (w 0x24ee250848c9273 0x186a49ec2d10561 0x5e41ba493f8b52 0x250e2e9861a9283) (w 0x14224a2c4ab0d25 0x1bc24a3c3ab075a 0x252636d86f18e36 0x16624a5c59b0b15)))))) (q (q (q (q (q (w 0xaf439e494d8b36 0xa3c15f894f8f96 0x217642e894e92a3 0x183a4a7c5d50d09) (w 0x148c1e349538baa 0x255e25283c692ab 0x16ba4acc1f305bd 0x256e30d8621046e)) (q (w 0x25524aec4a7078d 0x134433949558a42 0x248e49185ba92bf 0x624b0c2610565) (w 0x1b6a3a3c7510e8e 0x1b6e1d9800511fa 0x23f617182eb11fd 0x198e344832b0cc5))) (q (q (w 0xf1a0f3c1e70031 0x25c0db468988c6 0x1574215855892c7 0xeec1e084e712cb) (w 0x25a6181837492cf 0x1562458c8b103c9 0x1a324b5c55b07de 0x15ec2b6496d894e)) (q (w 0x7c402383c68adb 0x25be2928690808f 0x140a351c6a303c9 0x6a24b8c509084a) (w 0x117c2ad4973820a 0x25de324867292eb 0x25e61fe84030db5 0x140c27f806b0821)))) (q (q (q (w 0xc8431d866080d7 0x17fe21885fe8c77 0x18ca4bdc17906dd 0xdd24bec5c106b2) (w 0x17542dd497f8b8e 0x11ec23886da9303 0x138c27083c69307 0x261e2cd8622930b)) (q (w 0x26261cf8675056a 0xdb2344c45d0d11 0x13da4c5c3210656 0x24cc159498d8a22) (w 0x263e26489769267 0x183a4c8c5ef0b91 0x11442a7499388a2 0x265e04b81b0932b))) (q (q (w 0x182a4ccc0850359 0x11342a8499b88a2 0x267e285854c933b 0x2686445828104c9) (w 0xeca4d1c5110a99 0x45425d46e58dca 0x162a4d3c769134b 0x1f1c3e589a98b3a)) (q (w 0x174403289a09357 0x3ec25d49a18c7e 0x98c44549ad8372 0x100c08b8982935f) (w 0x12ec25b8449089a 0x26b403d8443088a 0x1da43e187850f76 0x1edc4d8c3d1134a))))) (q (q (q (q (w 0x15724d9c4c90cce 0x12ac2ac49b5888e 0x3c13249b7894e 0x1a4418e83630612) (w 0x174414086011166 0x15844d549b98c8a 0x1f143c389b91377 0x6da4dcc3c10f7a)) (q (w 0x26844d782651232 0x10fa4d0c6450ba2 0x26f62ae89af888e 0x1d242cf84e112f2) (w 0x43c08481170b16 0x1f0c3c287bb0976 0x26fe2b083d1091e 0x17b44d287691342))) (q (q (w 0x1f041e889b71372 0x1f1c3df87bd1366 0x26863c386670f6e 0x270625f85350ab1) (w 0x1efc4d987c11342 0x22a428449a18f8e 0x22a63de87871342 0x191c2e985110cfd)) (q (w 0x10fa4d0c6570f9e 0x155422389b387a2 0xfec3e389a10f82 0x270e25584a70f7e) (w 0x13244e2c5590f81 0x1da40aa898c938f 0x3a407287b9036a 0x1ef43c380191116)))) (q (q (q (w 0x26940db8768931b 0x272648c806707a2 0x170c1fd87c7131a 0x1f2a4c6c6670f6e) (w 0x26343e785e9123e 0x19143df87c10f8e 0x263645485c31386 0x12ba4e5c1090669)) (q (w 0x272c3a484e10a6a 0x1e1c4e4801901be 0x191417087b70f7a 0x270c4c687c70cce) (w 0x26f24c6c8a90b86 0x13243e083fb07a2 0x22a43e3898d097e 0x1e1c45b89a69153))) (q (q (w 0x12fc4e348b78f7a 0x14ac28188b7131b 0x199c3db88a907a2 0x26843df48a98f8e) (w 0x22de25584a7138a 0x26944d0c1650ed1 0x1f1c1e884c9137b 0x12ac45b8503138a)) (q (w 0x22de33387b7094e 0x26c63db89b10f8d 0x1efc3e084c90cce 0x1f1c1e889b89387) (w 0x26e64e188b70cce 0xcd44e3c0fb0369 0x19142e882e106d2 0x1da44df86670f6e))))))) (q (q (q (q (q (q (w 0x199c3db83d1134a 0x9944df85d09393 0x1e1c4dc85ed1392 0x199c3db80070f8e) (w 0x270c3df88a9116e 0x1ef420789c31382 0x26e645480070782 0x26fe4dc852b09fd)) (q (w 0x15624e0c4470ab5 0x1ec45a49c3897e 0x272c3b48749088a 0x1ef43c384c9134a) (w 0x5e44d348b58f6e 0x13843a449a78f6e 0xc2418f89cb095e 0x148428189c3134e))) (q (q (w 0xb841e888b50f82 0x26fc1fd85c30c8a 0x199c3db88b71372 0x1e1c3e388a90012) (w 0x156c3e043098cca 0x174c3e3859d1336 0x17ac3e5842d0862 0x1f143de8309078e)) (q (w 0xf4425b43098cca 0x170e08a81a8895f 0x12ba36fc6df0765 0x1e1e3e38431131a) (w 0x1f2c2ce85d31335 0x127424f89c50f8e 0x1ef43e28787078e 0x1e1e332830908de)))) (q (q (q (w 0x1f1c454c4c9095d 0xf1c24e849f138a 0x11bc33287870bd6 0xc263de87c50612) (w 0x1e1e12083fb0b9d 0x260c4bc810f0979 0x102c29184fe916f 0x269e228854a931b)) (q (w 0x26b24dcc0fb0371 0x26b61e8844300f6 0xeca4dfc15509ed 0x9dc2f246e38dc6) (w 0x27260428440938b 0x11fc4a4c9490765 0x273e0be8508939b 0x1f2a4e8c1150669))) (q (q (w 0x1a324e9c7c710e6 0x1b420745298a52 0x27324eac5cb0b92 0x10fc069859f0892) (w 0xf4425d84b70b16 0x275e2238556939b 0x195c4ecc5330d19 0x277634687ce93b7)) (q (w 0x277e2a5850b0a22 0x1ef427589bb13a9 0x26ee3e383d10782 0x270c4d083d11349) (w 0x26ec3df85210a06 0x1f1c18486670f6e 0x100c1fe88b69377 0x164421f859f0412))))) (q (q (q (q (w 0x13ac4ea85610b16 0x1ef43e187850f76 0x123c1e086670f6e 0xfec21f48b787a2) (w 0x1efc29084ff13c3 0x26ec4ad8447116e 0xc243e387c507a2 0x156c252855c916f)) (q (w 0x1f2c22889de9377 0x1f04264830913c7 0x111c4ef49e5916e 0xc243e289e512b6) (w 0x279645b87c10992 0x1f1c4f3c3d11355 0xfec17088b493d3 0x158445ac5c90c8a))) (q (q (w 0x199c3e383d113d2 0x1efc45b87c10612 0x142c2a549eb93ca 0x15844e683fb09fe) (w 0x123c31387c30f76 0x6d24e6c4c90f7e 0x273445a49ed81ca 0x1f1c1e887bf0cce)) (q (w 0x27944f5895b088e 0xc243e288b70f82 0x270c215855c916b 0x113c46148b7897e) (w 0x1da437f89ad0e36 0x26ac4d286510ad2 0x1f0c3c287bb13a6 0x26b63e587c707a2)))) (q (q (q (w 0x26b24e6c8b30d19 0x10543db85b3116e 0x274c344895a93a7 0xc2431389cd0f9e) (w 0x1ef445a83c70cce 0x15844f349d38f8a 0x278c3df840b0b92 0x277c3df49e38f8e)) (q (w 0x111c211842b09fe 0x1f0426489e312b6 0x1f1445a83c713a6 0x21ca45ac3090f7a) (w 0x1f2c4db83c7116e 0x191c3e387bd0f8a 0x26dc34448b7916a 0x1ef43e288b712b6))) (q (q (w 0x217a45bc309116a 0x191c43949b787a2 0xf444de850293a7 0xf1c25587bd081e) (w 0x274c3e5895b0846 0x1b445b87c10992 0x22d431a85cb0b92 0x1f1c18487bd0f8a)) (q (w 0x18d633286670f6e 0x1c9a45ac0850355 0xebc48b48b7810a 0x15b60f1856c922f) (w 0x87a187c1e1061d 0x160432e421f83ba 0x122e1d6848a8cbb 0x15c2330c5810cc1)))))) (q (q (q (q (q (w 0xea41ec457183c6 0xf6e1d483da87b3 0x992186c1e10619 0x77c134426583be) (w 0x99e0ef826684d3 0x1222207c3ab081d 0xeb42464489875a 0x8860ee8220891b)) (q (w 0xc2a32fc5810cbd 0x77c135430b83c2 0x17f62bf85fc84d7 0x104a208c3ab0821) (w 0xeac43a44138756 0x16c62be85b090eb 0x17e2300c57f0c01 0x15fc2fd45f98afe))) (q (q (w 0x16be2be85ae8bf7 0x24b249dc3ad1275 0x78c2b7492d8b02 0x18ee2c0863a8adf) (w 0x169a331c4ab0cc5 0x15e432a45a78aea 0x10261d184088cab 0xbd2129c1d704a5)) (q (w 0x76417942f583b2 0x179e2bb85e685e7 0x11fa2f1c5770bc5 0x75c128447f874a) (w 0x8360ea820c84a3 0x159a105c1d50415 0x76c2b2456783b6 0x15a60ed85688acb)))) (q (q (q (w 0x24d24b0c0a112c1 0x75c48049119222 0x24d61d189789203 0x24aa4bcc3a51305) (w 0x1a94002492b83be 0x1a9e35380048d4b 0x1234ec69d0009 0x1a84002469f8d3e)) (q (w 0x1a8635b81e4800b 0x79235bc6b903c9 0x1af40f246b98d76 0x79635f81e48d77) (w 0xeca35ec6dd0765 0x1c6c37f43b38dc2 0x1b0e38d86c28d7f 0x1a72363c71b0d8d))) (q (q (w 0x1c7435b469d8e3a 0x1af638e86bc8d6f 0x1a7a36ec7190e01 0x1c6435c469f8e32) (w 0x1b7e38c86de8d73 0x1aea002c7130009 0x1c4c1d946bb8e26 0x1ace37e86b28767)) (q (w 0x1bd2370c6fd0dd1 0x1bf435246e98dfa 0x1b8e37e86e28d4b 0x1b5235ac6d90d69) (w 0x1b6435346d58db2 0x7760ee80188d4f 0x620f5c1eb0031 0x74c00c41e383c6))))) (q (q (q (q (w 0x77e0ef801883a7 0x620f0c1e10031 0x1e7c00c41e983d2 0x1bd63b380188db3) (w 0x6237ec7a50031 0x1eb400c46ff8f62 0x1c4e3d480188e03 0x7e200cc7250031)) (q (w 0x440fc400b8016 0x5600a81f88023 0x159a0fcc79303f1 0xe9c2b24567874e) (w 0x15a61d385688acb 0x15922b3c5730acd 0x15cc2b445658ae6 0x1c6640287a08ad3))) (q (q (w 0x15c238dc3af0ad9 0xebc2b745718af6 0x18ee250863a8adf 0x78a331c5810cc5) (w 0x1e440e941e3875e 0x1b6640186d883a7 0x1bd20fcc80503f1 0x202437e46f58ee2)) (q (w 0x1bfe40986fe8dfb 0x1c4a380c80f0e01 0x1cbc00c47139016 0x120431e89d48033) (w 0xc243e287bd078e 0x130c371471d8c6a 0x69c2224725899a 0x15a23b3c4f9097a)))) (q (q (q (w 0x270c4d647938e06 0x1f3c211842512b6 0x18f43db89cd0b92 0x1c7420a86670c6e) (w 0x16cc31387c50f7a 0xc2633286350612 0x1f3a31ac4011365 0x182c2e985d5139a)) (q (w 0x1f243e287bd0b3a 0x111c31a471d8612 0x7b42d786228f3f 0x1e864ad88f9050a) (w 0x1e96008800b03c1 0x111c22e871d0f95 0x1ea6285855a8e3b 0x13ca3d6c40109f1))) (q (q (w 0x168445847b18802 0xc409449838b3e 0x26ce0348266935b 0xdd41b7827d04cd) (w 0x274e00780eb137b 0x21b6341886d09e9 0x13e44efc3570b7d 0x1a9436949e38d02)) (q (w 0xc243cf87c893cb 0xf1c3e389bb0f7e 0x1aa4f3c7bd0f8a 0xf1c29084810612) (w 0x279e4f387bd0f8a 0x824227804f12f1 0x182c22284f709e6 0x167420083d10b1e)))))))) (q (q (q (q (q (q (q (w 0x256c3e787cb0baa 0x142c21888b30856 0x1e143e187c50f7a 0x105433387b70f8e) (w 0xc243e487bf13ce 0x27ac3cf855a93d7 0xc243e487bf0f8e 0x27ae2f9895a8613)) (q (w 0x108c27f86370e39 0xc24291855b0a46 0x23e2184c7c713ce 0x1c7630d8623050a) (w 0x1a444f3c2890bf9 0xdba4ecc9d913df 0xe0c35449f182c6 0xf4c1e586da93e7))) (q (q (w 0x13e428a897893eb 0x1da40db814b09ee 0xf2c03d808500fe 0x10fc220872707a6) (w 0x1f0c2ad844708d2 0x22dc220407f8f0a 0x3e245bc44708d2 0x6540cc80db0652)) (q (w 0x1a9c38249f7836a 0x25d629c897493f3 0x1aa24fdc06504cd 0x1a9c37b49fd8452) (w 0x5400588da93ff 0x115430748db8022 0x280e03d81b89403 0x28163e4894f0f95)))) (q (q (q (w 0xe6c1be816f0f71 0x26860df89a0940f 0x19941844a07940e 0x282629a83c68613) (w 0x19fa505c7bd0f8a 0x16d6279862d0b6a 0x283643682e10c61 0x1a42507c5d30b91)) (q (w 0xa043004a11871e 0x156250ac5d11427 0xcc0ee4a179416 0x110402784f89433) (w 0x1a8449a86991437 0xb1c2d180ff020e 0xe6430584b90586 0x1eec3e186730c9a))) (q (q (w 0x287622384790f0a 0x287250fc6690f6d 0x1a4434683770ba6 0x26ec33986490f9e) (w 0x12fc3e58a0b091e 0x285c2708749094e 0x1f343de87c5078e 0x243c3484a1d8612)) (q (w 0x288e1e589349443 0x41425c4a2587a6 0x28843e74a2789a2 0x11a439381c912ee) (w 0x138425387491376 0x1f141e38a17097e 0xc243e68a0b0f7a 0x1b8c3874a1d943a))))) (q (q (q (q (w 0x28a613c870f8bc6 0x1c1e35b87070b4d 0x15524fcc9f90ac9 0x26c0dc4a2b88da) (w 0x28be0bc8504945b 0x25bc1bb89a10735 0x26862818a070f9e 0x1edc503c2ed1395)) (q (w 0x1ee41e887c70cd2 0x22dc3b48179087e 0xfec281855b088e 0x26843a448b789fe) (w 0x285c24e84e1094e 0x1f141e38a1d0f7e 0x26e2505ca0b0f7a 0x177c4584a1780f6))) (q (q (w 0x52c4e34a1d8bc2 0x27be4f7868c9463 0xfec519c14b0a09 0x28de1fd84fe946b) (w 0x2776323864913b9 0x198251cc32b0d25 0x25945054a3b8656 0x52c170836e92cb)) (q (w 0x6d409b8194947b 0x186c2cd866e947f 0x19ca520c6490bd6 0x29163248a43897e) (w 0x1a4a523c3090f9a 0x10b451dc68d1476 0x291c3e785370ab6 0x259450583c10612)))) (q (q (q (w 0x109621285c8948f 0x29262dd82730bcd 0x1f1446d4a4b8b82 0x199c33289b091b7) (w 0x29363df89b18f9a 0x154527c0cf0d4d 0x294620085bf09f2 0x286e49a8a1b0d4d)) (q (w 0xf4c2878a510dc9 0x12dc25c84f30796 0xf1c3e4848f0802 0x1ef42e985f30bd2) (w 0x1e143dd87c30f8a 0x142c4ee867294a7 0x27763e0847914a6 0x292c529c6290ce5))) (q (q (w 0x1ec423a86df0e1a 0x43c50d4a4b8802 0x1f1c37286690f6e 0x12e41e883cb07a6) (w 0x1f0c2288479096e 0x143428787850f76 0x286c4ee87ca9437 0x166c33a49dd8f82)) (q (w 0x292c3e485e90c36 0x152c223844d0892 0x1f2c3e787bb0f86 0x1f0452689dd134e) (w 0xf1a4eec7cf0f7e 0x6ca50dc53d0a7e 0xe7a526c14b00f6 0x13244ee4a55856a)))))) (q (q (q (q (q (w 0x1aa438849dd8f82 0x191c1c8868e94af 0xb5c2cd88db0cde 0x1c9c310861b05b2) (w 0x1f3c2a5844708a6 0x25b6252896c94b3 0x236e16c82d711b5 0x292a52dc96d1475)) (q (w 0x292e2a5844d0892 0x19c252ec1cd0735 0x16742b24a5f8b4a 0x794189862f0ce2) (w 0x177c371870314be 0x134c33f86830bc2 0x178632489a709b2 0x178452fc5d50cfd))) (q (q (w 0x18b22f0c5110c92 0x15943268a6188f2 0xb0c371870303ca 0x183c2ce85a50b46) (w 0x143428784510c16 0x13ac2a189dc94c7 0x1f0c3dd87850bc2 0x299e26489a694cb)) (q (w 0x189c51d85d314c5 0x299c2858a65077a 0x1eec3c285e10f9e 0x13c52745e18f86) (w 0x8c23c84b909f2 0x1784200885f0882 0x143c28686e50992 0x114453283dd14ce)))) (q (q (q (w 0x17863c287bb0f86 0x296242fc70d0bc5 0x250a527c7cf0bd2 0x1924337867f0b36) (w 0x250e2a58447149e 0x250c3e489771495 0x1f2c3dd87c30992 0xef451d49438bc2)) (q (w 0x29443e449dd93ba 0x1e143dd85d30bd2 0xf4c1e586e513ba 0x1f0c23c84b9096e) (w 0x189c27585430f76 0x1f3c286850f0a16 0x17843e589430a22 0xfc430e45e18992))) (q (q (w 0x7c22249438c42 0x17224eec3d30976 0x19943e34a4b8ad6 0x1f32528c7cd149f) (w 0x17844d84a598cca 0x17cc03545e18992 0x19d24d8c7bd0bd2 0x1eec3e183b30b3e)) (q (w 0x1bcc4bb847e94c7 0x26c43e7851914c6 0x124c237850b0f7e 0xf4425b84bb01a6) (w 0x107420c843e9363 0x187446d846a94cb 0x28ec1de83c10c36 0x191c195866f0b36))))) (q (q (q (q (w 0x1a9a195c6930d1a 0x10fc39380530106 0x186c22384670886 0x256a041c7850f76) (w 0x1c9e2c187c5088e 0x10fc029801f0d4d 0x20c39348db8886 0x12ec25b80d311b6)) (q (w 0x1eec3c283d10992 0x19bc2cd859f0dca 0x189c19587cf0c92 0x299453186f308fe) (w 0x12ec24980d31362 0x1eec3e183d1096e 0x132428585e10a86 0x1bce22389888107))) (q (q (w 0x12dc25d80d308fd 0x26c64bb8a508e4f 0x151c3794a638f9e 0x43c50f46f38992) (w 0x12ec23e88da94cf 0x1bec36f83cb096e 0x240c37dc51d0df2 0x1e143dd87c314a2)) (q (w 0x5940d94a698cee 0x3ec3b4c1a50ed2 0x1ec5288a530972 0x29a420c84410b76) (w 0x174c3df85e90f92 0x236c37b4a698aa2 0x12dc25d80d308fe 0x1bcc5348a6291b7)))) (q (q (q (w 0x1bce04184c90bc2 0x1da2531c4270821 0x1f3a3b4c0fb00f6 0x2944313832b12ee) (w 0x20c264850b0a86 0x252439340838de6 0x182c33c866e8de7 0x25242ce89b09293)) (q (w 0x1bea4a4c7cb08a2 0x1bee3c287bb0f86 0x12e43158335143d 0x1bec20c84410ed2) (w 0x11442a887bf0ce6 0x20c4a487cb14b2 0x147237dc5e10992 0x1f1a28ec6df0df2))) (q (q (w 0x18a446d46fb8df6 0xf4443989ab096e 0x1e143dd86fb0b06 0x1f2c22884c90bc2) (w 0x126c33940838106 0x20e26480830df7 0x17224a4c7030ac9 0x30a4d5c5eb0816)) (q (w 0x10844e249b18852 0x27162ce860b0c22 0x16ea50fc6471441 0x1ee252cc4210832) (w 0x1a9c348824f071e 0x1f0c33986e50c8e 0x299c48187850f76 0xf4c21b87c70b7e))))))) (q (q (q (q (q (q (w 0x11bc25b84b907a2 0x17a42f987c900d6 0x263c3e7832b0ba6 0x1ef42a5844d0892) (w 0x1f2c2f087bf0a86 0xcae3138083134e 0xcac4c785310f9d 0x2944195c5e10f7e)) (q (w 0x19cc32886f294cf 0x1eec3e18a6707a2 0x1124226832b0bc2 0x1112379c0830a96) (w 0x12ec2378769146e 0x153452883d1096e 0xcac37987cf0a62 0x132404185e10f7e))) (q (q (w 0xcae3248a5e8107 0x17861ba838d04cd 0x186a379c16f06dd 0xc741864769888e) (w 0x28de1ba87bb86e2 0x29461f783f5112d 0xdc252fc3f50c35 0x29a61318a6782d6)) (q (w 0x29ae28280eb0919 0xf04291840b131a 0x138c45b8748931b 0x1f143de86890aaa) (w 0x26142ac48b7877a 0x1f143de89a10e92 0x1f024d0c0830f82 0x2262536c0830a4e)))) (q (q (q (w 0x20c3e087c50f7a 0x2684537c48d01d6 0x282c1de865d14da 0x197604187c1131a) (w 0x11744b284bf1481 0x259604187c11416 0x26860418a470f81 0x2682520c6890ab5)) (q (w 0x291e04187c112d6 0x18c427a83550d05 0x1efc23c8a470a16 0x1f3c3e686490cba) (w 0x1ef41e08a408cbb 0x123427f4a478f8a 0x282c21181690782 0x1ef44b5855b1132))) (q (q (w 0x149c04187c10f8a 0x1f2a536c0830f82 0x278c28585d500fe 0x1efc23c84010f62) (w 0x1f0432e87c914da 0x1f3c3e686490106 0xb1c446407f8f72 0x1f143de8a408cbb)) (q (w 0x278e1de80830f82 0x20c3e0896b0611 0x20c3e0807f0a4e 0x29c61be839c94db) (w 0x1d2408486670f6d 0x157425f84e30976 0x1a2433287c707a2 0xc241de87c50f7a))))) (q (q (q (q (w 0x1fc3e2c0830f82 0x9b411286a894e7 0x174c300888f0c1a 0x15a42c7870513aa) (w 0x27a41e8859d0ac2 0x1ef42d986650f8e 0x1ee43e787850f86 0x1fc18483bb0c4e)) (q (w 0x1f2c53680830f82 0x277c27b478594e6 0x1f2450284010baa 0x1efc3dc87cf0f0a) (w 0x1e1653987cb14da 0xc243c2850b12d5 0x1fe04187c100fe 0x18923c2c9650f99))) (q (q (w 0x291c50547b98ba6 0x1f0e23c87b08f7b 0x1ef428585230f7e 0x1f0450587850f92) (w 0x22da3c2c7cd0106 0x1f3404187c114de 0x20c3e08527077a 0x28323dec7cf0f0a)) (q (w 0x1efc23c89e30a16 0x1e143e686490f7a 0x24d23c2c7cf00fe 0x1f143c247bd8226) (w 0x1f1607689d28f0b 0x21b23e3c52712d5 0x18c4170896b0a16 0x26843e387bf08f2)))) (q (q (q (w 0x192403f80830f82 0x12ea03fc7cf0f9a 0x167452747bf87a2 0x1f1e3e584bf0cea) (w 0x111c2328867149d 0xc243e587c70aba 0x1fc3c280830f82 0x2874163839880ff)) (q (w 0x1a1434186530ca2 0x172412d86008f0b 0x177c30547c78ba2 0xf0451d47c98896) (w 0x25ac2ad8a0b085a 0x1f3e52888a68f97 0x1f2a433c3d31269 0x20c3e0807f0a76))) (q (q (w 0x21b62f98a3a8f97 0x3ac447c4110a09 0x22de035848d001e 0xc244b2c53b12d5) (w 0x1fc04187c10f96 0x20e50f867280ff 0xc26297852b078d 0x17242e884311425)) (q (w 0x11bc1fd89228f83 0x21923e5c5030a0a 0x186a215c4a50856 0x29ac27f48658bd6) (w 0x26860b485029247 0x1a4a4c8c40b1321 0xc324e9c5f1071a 0x27561b6837101d2)))))) (q (q (q (q (q (w 0x277e35086c704a1 0x278e49188750ab5 0x27a62f883930d25 0xb6a502c043028d) (w 0x1a2444b4a0b84f6 0x284e23c84ae941b 0x1a42432c68910c9 0x109c27f4a478512)) (q (w 0x142c5194a4f8862 0x29b6181836e94d7 0x1a3a537c0730181 0xa041324a738bea) (w 0xb2c35b86ca94eb 0x29de18485048d97 0x29e61e385ef1475 0x1a0a31dc63b0d29))) (q (q (w 0xb1c3544a7b8c92 0x8042c64a7d8586 0x4540d64a7f8b42 0x29444b683c69503) (w 0x4544354a838bd2 0x13961fa84e4950b 0x140a543c30706e9 0x1b441794a8986ca)) (q (w 0x2a3624389a09517 0x279a436c3c110d9 0x279e348868d085a 0xe7a547c3c10bf9) (w 0x18262a886750c12 0x6ca548c4790971 0x11e425b4a9382be 0x2a5e445836e952b)))) (q (q (q (w 0x29e254cc1250369 0x22cc2ac4a799166 0x2a7632c868e9537 0x156254fc5250ab5) (w 0x4840dc4aa18a4a 0x2a9622886109547 0x2a9e32986511439 0x1f9a214c42900f1)) (q (w 0xdc2554c511071e 0x57c3c54aab84ba 0x29e14780a6955b 0x77a557c25f06e9) (w 0x100427b4ab180d2 0x168c2d28a1c9567 0x2ab60b08aac943b 0xdd255ac5df0c1d))) (q (q (w 0x13742a64ab784c6 0x5340a886a69573 0x2af61c0839a9577 0x2afe15b82b90d41) (w 0x2b060a781530d49 0xe6a504c5391411 0xae40f24ac386f2 0x5e42844ac5856e)) (q (w 0x2b2618e8374958f 0x443c54acb86e2 0x18b2566c7dd002a 0x114c3944acf8c92) (w 0x2b4e0b7837095a3 0xaaa566c00b1599 0xe3c3494ad58b2a 0x2b6604e82b095af))))) (q (q (q (q (w 0xdc256dc2d5055d 0x12742454add84be 0x2b8618e869095bf 0x2b8e28280eb09fd) (w 0x6b2572c2690555 0xb541584ae7820a 0x2bae0b181b695d3 0x19aa576c4010b81)) (q (w 0x103a2b6c56d0c8a 0x2bbe2e885cb084e 0xdba566c7dd1599 0x59c0cb4af1860e) (w 0x3740ce4af3871e 0x8c41104af58332 0x292c2b58a1495ef 0x285610982aa8ad7))) (q (q (w 0x3a61b880e906d9 0x1e257cc2830c41 0x2bee0ca8197050e 0x140a57ec6650fc9) (w 0xbb43174aff917e 0x2c0e190830c9603 0x2c16072803103c1 0x2c1e0f682cf11c9)) (q (w 0x782584c9811065 0x97451b4b0b81ca 0x77c0ee82b2961b 0x174453a85c8961f) (w 0x81c0ff88fe94eb 0x2c46176863083ff 0x2c4e1fd85d30b9d 0x23fa58ac2ed0665)))) (q (q (q (w 0x141258bc3a70ae6 0x2c6e0b28b198a62 0x14122f0c5e106dd 0x2c764e7848d093e) (w 0x2c7e003800f0251 0x20aa590c49f0919 0x111c4c34b23840a 0xb8c1bf835a930f)) (q (w 0x46c08f8796964b 0x2ca63248824964f 0x18ba595c31d061d 0x109c2e84b2d8ac6) (w 0x2543904b2f8b96 0xf442214b31810e 0x2cd622a86109667 0xa7259bc0950359))) (q (q (w 0x2c8c3ec4b39840a 0x2cee22a87329647 0x6d259ec1150971 0x17b42e54b3f82c6) (w 0x2d0e06488889683 0x11125a2c4510881 0x2d264258b4787a2 0x1b225a5c37d06b5)) (q (w 0x1bfa128c2510d4a 0x2d3642180110016 0x4400581df0555 0x4400581dd03f2) (w 0x44005878e969f 0x7e45a74b518fe2 0x2d4e05181b8969f 0x5cc4634b55823e))))))))) (q (q (q (q (q (q (q (q (w 0xaac0318a1896af 0x545a84a19855e 0x2d660748a1896a3 0xdc25a7c015169d) (w 0x2d6e12a8b5996b2 0x1bd25aec3d10ef5 0x543bc800b0022 0x12ac3304b5f8ef2)) (q (w 0x2d8634984ab8d1e 0x1c825b1c33b06d9 0x10b447c4b6588aa 0x6d25b3c61d0c46) (w 0x3b42844b698242 0x2db62b78aee96d7 0xaaa5b7c32306d9 0x274a5b8c233045a))) (q (q (w 0x12ae1c685f10956 0x122a4e9c38d13a9 0x25c4208448b893e 0x25143304b738a12) (w 0x291e523868c928b 0x2dd615982571219 0x172a5bbc5f5160d 0xdc22f8c2570be2)) (q (w 0x2dba498c2551262 0x251432f4b6f8636 0x251610c82b28cbf 0x1d4a5bcc4550e01) (w 0x1a243114b7b89ba 0x2dfe2f4861c96fb 0x1aa45c0c7050acd 0x2e16200843e9707)))) (q (q (q (w 0x9a25c3c4010881 0x28400c4b8980d2 0x15425c5c0a3013e 0x5e41b84b8d88a6) (w 0x23ec186836e971f 0x6dc03283709723 0x2c141b74b9382ea 0x158c3ef4b05836e)) (q (w 0x2c165c98b04972b 0x2e4e20183fd12f1 0x6d25cbc4310bf9 0x97c5774b999616) (w 0x2e7612f85d09737 0x15b25cfc1e315dd 0x24a45b94ba18cca 0x17543be4929801e))) (q (q (w 0x1a3c5cb86909747 0x270a5d2c327172f 0x97c5b34ba78a16 0x13ec2454ba98556) (w 0x84456c448b8c8a 0x9740ef8b5f09f7 0x7725d5c77104aa 0xabc155809d0132)) (q (w 0x1bd25d5c7711756 0xaa25d6c09d0132 0x2ebe1688211013a 0x2ec622f8465078d) (w 0x2ece01880370561 0x14125dac2571681 0x18325dbc40d02da 0x2eee15f8bb98b3a))))) (q (q (q (q (w 0x2ef616b82d916bd 0x2b4a5dfc0450281 0x28e44934bc1871e 0x286c3494a398bd2) (w 0x2f1603d82ae9787 0x15425e3c6890aa9 0x17a43474bc9888e 0x2f3620087729797)) (q (w 0x140a5e7c467078d 0x17543054bd182de 0x2f561c8869097a7 0x16f25ebc3f50b61) (w 0x14443b94bd98496 0x2f7638b865497b7 0x1d325efc5630b21 0x13443a54be189a2))) (q (q (w 0x2f9604f846c97c7 0x1d1a1f8c3f10b61 0xa244724be789a2 0x13443aa4be983ea) (w 0x13743a14beb8992 0x2fbe1e8858e97db 0x15541de83c108d9 0x2fce200885497e3)) (q (w 0x1a5a5fac0650555 0x2fde1e085330bfa 0x229a5facbf50561 0x1e025fcc3bb130a) (w 0x8c41584bfb8cca 0x2844714bfd846e 0xdc412e8b0a97ff 0x73c3ba4c0186de)))) (q (q (q (w 0x1f8a444c8890e42 0x149c44c4c0388a2 0x301e0798148980b 0xf1a604c0950355) (w 0x47c3c54c0b8cb6 0xebc2b84c0d8236 0x15be2bd856e8ae3 0x17fa030c0610851)) (q (w 0x48460644298afe 0x14a632b85288bff 0x28b23d2c0150f49 0x7d45bb4c0d823e) (w 0x2c5e0ed8b1696ef 0x1aa255c1f30955 0x75c1284c0f9172 0x24a60b9892884a3))) (q (q (w 0x2a9a50ec5751439 0x7540ff4aa78aee 0x260e2ba898283ff 0x103a45bc8b9116d) (w 0x30462e485cb00da 0x2c1a3d2c1f90f49 0x3c5864b0783ea 0x2d463f88b50961b)) (q (w 0x140a57ecafd0fbd 0x158c2c64c138a16 0x305e2298740982b 0x15a260cc3bb11f1) (w 0x5cc54c4c1b8e0a 0xf0c2bf8c1082e7 0x15fc30e4c1d8af6 0xf444274c1f8afa)))))) (q (q (q (q (q (w 0x86c10788e49843 0xd1c3338b2a9847 0x16ba595c0090062 0x57c54c4c199832) (w 0x309e28589c0984b 0x6da614c59d109d 0x28aa615c0a102c2 0x28ae1de83c1093e)) (q (w 0x172c2e4806d04c9 0x4940938b0e84cb 0x30be04f81b8985b 0x1802618c0f30339) (w 0x2132619c5cb165e 0x16744244c358b3a 0x30e600a8b0e986f 0x20c461dca91102d))) (q (q (w 0x30fe1e8884c987b 0x1a4a620c0e306dd 0x197c5394c438bea 0x14943494a738bea) (w 0x210c3248846988b 0x22b43248b4c908f 0x211c0058011002a 0x311e12f85ca908f)) (q (w 0x2c008801503c5 0xbdc3d24c498af6 0x313600a81dc9897 0x215a627c4550e7d) (w 0x1b5a628c8590c92 0x167433846bb8d76 0x5ec5b5836e8daf 0x175446987e096d7)))) (q (q (q (w 0x97c5ac48d38ba6 0x315610e891698a7 0xebc1d583b70f8d 0x31660b7850498af) (w 0x1aae34e86ab0231 0x312a62dc40d139d 0x31761ba83710716 0xdb262fc09d0565)) (q (w 0x19a448b4c618606 0x319604e86f498c7 0x2e92633cbb30de9 0x13445484ba583e6) (w 0x2d84547866098d3 0x174c3064a8f972e 0x2a3c1428b6098d7 0x30cc14285ca96c3))) (q (q (w 0x2d965b2861098db 0x142260ccc1916cd 0x11bc6094c6f87f6 0x31c60bd8a189827) (w 0x236a639c3d10b21 0x42419b48db87a2 0x31de176833498eb 0x31e65b78b711891)) (q (w 0x1c4a63dc38906dd 0x20ec00a80110016 0x31fe042888298fb 0x77a640c25501d1) (w 0x2072641c0150016 0x100440b4c858ac6 0x322623083c6990f 0x322e0fd82410555))))) (q (q (q (q (w 0x32363e8824b0fc1 0x2ae64188ab90ec1 0x4400a800b0f35 0x65c02e8078991f) (w 0x9a41574c91833a 0x1db2649c0070066 0x1d2a64ac74d020a 0x1f8264bc115020a)) (q (w 0x4400c4c99970e 0x323e4148c8e9937 0x4400a800b0df9 0x545a64c9d906e) (w 0x4c00b817e969b 0x328604a8444993f 0x45419b4ca387a2 0x31ae15a8c6a994b))) (q (q (w 0x6d2653c0950ee9 0x6fc1cd4ca98062 0x32b617583389957 0x1502657c4330c01) (w 0x15060cb819300ea 0x122588c4791621 0x2122024c3f3016e 0x110c22083d10802)) (q (w 0x32c64468854816f 0x1dea16ec23305b9 0x139a659c75b037e 0x27c56d4cb5894e) (w 0xa2c14280c4996f 0x32ee10882b09973 0x27ca65ec5170dc5 0x97c5e049f38702)))) (q (q (q (w 0x2c1658281b4997f 0xa245ac4cc182c6 0x142c25f85569987 0x331653e87168aaf) (w 0x331e28c85170dc9 0x2672664c40d0ba1 0x146465e4ccb89b2 0x19243298b82997b)) (q (w 0x33362d186e49707 0xdba667c09f15d5 0x941054cd185f6 0x19c433d860c99a7) (w 0x335e0af88c699ab 0x182a66cc09f036d 0x10842f24cdb883a 0x238e04c88e28bcb))) (q (q (w 0x258a66ec2190561 0x54434c4cdf82c2 0x1ae635c885e99c3 0x188242fc5d50b79) (w 0x71c1cd4ce388d2 0x339e234862299cb 0x15742ac85351761 0x33ae4ba898519d3)) (q (w 0x2a4a676c2c91669 0x1ec1584a938236 0x33c6088869899df 0x2dfa156c2410559) (w 0x250c45f4cf38b56 0x33de0198af699eb 0x1a8267cc42d1309 0x2ec42af4cfb8d86))))))) (q (q (q (q (q (q (w 0x33fe323892699fb 0x2fc680c4a90339 0x340e2ac855b1762 0x15642ad84e11761) (w 0x341e2308c109a0b 0xf1a684c2bf1119 0x342e31088e90862 0x3382686c1fd0665)) (q (w 0x343e3508ce1829a 0xd6a678c10b19e1 0x19343174d118496 0x344e38181e50aca) (w 0x23e04780890d49 0x188268ac6570d21 0x11a42ad4d178bd2 0x111c25f855c9a33))) (q (q (w 0x34762528d0a9a37 0x3ae32280eb0915 0x156c2ac8cf914b5 0xa142e7448b8a4a) (w 0x11845e74cf984f6 0x347e2888994979f 0x348619383230d1d 0x18ca5e4cbc91311)) (q (w 0x2fd45724d238ac6 0xe72692c20f15cb 0x21c2204d2786ee 0x24fe233893e9a53) (w 0x19c433a84990ca9 0x295e52b85e68933 0x34ae2d484670c45 0x1aa420d87110bcd)))) (q (q (q (w 0x1842388cbd90b82 0x280c4434d2d8b3a 0x162c1f0866e9a5f 0x34ce293855a9a63) (w 0x156c4dd8d0b0ab9 0x2544414d0b88d2 0x34de2d683c69a6b 0x301a69cc24b06bd)) (q (w 0x19c67c4d3b8692 0x34f6232889c99f3 0x242a69fc1650369 0x268c3eb4d4188f2) (w 0x27964f282f49a87 0x299a6a2c25516cd 0x1abc0ae4a6784ba 0xe9425e415d8d3e))) (q (q (w 0xac403f4d478742 0x1ec0fd82951a93 0x3544f24d4b856a 0xb141cf49e583b2) (w 0xe1635d83849a9b 0xf4448a46bb8626 0x22c048815c922b 0x317e12f8c5e9a9f)) (q (w 0x354622984510e79 0xaba6a9c4530e71 0x1daa6aac255059a 0x350c3f34d57812a) (w 0x325c08487429a87 0x356e22987309ab3 0xac26aec105166d 0x320a6afc2d1041e))))) (q (q (q (q (w 0x2d32641c1f90022 0x21c39f4b4d9086 0x358e2d686229ac3 0x298e03685c514c5) (w 0x173a4c9c2bf1325 0x14443984d65881a 0x2f6c3c14d678e82 0x35a634c870a97b7)) (q (w 0x13dc27980d70d31 0x35ae049808d0872 0x310a6b6cbfb0ef5 0x15d43374c438726) (w 0x4543eb4d6f8af2 0x35ce0a786da9ae3 0x19fc341841f1451 0x153c20b84f69453))) (q (q (w 0x1cc0cc4d758a1e 0x446258c7a9aef 0x35ee4f98cc69af3 0x326a6becc1f107d) (w 0x5fa64dc00b002a 0x1f426bfc0070012 0x1d40ca4d8182aa 0x35de1c98d769b07)) (q (w 0x361629580f50329 0x65a6c3c0f3027d 0x341a6c4c0f30722 0x2812683cd170bd2) (w 0x59c3cd4a058696 0x28743084d8b82d6 0x1a7c357815a943b 0x1abe1e889a882b7)))) (q (q (q (w 0x2fba6c6c11d0de9 0x132433a4bef840a 0x6c604d81b09b1f 0xe1c5af4d91823e) (w 0x10ac0ca4d938716 0xe4c1c88b509b2b 0x265e0b089969b2f 0x1c026ccc24b15d9)) (q (w 0x366e008800b002a 0x367617684790c65 0x1eac41e880d1161 0x18741448b669b3f) (w 0x2154288881e9b43 0xe5414381949b47 0x4c1d58a749b4b 0x5643524da7875e))) (q (q (w 0x11cc36d415982ae 0x12dc06986aa9b53 0x68427a46ab8976 0x13e26d5c4791522) (w 0x320a203c153080e 0x30526d6c23704f6 0x13243394daf840a 0x1fcc36b87f69b63)) (q (w 0x36d62ce8bee9b67 0x36de3fb824b10a1 0x36e63fd88830f05 0x36ee1d5840d03cd) (w 0x1d0a6dec1cd0ebd 0x1e5a6dfc1c7039a 0x370600a80110016 0x212a6cdc83f1b35)))))) (q (q (q (q (q (w 0x34d44104dc387a2 0x206c6e04dc58fee 0x114c26e871e9b83 0x326a6e3c54d0a9e) (w 0x37c07c4c9b8e6e 0x372e26e87629b93 0x305a6e6c4dd0e99 0x373e2a8854d0a22)) (q (w 0x372a6e8c451107d 0x373e6e78dc70a22 0xdc26e9c4cb0eb5 0x17a41324dd582c6) (w 0x359c5bd8b8c9baf 0x20925bdcdc71b9e 0x5544124d679b72 0xf042744db98ff6))) (q (q (w 0x21644bb885689d3 0x1fec12588549b9f 0x376e13185d09bb3 0x440fc800b1899) (w 0x3776190830e989b 0x21cc4d386790c15 0x2d9a6efc4510b3a 0x11443bf4de18b56)) (q (w 0x287650e860e9bc7 0x2cb259ac2c11669 0x379642b885118a2 0x248a3e5c5630f95) (w 0x1f061e0840b0f82 0x6da6f3c4cb0ebd 0x32e26f4c09702ee 0x17e62fd85f9085a)))) (q (q (q (w 0x1c022fdc1271459 0x122516c6fd123e 0xa2c6574049805a 0x32be1978d588517) (w 0x2e9265cc38f1b2d 0xf0c4324ba58646 0x2cae0198b2a90cb 0x2fe2620c0e51881)) (q (w 0x307c4724bf9876a 0x276629989d891cb 0x28aa539c1f314e5 0x75c4ef4a2b893a) (w 0x1c3e2bb870e93bf 0x1ae25c1c1db1705 0x15dc2f246b98aee 0x295e2bb8a568bcb))) (q (q (w 0x23f253bc94714ed 0xedc43248fd83b2 0x2fe61df8bf890cb 0x2e0a4ecc65713b1) (w 0x307c68e4b838af2 0x1f064d587c09a3b 0x2c724d5c4530881 0x4940ef4d5980ce)) (q (w 0x37944254d97824e 0x127c1e0888e9bcb 0x3564447cb73091a 0x1d7c628895e9bd7) (w 0x37be13d82669bdb 0x35626f8c5d51059 0xb9c4c14d59801e 0x18bc2ed85dd08e6))))) (q (q (q (q (w 0x19242b18bd90c5a 0x24b45f886608bb7 0x275a5f8c52512de 0x19a44154df38a16) (w 0x37de66f879a9beb 0x26ee2ae89bb09cd 0x30a26fcc96708da 0x15626fdc67512ee)) (q (w 0x37e2680c5351a02 0x26142ae4dfd92d6 0x341429085231762 0x15642708a408a43) (w 0x2a441e8881c8a47 0x11545994dff8976 0x380e22389ba9c03 0x2332144c2891865))) (q (q (w 0xc040f04e05841e 0x382626487ec9c0f 0x382e12f8c5716b1 0x30d2545c0051515) (w 0x1d6a6fdc6751bf6 0x30644724e0d89a2 0x1d8c0428ae69833 0x373a707c7830e82)) (q (w 0x13244194dfb9bf6 0x2fa65f48c189c23 0x277a709c56310a9 0x1c421a49df80b2) (w 0x1abe2b186ae80e3 0x20ba70ac4c9191d 0x34d43ba4e178992 0x30ce0ef8c329a6b)))) (q (q (q (w 0x1c0270cc4511665 0x73c5c54e1b90f6 0x387e0e6874c9c3b 0x38860908e1d0371) (w 0x37ea711c87b00fd 0x30947104e258992 0x2a962ce8aa49c43 0x3892713ccdf0e01)) (q (w 0xe346bc4e258cce 0x63c0a24e2986e2 0x38a412c8d789c57 0x38a62e986949af3) (w 0x3302716c4c90c11 0x36fc3a88e2f871e 0x38c67128e2d039a 0x98c12c82f7151d))) (q (q (w 0xdd2719c37106de 0xc040ef4e359616 0x2a3a71bc37106de 0x98c12c82f70606) (w 0xe3c1b8836f1c6e 0x38c47128b690ee2 0x363212cce23038e 0x59c37a4d8d8242)) (q (w 0x71c12c816b02c6 0xddc67242599c46 0x199c1c78e329c63 0xe3c71b4e339c4a) (w 0x38cc38080171c73 0x1c02719c2591c4a 0x38cc71dc16b02ce 0x258c38f425984b2)))))))) (q (q (q (q (q (q (q (w 0x34b43bd4e3396d2 0x7347198e3d88a2 0x1fc15f81cf038e 0x3c409f4e339c46) (w 0x1bd46c681b49c7f 0x2a6471e4d8d8e8e 0x388c0e381cd1b1a 0x38ce03f8e33057e)) (q (w 0x1fc15f81611c79 0x39067198e23038e 0x1bf2552c2bf1549 0x390471e8aa502be) (w 0x388c0e3807f057e 0x23ac39e4aa59c66 0x1fa711c07f19be 0x16242224e339b8a))) (q (q (w 0x36dc2e08095053e 0x2c641fd840d10a2 0x1fc711877f1c66 0x2a9442582591c4a) (w 0x37166e2877e9633 0x2c640b6807f02c2 0x371258cc259154a 0xfec6514dc59532)) (q (w 0x13242a6850b0a0a 0x1c046e28a990efe 0x57c604877e9b8b 0x2c643808dc50296) (w 0x2a94425825900fe 0x1dfc6128e2684b3 0x9640e781c70e7a 0x331424c4259954a)))) (q (q (q (w 0x2c661308cc8954b 0x140a662c4c9123d 0x71c3bd4cc98a62 0x1b04711ccc51b8b) (w 0x36360e68d8c9c67 0x388a719ce33038e 0x38b412c8e331532 0x38f60b08e229c67)) (q (w 0x38f46628c250df9 0x1bd2719ce2d1c66 0x39060b38e3d838e 0x388e7168e331c45) (w 0x6ec07d8e170f7d 0x38ce42585430142 0x27c6a88e170aa1 0x38cc38081250376))) (q (q (w 0x38ce71182590a86 0x38cc0b0815f0e01 0xad45fa4e339c46 0x35e41bb820f073a) (w 0x1b926bcc25d06e2 0x7c08686a71996 0x19d41bd89829c87 0xe7a52eca5d1586)) (q (w 0xb446cd40b18162 0x6546bb80c501e6 0x1d7c058873d00de 0x142c286844714ba) (w 0x20343d5854d0aa2 0x22146ba84c900f6 0x35e43fb882102aa 0x1bec28e4d79907e))))) (q (q (q (q (w 0x15342a8841d1996 0x385c275883d101a 0x212c33b85431af2 0x38c471b4d798efe) (w 0x388c38080170efe 0x391e71881969c8b 0x143452e875f01e2 0x142c40687ab1042)) (q (w 0x39262a68551083a 0x140c725c46f095d 0x15342858e491c9b 0x39143fb87010992) (w 0x212c12c8e251af2 0x35e67118e330efe 0xddc6184e2582d6 0xad4166839d0022))) (q (q (w 0x1cf406180c50086 0x111c52e80b10ebe 0x15342a8850b0a1a 0x132441f880d0f56) (w 0x20843fb8d75110a 0x18c02e814b0efe 0x212c12c8e2502da 0x22166bc8e231c66)) (q (w 0x20343d5808b1c85 0x20846ba81a9107a 0x20842a6850d0356 0x385c0a58e330efe) (w 0x5a47118d790a86 0x35e471188850e02 0x71c710877e910b 0x96471188851b7a)))) (q (q (q (w 0x7640ed863284b3 0x297604c8ada910b 0x2f22618c4791a45 0x348e12c8bc98992) (w 0x30fe5488c3f0975 0x29ca4f5c9eb078d 0x35e66eb892104fa 0xaaa710ca130dfd)) (q (w 0x2c1a711c2d3041e 0x9f46eb45ed8bda 0x3c58e4b079242 0x251c5c78e3700da) (w 0x2aae5558e3680db 0x38962a6850b0105 0x307c345c68b19e9 0x38ce44987f899eb))) (q (q (w 0xfe2570c32115c1 0x2092023c5ad008e 0x73438f4e4392ee 0x4844b18e45839e) (w 0x393e559877c9c93 0x1dcc3bd8a130f01 0x1f140774e51838e 0x13247284e538602)) (q (w 0x6d47248d8c9ca3 0x39446c6c19f1532 0x38843cb4e499a46 0x57c0b084c90dfa) (w 0x5ac7204e219c92 0x348c7108e509c83 0x5946c64e218cce 0x81c52985909b1b)))))) (q (q (q (q (q (w 0x13241e884b70d56 0x71c3b2876f009a 0xcbc71e81c70f02 0x1fc6e28dbf025a) (w 0x1aae6918e211b1a 0x2ef41e388e91409 0x120c0e387791b26 0x38dc07787c1070e)) (q (w 0x22241808e531c72 0x3c00b89170a86 0x36346df80f1023a 0x1c3c1368264940b) (w 0x1df428b85190ba6 0x167c2ed8a7b0d02 0x24243c1866f06fa 0x1fc3b2876f0c06))) (q (q (w 0x1df22edc4c90eda 0x1e042988d790f96 0x28140e387810bb6 0x371412c89170d56) (w 0x199c6918e211b1a 0x5b40b48e3c8bb7 0x38846c685db0d57 0x158c57645db9a46)) (q (w 0x28160e387788f97 0x361406280451911 0x2974037809900be 0x36c202fc2d50026) (w 0x1e046648a539212 0x348c7108d8d038e 0x38846c68dc51c96 0x3ba644c4c91a46)))) (q (q (q (w 0x3c46448487060a 0x96402f8e3d023a 0x150c4448dbf0bb6 0x348c7108d8d140a) (w 0x348c7108d8d0d56 0x176e23e8da8860b 0x33b2355c323068d 0x17bc4e64c898b3a)) (q (w 0xc042f045ef8776 0x3c0be8b1c9a47 0x36162928600963b 0x109e1e084271245) (w 0x1e8638e857d0f41 0x36362be857f0c35 0x18326d4c34306e9 0xb241cf4e21857e))) (q (q (w 0x392617283329c73 0x39461e08481181d 0x394e39e81c90ebd 0x30ce0f181e91865) (w 0x1cea500c2c91401 0x33b43f14e5599da 0x39662ea85be9caf 0x396e48c891d036d)) (q (w 0x27e272ec5e91821 0x1ec43be49f9874e 0x55427a4e5f8ee6 0x398e0e3882c9cc3) (w 0x1cea732c1cf0e61 0x71c3b94e67839e 0x39ae731877c9cd3 0x2822736c1cd0eb9))))) (q (q (q (q (w 0x399c4164e6f914e 0x1d540e487329ccf 0x7343cd4e459c8a 0x305c69487409ce3) (w 0x39ce102829e9a53 0x20b273ace69102d 0x11942ae4e779566 0x39e6100833688cb)) (q (w 0x1dfa73dccdf0e25 0x2acc39d4ba39746 0x37c66f8882e9cfb 0x208273fc0870031) (w 0x10044c04e8188a2 0x34d669a88169303 0x20b2741c2b5183d 0x25c0614e6d9cda))) (q (q (w 0x3a1e16a8d2a9d0b 0xe62744c5e91285 0x26471e4e8b857e 0x3a3e4d4877a9d1b) (w 0x15342a584511b79 0xbf412a87a49d23 0x272622989c89d27 0x2a5a6f0c1ed1bc1)) (q (w 0x114c2a74a9794ce 0xdc4749836e9d2b 0x2b6610e8ad89d27 0x5ac0b381df1431) (w 0xb5c16c8b509d2f 0x3a6e44589bc9d33 0xdca74ec2d31975 0x2ff42d84e9f8482)))) (q (q (q (w 0x3a8e0b381e29d43 0xdb2752ccdf0e8d 0x2a5c445816703be 0x5ac7514a9794ce) (w 0x37c66f888329d47 0x2d62753c25d03bd 0x2d661cd82b506ee 0x3aa642582050fc5)) (q (w 0x1c325accb59073d 0x71c3b546dd8dba 0x2f343be4eab8fb2 0x29b40348c60979b) (w 0x78401882b280d3 0x2512536c301067e 0xabc03f49458062 0x3ab603d808718c3))) (q (q (w 0x3abe64b8caf0ed5 0x3ac63bd89d10fbd 0x3ace15780330441 0xabe1558cf7055d) (w 0x1b9267bcb331039 0x157226ac4d509b6 0x25422144db9a3a 0x1c62fb80709d6b)) (q (w 0x3ade224850f0a9d 0x317275cca1b0339 0x35c36d4c5d82de 0x10642204ebb8926) (w 0x2be62fa8af89d7b 0x3f409880cd0351 0x6d40af86fe819b 0x3b064cb8c0d1d7f))))))) (q (q (q (q (q (q (w 0x1a940f283790731 0x7f410182430492 0x50214ec29d0536 0x25c37f4ec391d2) (w 0x3b0439f4ec58136 0x1e040e68761039e 0x337c37f4ec7838e 0x3b1c764c11b023e)) (q (w 0x73c3c087610e7e 0x152a763c1c7039a 0x46c37f4ecb8992 0x2540d74ecd823e) (w 0x3b4621581489d9f 0x30a769c1910191 0x2fc0ce41898312 0x11043c3829a817f))) (q (q (w 0xb0639f82c11ac2 0x20c23c3c175156d 0x1e1255bcec70a76 0xb843c34ed586fa) (w 0x1f944a9833510a6 0x6d45b480fb1d9a 0x210476a87f902c6 0x216c28587af1022)) (q (w 0x2adc1ee81c30f02 0x28245fc88570592 0x3b1c41888131086 0x210c504889d088e) (w 0x1cfc76388311026 0x3b067648ec0956f 0x20c4409884319d5 0x2ade55b8ec99d8e)))) (q (q (q (w 0x32276bc2b50731 0x28fa76cc1950276 0x1cfc0e18781085e 0x204c42189851d92) (w 0x3b1c4188ab70ab2 0x2adc76388310ab6 0x221c1608852947f 0x117421688571ac2)) (q (w 0x156c2ac8447130a 0x3b1c41888131086 0xaf40b187f9156e 0x58437f8b550f9a) (w 0x70c3c08a3f02be 0xd7a160cec90e7e 0x1bfc01b82a90482 0x336407187f90296))) (q (q (w 0x1e0404f8c2f199e 0x1d840e4873f037e 0xaa61cb82b50582 0x1f3415f8d0b10ad) (w 0x204c42182b50552 0x72439f8ec71062 0xa6a154c2c10ec2 0x1ec76280e51d3e)) (q (w 0x1fe40b18aeb167e 0x1cfc1cc888d06ee 0x1d840df87810392 0xddc7144a3f8582) (w 0x2ec425383990c1e 0x156c2ac8857088e 0x28fc42d853b1a32 0x3b1c41888131086))))) (q (q (q (q (w 0xb043b081c90e7e 0x14ec1c88d02947f 0x2adc446885a956f 0x2ecc5ba82d1169a) (w 0x38c3fc86ff006e 0x27c6178ccf19b2 0x210c1548a3f00fe 0x1e040e4873f1026)) (q (w 0x20c41608761037e 0x1bc74242a99d8e 0x28242a983f70552 0x1e040e4873f19d2) (w 0x20c41608761037e 0x154e42188131d8e 0x28fe03781610329 0x156c5d884a90552))) (q (q (w 0x1e0439f8ce90aa6 0xb043b081bf0392 0x204c4218ec71062 0xb0612f89328553) (w 0x157a2a9c24b06c1 0xd0c3c34ab7930a 0x340e2b78b9b11a2 0x358618080e306e9)) (q (w 0x38a60bd80e716e5 0x312c1558cf90565 0x4267cc25d067e 0x3a1612e89311266) (w 0x13d274fc64912bd 0x16ac4f54ec588f2 0xeec1e0845d10ca 0x27ae69b8a0c90cb)))) (q (q (q (w 0x1a42763c47909f1 0xa1c0644ec98646 0x35a42f34edb8506 0x440058c389ad3) (w 0x30e675982aa8023 0x1fa759c2ed0fed 0x1c2c2f34edd8566 0x93c1238d689dbf)) (q (w 0x19142b78ba09ad3 0x9e4139835e9743 0x3b8e29288b69dc3 0x156a29bc53710d9) (w 0x6fc6ae4ee59762 0x3ba629d85589dcf 0x1fa232c4651535 0x142c5594eeb90ee))) (q (q (w 0x229e4538a9a9ddb 0x2a6e2f985e9181d 0x62488c91100fd 0x1102777c013002e) (w 0x12f2778c555088e 0x52c0d44ef388f2 0x17a44408bc29deb 0x17242118c109def)) (q (w 0x2d6e1678b5a9df3 0x274277dca9b0d19 0x97c5ac4efd85c2 0xf3e1e7858a96b3) (w 0x35ca77fc1bf12e5 0x145428984f9080e 0x1d9c3d883d30796 0x15cc31644078802)))))) (q (q (q (q (q (w 0x76c2e04d738af2 0xe842034f0183ae 0x3c0423c87671ae6 0x10f425e44078802) (w 0x31526b9c4f9035e 0x245a62acc5f05fa 0xf40634f018b2e 0x136c68c4f03813a)) (q (w 0xddc1cc4f0588d2 0x360e29c8d829e0f 0x3c265fc8a090a45 0xfe01f81231149) (w 0x502452c3270699 0x2d46ca4f0b8062 0x3c362d586229b2b 0x118603a84610191))) (q (q (w 0x3c3e1bb850b032d 0xf6a788c0f10329 0x175434043db806a 0x3c566a583369e27) (w 0xc3278bc2bf1671 0x34f44594f1981da 0x21c59c4f1b9a0a 0x3c7e17083329e3b)) (q (w 0x1a8a790c0d10d45 0x3abc19a4f238626 0x3c9e32386d69e4b 0x262e1c4898b0d1d) (w 0xf6a383c2290e0d 0x3c34158859907d6 0x2d9a1edc5ab0426 0x18821f5c61d1986)))) (q (q (q (w 0x10042df4cc394aa 0xdbc4d9836c9e53 0x3cae288854e9367 0x2d3a1f5cd4507d5) (w 0x1eb26a2c38b070e 0x1f5c3f08f2d88f2 0x1df479687809e5f 0x247c3ef4f318ee6)) (q (w 0x113c22586e49e67 0x19942b885989e6b 0x18645fe83f09e6f 0x24cc1104f398b32) (w 0x121c5b94f3b8566 0x3cfe1648a709e7b 0x142c7a0c37d14f5 0x6527a1c53b0fce))) (q (q (w 0x3d1657d855b085e 0x19943ef8be30f7d 0x3d147a187e51e8f 0x1e2c07d85ff01b6) (w 0x1b0466c81b50146 0x1f927a1c7d1036e 0x3ec7a3cf4718d2 0x2d543eb81b90e96)) (q (w 0x3d0c55681650146 0x1f5c7a3874a9e87 0x6d460280fb0bfe 0x1f747a181630d82) (w 0x31a43a54f438faa 0x3d2604f869a9e8f 0x1f647a48b8d0e51 0x228c34d4b8d9e86))))) (q (q (q (q (w 0x228e3a58b5716aa 0x3d0c3ec828f0396 0x2e3426e88a29e97 0xa3c7a487291e96) (w 0x6d2451cf430fb2 0x17fc0da4b8d955a 0x2d5455686c11e93 0x6d40518aac9e97)) (q (w 0x3d1c7a6c0fb0372 0x228e45187d71e96 0x230433287bf0fbd 0x3d347a188a30fca) (w 0x11405d8eb89147 0x9d418b88fe8177 0x3340988227003a 0x3360d68133073e))) (q (q (w 0x19fa113c37d0d09 0x118c4aa48ff8c92 0x3d0e4bc84b69d73 0x16462b482070b21) (w 0x83c7a3c3871b35 0xd041ba4f4b8716 0x8644078aaa9e9b 0x3d2e10c8e3b1e96)) (q (w 0x1cf455581c31a4d 0x26403182b50efe 0x203c15982ab11a2 0x234612e80071e96) (w 0xaac5b882831b35 0x2d8c1a34aab8646 0xd8c5478de496c7 0x233617088cd0556)))) (q (q (q (w 0x2d1a5b0cb611bc9 0x174403d8f4f87f6 0x212c5b0887704be 0x70c1ce4f51922e) (w 0xacc0518f538efe 0x1cf47a8837706c6 0x7b446682b505a2 0x172c5b048cd85c2)) (q (w 0x9541558283050a 0x19a448b88cd1b36 0xbdc1708f4b0cce 0xa1646883010e02) (w 0xa141a38aab16c5 0xe3c6f648cd9e96 0x199c1918d9b0696 0x233412a8f4b068e))) (q (q (w 0xd2c6cd48d1850a 0x2e945474aab8692 0x1d7c2688dcf16c3 0x97c12a88d11556) (w 0x199c1428347119a 0x3341cd42859e96 0x6b40d4804f019b 0x1eac406877f037e)) (q (w 0x6fc0d6480d907a 0x25140318700919b 0x38ea468c2850566 0x35841ba88d10432) (w 0x3d4c39e48d1850a 0x29b404c82b50142 0x234419f82b30556 0x2346142880f06ee)))))))))) (q (q (q (q (q (q (w 0xa14468834306d9 0x20bc675873c91a3 0x6fc0e381c30ebe 0xd1415882b5073a) (w 0xddc3bf883f101e 0x203c468825d1b2e 0x23343af4945850a 0x1ec0188701023a)) (q (w 0x365c3bf80fb128a 0x2344142880f04ba 0x1d7c268880c919b 0xdbc07187010246) (w 0x9746cb80fb0686 0x23444668285101e 0x12ec6b88772850b 0xaa45404343952a))) (q (q (w 0x1fda406c7e50f02 0x1ae2466c82102aa 0x98c3dd48d18842 0x198c28147878f0e) (w 0x18de31c863706de 0x236231cc6490c5d 0x17d447247bb896a 0xbb41b0494583da)) (q (w 0x2aae15f829894db 0x28521ebc3d70b31 0x124423f4b6385a6 0x7926b0c4bb097a) (w 0xde43504e3b86f2 0xcd40d38cf106ba 0x108c4d84f4b91fa 0x5ec3e28b729363)))) (q (q (q (w 0x40c43547c5801e 0x10602081449ea3 0x51668b8237112d 0x37527a9c53b0ab5) (w 0x30d43084f55871e 0x50c1fb89569eaf 0x138c53c4957827e 0x1ff47174f5989c2)) (q (w 0x27c61c789f09eb7 0x3d76734853b102d 0x3472535c3fb14d5 0xb3c3d24d1d8856) (w 0xbdc71182ab1ebf 0x2d965b2877e9ec3 0x36fc3aa81bf0ee9 0x2386470882a9ec7))) (q (q (w 0x304e2a68c130971 0x18327b2c2bf12a5 0x3d9e3bf87831746 0x207a7b4c3d11de5) (w 0x3dae4118b2d965a 0x3db64178df11c41 0x3daa6f3cde7105d 0x1dd27b5c63108f2)) (q (w 0x28144144f6f97b6 0x354459d882e940b 0x1dec46f862e9677 0x11542214d518f02) (w 0x3dce04287289ee3 0x2d3a7bac1090975 0x32d43484b4f9a4a 0x3dde1b38c709a4b))))) (q (q (q (q (w 0x274a1edc2d307b5 0x34dc5be49d383e6 0xf1c4748bc696fb 0xe361c68b4c9a6f) (w 0x15427bcc4c90a99 0x49c0dd4f7b8992 0xd1a7bec1790146 0x85609182150696)) (q (w 0x129e2ac84a713c5 0x1bca4f1cc410375 0x96c5a046f3871e 0x27661e089d89683) (w 0x17ba296c52d10d9 0x10c421345ef8786 0x21b60078e28884f 0x3012620c00f1a45))) (q (q (w 0x3c79e4d23928e 0x347660f8d1c9c53 0x2f0a4adcd8d12b5 0x26443e048c5918a) (w 0x27ae0f889ea8f83 0x42432c3c310c9 0x15d4383401183f2 0x1b60ba806c8e0f)) (q (w 0x3aea023c3bd008d 0x5d47424bc3874a 0x176e1d285da9d0b 0x35a23c3c00f0f0d) (w 0xedc2f74d6983ae 0x3aee0e189988bdf 0x3562432c3b710c9 0x119c023417d82fa)))) (q (q (q (w 0x35660508e84808f 0x191202fc16d00bd 0x21454046378c6e 0x2e841d786449d0b) (w 0x2e8607d84b88c8b 0x1c1a6d8cdb10ee9 0xad46774f3d856e 0x26be1fd89ae99df)) (q (w 0x18927bfc28111c9 0x199c2134f818b5a 0x2a0c03544278bfa 0x22ec520845d093a) (w 0x2362035ca9f1172 0x2dc67b45fd9a96 0x326c0428b5e99ef 0x1dec5ae88d89f07))) (q (q (w 0x185c77c4f858efe 0x3e266a087729f0f 0x1cc44108e011039 0x3e36043873c9f17) (w 0x235a7c7c2bd0e65 0x1fb246bc6311ed6 0x2b843d24e1f9c3e 0x3e463008c109ed7)) (q (w 0x3be43108dad0c35 0x1f5a2f5cb2f0bd6 0x1d8a6d6c7530206 0x672482c833120a) (w 0x65a02ec17f00ba 0xe3c54b4da59b4a 0x1eb60aa87ac952f 0x29277cc2571871)))))) (q (q (q (q (q (w 0x2092052c009001e 0x3dbc7274bf397e6 0x37c47944f938ee6 0x3a527cac817105a) (w 0x21a433841c5838a 0x1b5c3bd4f97905e 0x17ae2f58e5c9f33 0x3e6e3bf82c90e41)) (q (w 0x2f527cec0950efd 0x1740cb4bd58cb2 0x3e7e4c1870680bb 0x14227afc2d31ebd) (w 0x318a590c5051642 0xa8479c4c638c4e 0x4543bd4f398b8e 0x4243ad4fa18fbe))) (q (q (w 0x3e8e25784b90fbe 0x11127d2c46f0971 0xf447d04fa780f6 0xe727d4c4b9096e) (w 0x11346634fab90ba 0x2d7a663c54d0aa2 0x30127d6c2cd05a2 0x12b46e44faf82de)) (q (w 0x2eaa256c19706de 0x14ec50884ad02ce 0x12b67d6838f1ec6 0x37c1b18b71027d) (w 0x11e472f4dc981ca 0x1e0428585310ee6 0x240788a9715e6 0x3ec63b8838f18a6)))) (q (q (q (w 0x12b62568fad1756 0x151453e8ccd0ce9 0x19444a783990a32 0x1dbc3be8f130ca6) (w 0x33363bf87770eca 0x2ea4666887f0555 0x7b4147822d0476 0x2aba7d9c78306a2)) (q (w 0x2745d58e411b92 0x37267d68043124a 0x1efc3bd8f0d1999 0x52407d84bf1b2a) (w 0x1dc43bc8fb31c7e 0x59c3ba80430f06 0x247c3bf4ccd81e2 0x12fc10983eb0ef6))) (q (q (w 0x33340a482b117fa 0x10c3b88bab01e2 0x1dd41bb8fb31b92 0x254a1f5cfad095a) (w 0xe5c310877f1bc6 0x1df43ba8783199a 0x2d404e80990dea 0x3c40cb81930852)) (q (w 0x27404c8e410dea 0x1dc4629877503da 0x8b476881968853 0x2eac158816701e2) (w 0x10c06387710ef2 0x12b41f584291f5a 0x1de467543eb9f5a 0xfae1f584298ee2))))) (q (q (q (w 0xb84256cf250ed5 0x59c007836f1c6e 0x2eac5fec0090ee2 0x2aba5d5cfad07d6) (w 0x1dac74b81fb1e3e 0x21fc702809d0556 0xd443b8828f124a 0x1dac7578336924b)) (q (w 0x33366c981fb041e 0x16f26e4ce9f17f5 0x37243c14e379706 0x3b46210851a9b93) (w 0x16f457684df09ae 0x1e0446f897714f6 0x137e3be87770ede 0x3c7e75784d10f7d))) (w 0x9043a184df0cce 0x9bf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(31,824251650810216583),(32,65289410679054060817121415),(35,596752388456989396940082192529),(36,114910240563337),(46,66498963705999737104793746),(47,72846193333463555261997195),(48,111611974123661),(52,1094478076094898315),(53,9335137992517053276377),(54,599229174639565999459586367622),(56,72845898136035275971076235),(63,1425454),(65,139102985584672),(71,122406174417886809864421391),(82,86871284777103),(83,648596970684858415),(88,44532368547855),(91,1053968762749452302),(93,5132014189021625774966494958067849),(95,8117508748120295637137),(102,2028458857760611815693733190615050),(116,103366643761299),(117,9003105606939358675099),(162,1139543212648169641),(172,122407096840672632358789126),(173,163425615864568328255403278342),(174,222849156487367540645478612998),(185,120408805466259),(190,1089991518897430667),(196,8154397714523997978760),(216,716157013214765191),(226,53332488216593),(233,80273610948643),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,2089335797133173826439968242941962),(261,10847144907794660253702),(262,10847144912192706764806),(266,824256599686324359),(271,819750800968704134),(272,1035927981128999046),(275,68726725247035),(296,163425616307353245215308726278),(297,10994736881380184383498),(300,1080990366688133217),(306,8707921672960638042284),(307,1053937981860438154),(308,1053944578930204810),(309,1053944579064422538),(322,1080966727188471920),(324,76171182140359338062487722),(325,138554573168781),(334,2028404386284037909953523109478414),(340,16241279009),(342,792729752825872427),(343,8597218666330316988586),(349,62129655111721),(352,1058448728514699406),(366,1080965627274182828),(377,11289668611578937106450),(378,11289920815357093109778),(386,126456119214177),(388,1026942225773822146),(389,1089973376620331187),(390,1089971177462849682),(391,1089973376486105234),(405,563013182924087388),(417,8043600158138682769478),(450,307039355139028688265558687778),(454,76473487166040116714340466),(473,14794739153262386675778),(487,57181517660233),(491,8560329705973458714759),(492,15436677319),(493,1085494518957334697),(501,3793256307193745425466903392165918),(504,131957033410728),(515,563013182521303071),(516,12175328519691929477130),(519,119860459298954),(520,128656552321162),(521,128657491845258),(530,1062978719844114637),(531,8855504637149830373548),(532,1013396787845799966),(533,1026942225639678146),(560,1085480221950484616),(562,9335079445721628819601),(575,12470512453668838203410),(580,133055538430163),(581,76473487341701395520176281),(582,133055135768722),(588,1675407238754009140),(595,9039994592586930815195),(597,1139543762403811501),(598,819742003800981534),(599,6912933970),(618,123314123386405014953541657),(621,8892344074954157342896),(623,4746507270506104727240517119082526),(626,128108138799316),(628,1008925627301560472),(637,792729753027223687),(653,247617025508246573941046968386),(654,307039356319764441765379637314),(656,8412728727937257513105),(657,8892357587952868016281),(660,1139544312226996437),(662,1139543762806726861),(667,1139543762806776013),(672,623989487689465360405738193041),(681,481917599077490714),(683,123709017530457),(690,194620672491619),(691,194621209362531),(692,194621209395299),(693,76171292834334579537576138),(694,73753109108662251763974322),(695,1859767),(696,16242262243),(712,106994141370981677787373575),(723,13282160193960348811304),(727,128108541313192),(728,131957033337000),(730,37783212025555049519997010),(737,30238717501466),(749,284756435243629658348332335110),(752,76473192009122789901680778),(753,13429734148749316948012),(754,307042076882487431396084695084),(755,13429788193594314162220),(757,76473450479740095230066868),(758,1085496718249025709),(759,1139544861915750605),(760,1139539913509036205),(764,9298240007368015487118),(765,100615985438855),(766,508963387439718415),(767,716156463526002742),(768,1135039063399170220),(772,62128917250080),(794,58830785044560),(795,73450582456313818746601626),(796,68727195058226),(797,9335115471769533120691),(802,1099011915446370482),(810,13724936101522781667380),(814,68727060521001),(815,1103514965451964596),(816,134706416484532),(817,16443482301),(836,8892357587952331268290),(837,626470506071744914045481230512),(844,14351864145614343323654),(845,14698143886),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,2312442300355490579888528234397714),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,6973693518111768363158),(855,63229502775399),(857,3318049),(858,3350817),(859,14499591230488700059682),(860,277331515939561726010775109666),(861,307039355139028687715802873890),(862,14499591248083033849922),(863,3187043),(864,96217939001483),(865,3186983),(867,3186987),(869,2271877479334687806636249575604240),(871,3186995),(874,3350835),(875,7785554023),(876,80273610948709),(877,2028448957264014187361744988487686),(878,2990435),(879,14647165200672710262850),(880,3318091),(881,14942313105852063088706),(882,15052993570294320398402),(884,3318099),(888,3187027),(889,139102919286962),(890,711649014735487006),(893,6241845333),(894,1035908187906162790),(895,1089951383434608754),(896,1080944184179867760),(899,277330306866150144393750085666),(903,277331515939597768003812868140),(904,1382798666589732142444542366306068702817484834),(905,1053922586415644778),(908,125903880405126),(909,15705358563),(910,9298244509318241714380),(914,1824012830639751234),(915,12470512453669106647110),(931,684627416971264024),(947,409872651034083359),(948,132506990739537),(962,309519165665512367493443190818),(963,73148682898672905106964619),(965,819735405792378934),(967,837749804301860922),(969,222109000089699),(971,981864992377716826),(973,1008886590141939808),(975,114906146594907),(976,76171219020333936612573384),(978,1026919683100868776),(980,15101198429),(982,481935193411117087),(984,58830046847058),(986,1135006073687965820),(988,1085495067505197165),(989,508963388714696727),(990,2028466290842526529400892819693586),(991,6912933910),(992,1090000317608321229),(993,63229099999323),(994,1053962721878720659),(995,76171182131347189529133243),(996,68727060889677),(997,517972787932651562),(999,1139543212648308937),(1030,1089971175985922062),(1059,9298248983227028275317),(1070,131953073455153),(1071,563012083009732650),(1072,6980165699),(1073,6980165667),(1074,9335137998014946844841),(1075,247615514018863101735990476818),(1076,1035951067181686880),(1077,409860003831472150),(1078,1053962721878532243),(1079,8264979067335235330075),(1080,53332220182559),(1081,63779258556504),(1082,1026940026280878283),(1083,1058448728514674830),(1084,463901001410535466),(1085,7583686688),(1086,10671513742),(1087,8670739917045080899614),(1088,15839617219),(1089,409860003831472142),(1090,7718191139),(1091,481917598943272974),(1092,123155906691105),(1093,8965991420966902775942),(1094,8389091376),(1095,8929278094395086880906),(1096,139104596893867),(1097,8389091360),(1098,68725986779167),(1099,1139543212648366288),(1100,8412728728488691384474),(1101,1139543212648317130),(1102,123709018415257),(1103,139100771729562),(1104,76168193357941247314985006),(1105,100067303481398),(1106,134702591033512),(1107,9335137994166656237762),(1108,6913007698),(1109,85221144477754),(1110,1134987379708313724),(1111,837756952268292154),(1112,2028448957264014187371642338213922),(1113,9335079445721964413122),(1114,17594266632209),(1115,8929278094949205311692),(1116,14765744323),(1117,16980418780),(1118,819742004003135622),(1119,9335079443522806939842),(1120,123157516853302),(1121,14315123807345938333762),(1122,1139540461520175292),(1123,87421510426771),(1124,102815008759955),(1125,842260551895662682),(1126,8855419042361449373723),(1127,788217356300238987),(1128,277331515939638287204440408098),(1129,500184299868763656465291255862),(1130,1035947768780996691),(1131,73148646198859329988091954),(1132,62129319755814),(1133,282281462117732075598034518050),(1134,8633787858466026315806),(1135,8929278060856559296542),(1136,8634112177563386011744),(1137,842269899086766219),(1138,1085497268004847784),(1139,15369765081),(1140,132505715417264),(1141,3154378769),(1142,76171219020309195453202601),(1143,12416630957),(1144,94018915745931),(1145,120410617757855),(1146,14698438815),(1147,8929287095548503801968),(1148,1135037413930401964),(1149,102816753819802),(1150,2028404386284037923462673126735878),(1151,68727195140188),(1152,2170465435547780508135207559380998),(1153,7718240341),(1154,1135030261601239156),(1155,481917598876090382),(1156,1134993975368638494),(1157,68727194927154),(1158,8633913992245169733770),(1159,1548320),(1160,8486322022507198136366),(1161,990912328639144095),(1162,56631425949743),(1163,16242229475),(1164,129207784136843),(1165,8892393616199057277072),(1166,129207784038539),(1167,7584145496),(1168,1139543212648317098),(1169,1089992070801293514),(1170,581888342240237849916394840094),(1171,1139544862318485724),(1172,128657558593683),(1173,626470808524592267935048097930),(1174,134706416525492),(1175,139104060407989),(1176,842269349196808334),(1177,96218677321870),(1178,247615514018863101733507317766),(1179,8633913992245169840270),(1180,517946946456313882),(1181,134706416476306),(1182,788222854663643278),(1183,1085497268072161425),(1184,986391134678106271),(1185,132506990485680),(1186,1139543212312363181),(1187,14698438810),(1188,222108463186019),(1189,128100017651782),(1190,1040455772025438313),(1191,563012083009683516),(1192,131951059410991),(1193,563012083009585200),(1194,8412728729038447247554),(1195,564567458592812495182448738452),(1196,1080963428250878096),(1197,1085497268005109960),(1198,9039931536143424225474),(1199,950297),(1200,1058442130840871051),(1201,87421510361227),(1202,16980385993),(1203,15101173912),(1204,1094477526070542490),(1205,15101296841),(1206,139104060383445),(1207,1139544861244612796),(1208,120410617782426),(1209,17594266632217),(1210,15101173905),(1211,8389550168),(1212,247615513981974117185715519494),(1213,986391685037965471),(1214,34760565358550211042435099),(1215,8670992143371883397274),(1216,563012083009732699),(1217,259998541189180248672323338274),(1218,8412728726838417309849),(1219,132502963167313),(1220,132505110511648),(1221,1139540460647653546),(1222,1090000317541212365),(1223,8389550177),(1224,1139539913509396685),(1225,62129655521327),(1226,62128917282848),(1227,87421241925771),(1228,17594266599441),(1229,62129655578721),(1230,53332220125216),(1231,121502545149984),(1232,120960977617043),(1233,563003285842886688),(1234,48383209693215),(1235,62128917282904),(1236,62129319985222),(1237,53331280142350),(1238,819738705199775887),(1239,14027415622),(1240,923349533773119624),(1241,8633923006042299809964),(1242,15101263953),(1243,62129319977034),(1244,10671472663),(1245,123709018407064),(1246,8633918497494601515146),(1247,414381198463688735),(1248,15101296721),(1249,15101296729),(1250,20605326109425830526890306145717125186),(1251,10671570967),(1252,53331280257041),(1253,3691397145),(1254,76473561164708137047490754),(1255,986403780672577675),(1256,3691397151),(1257,9335142475223409205418),(1258,8929070911221921120426),(1259,123709823844433),(1260,9335147007963584798933),(1261,1139544312227045589),(1262,5906186247),(1263,247610677356250354299502420008),(1264,13623754822),(1265,6936818032266620067982),(1266,282270278373146871828672757766),(1267,9335151511563212128465),(1268,139103993299117),(1269,626470506330017341628304867497),(1270,98416962257043),(1271,9335151511563212128460),(1272,139100771729567),(1273,15089999657227509891106),(1274,247613398103512853256054390794),(1275,8117522242974715674764),(1276,32040297801453765893636102),(1277,1053937981860438159),(1278,123616539322239865447612450),(1279,12507189738243388162054),(1280,7584186385),(1281,10671538191),(1282,125909115060257),(1283,63225878470681),(1284,1026944424931295426),(1285,797232803033186448),(1286,626470506330048875623198916802),(1287,129207784521837),(1288,139104597278907),(1289,63228831555672),(1290,1040428282691272873),(1291,10670497807),(1292,7158129430352400441490),(1293,1139536064882999490),(1294,309519165075162510639734587426),(1295,139102985822240),(1296,139104597278752),(1297,247615514018863101183751503878),(1298,30226503176130749656219666),(1299,5503180825),(1300,20771540470983943131799324541116284994),(1301,1080987619922960528),(1302,8855473063568490938456),(1303,990912328102273183),(1304,10670530583),(1305,120960977551387),(1306,120960976511003),(1307,8929066404872709161106),(1308,1139543212648267957),(1309,1139543762471190740),(1310,103366642786331),(1311,990879339129217163),(1312,8892357587952868163778),(1313,1777780),(1314,14563647603),(1315,139104597278893),(1316,901257829432717505183217172523),(1317,1094504467595583690),(1318,87421240958991),(1319,130306826453197),(1320,1139543212648243401),(1321,1134993975234273310),(1322,1450016),(1323,307042983687456028022492430370),(1324,58830449516621),(1325,1139543762471190745),(1326,1085463728873414795),(1327,1085497267132694729),(1328,63779392733275),(1329,15906463915),(1330,6241755206),(1331,103366643802251),(1332,129205234262155),(1333,120402764980251),(1334,517946396431958042),(1335,792728651904958600),(1336,68723436552224),(1337,1139543762806472877),(1338,8670987639222433071242),(1339,1026941125121343642),(1340,626470808561485763231843156162),(1341,68727195009084),(1342,15089945614031377539106),(1343,56631425949737),(1344,30238717501454),(1345,76473450479740094625972418),(1346,409860005374984223),(1347,1094477525197996179),(1348,8117553796212002873523),(1349,1338782651207984607975840436797446),(1350,133605428519059),(1351,76473487395749536770457772),(1352,63228026224662),(1353,87421443268750),(1354,63228026224710),(1355,9335146982671662833798),(1356,100615985512595),(1357,9335137999114123043026),(1358,1139544312226742453),(1359,139103322202320),(1360,139103322202328),(1361,100615985504398),(1362,307043588298065915105138581538),(1363,309520375071023889232731373602),(1364,57128644878783260614418486),(1365,62125561430054),(1366,819742553758810166),(1367,1058448728716075162),(1368,873792346357121158),(1369,58830046847002),(1370,563012081197621296),(1371,68917073743773313179074713),(1372,8929233021562488848416),(1373,123615100291544634567647238),(1374,8389042208),(1375,14315123789751940145186),(1376,122407096840658888262115334),(1377,3959857184),(1378,14905419600110645796898),(1379,986403780672577695),(1380,851283146058317978),(1381,102816485294234),(1382,819754099772031030),(1383,68727195058258),(1384,819734303528853558),(1385,120409141239978),(1386,1049465718582927530),(1387,139104060407995),(1388,1040428282691068039),(1389,1085463728873414798),(1390,1058449279075868826),(1391,119861331779730),(1392,139102986346675),(1393,120960977551507),(1394,8633913992795529773222),(1395,17594266624014),(1396,1085463728604979342),(1397,12550660238),(1398,58830449500202),(1399,1058470171877130378),(1400,1094478076094660755),(1401,1139531664554360979),(1402,120958896726156),(1403,1049465169229701254),(1404,1139543210836074669),(1405,8117486211428514922634),(1406,100063209373750),(1407,76472970792326687394119834),(1408,522480785270726711),(1409,1103514961828012178),(1410,873801694353547418),(1411,76473450479738993235148974),(1412,76170591286032248228020298),(1413,873796744135131270),(1414,8929066404873044705419),(1415,7158124910807975280774),(1416,522480784800964663),(1417,129204025663563),(1418,63225878470694),(1419,29922832695026112912244742),(1420,1058470171944280203),(1421,139102919409823),(1422,1089991519904424075),(1423,100065759912075),(1424,1089991519904153746),(1425,8486511180284925698087),(1426,562982392705753130),(1427,8043496572600890507354),(1428,1135026960717471834),(1429,6973707030560253272199),(1430,70730203750352729691340850),(1431,129207784546474),(1432,86871082655759),(1433,6912868366),(1434,62129386676241),(1435,25840670990358),(1436,463901001410535438),(1437,131956428898385),(1438,48384014999583),(1439,12550660246),(1440,1085496717980688557),(1441,67707520536664406315245599),(1442,62128917135374),(1443,6912819214),(1444,1080990361922912270),(1445,68723436568618),(1446,1089970077414260850),(1447,579424854020289055635369484460),(1448,837768498281513018),(1449,96217938968711),(1450,96217938993287),(1451,120407194804371),(1452,1058452577610752032),(1453,8892204445222357557421),(1454,126454440976414),(1455,810742502202261534),(1456,76473487395749536770498732),(1457,1085494515534741673),(1458,8855148803293526229022),(1459,9298244509318241452204),(1460,100615985512601),(1461,986399381686542483),(1462,8670996655217579475082),(1463,102816753819818),(1464,101716571013289),(1465,1053962723422060682),(1466,6862977020473640075402),(1467,1139543212312354989),(1468,8855094756801476435985),(1469,9298140881440928964640),(1470,596756016009261034817843495081),(1471,1139543212648366256),(1472,224308023312483),(1473,4612212995665527406632),(1474,58829979648070),(1475,58829979648014),(1476,1053944578930204827),(1477,788217355763310608),(1478,819742553423265846),(1479,986391685037899935),(1480,73146948904731627220058258),(1481,30226503171627150095958022),(1482,8486321992267675230262),(1483,9335151511563211866284),(1484,7158142932354115649670),(1485,8670987648018593210506),(1486,1058470170803527855),(1487,8670951592830543413382),(1488,10134159442),(1489,8855491084563197567006),(1490,1139542662825058485),(1491,15100256345),(1492,623994626140594960057253593254),(1493,3813556049469325776204214894338078),(1494,6457072074813548388382),(1495,788223404620783751),(1496,8412728724089973784721),(1497,96768768532615),(1498,1085496717980590253),(1499,129207382007947),(1500,62129655570480),(1501,62129655570479),(1502,8892141388778314014750),(1503,7969898747490334834833),(1504,139102919286954),(1505,2028471242300489109506482273075206),(1506,96768768688143),(1507,72846193360509896266252482),(1508,16174030880),(1509,1139544862318485692),(1510,1053962170175938590),(1511,8892357580805304238225),(1512,120960977617083),(1513,563012083009781840),(1514,139104530170037),(1515,131957033476264),(1516,486447590205251631),(1517,9298140884736309698590),(1518,15053101674829869383732),(1519,517972787932479526),(1520,102264782659642),(1521,100065759404086),(1522,72543260834744847966658703),(1523,684627416971264089),(1524,76171219020333935337275560),(1525,15033630809),(1526,711652310518538270),(1527,57181517307951),(1528,626470808745939689869910900880),(1529,1135035763588563019),(1530,96768768655499),(1531,626471413208890032881357258924),(1532,132506252288153),(1533,127004197142558),(1534,6936818031716730036254),(1535,842269899086880907),(1536,58639839069350577686372486),(1537,1080963972637270070),(1538,1026944424797028506),(1539,972878686729740424),(1540,25840670990362),(1541,76473598022154291630325941),(1542,87421443252359),(1543,1053963273782313164),(1544,1062978719844090060),(1545,8080367511959618453526),(1546,517972787999858726),(1547,1134986279256858705),(1548,76171219020333934464827560),(1549,224308023345251),(1550,15772459226),(1551,16175112368),(1552,138553901154375),(1553,72846488521905530851418279),(1554,12282224787),(1555,15100256337),(1556,1135033558256984169),(1557,11745353867),(1558,58639654547857848767987850),(1559,96217938968721),(1560,517972787932651570),(1561,76171182131329593450250374),(1562,1089997561312190569),(1563,1053968764226060393),(1564,8486322025807343861928),(1565,8265123192969007661078),(1566,8929233057845164572694),(1567,1089997559768481814),(1568,76473192009125538680750227),(1569,139104395952301),(1570,1139540463198101692),(1571,1062978719843836079),(1572,124806650757288),(1573,8412557571359201657000),(1574,1026919682631073959),(1575,1089950282312196177),(1576,1135040163111411824),(1577,8670843516337842946223),(1578,581900431904289392926215250055),(1579,1135039063264878779),(1580,120960977551547),(1581,1058466323049701515),(1582,8412701688746569187496),(1583,8670811983992216232071),(1584,96768432914478),(1585,15235211379),(1586,52896334436872588398510110),(1587,53199193135121246081597470),(1588,63228025708566),(1589,130304007086184),(1590,9298240006267967250602),(1591,120410617364555),(1592,66195846802871445708161179),(1593,6913015846),(1594,3691298841),(1595,63225878470678),(1596,8375664084311025746090),(1597,1139513522210095258),(1598,1053941280395296874),(1599,409860003831472145),(1600,846779546028318867),(1601,1026919682631098536),(1602,8486484121854260568154),(1603,1008926170479853643),(1604,7584145425),(1605,96768767647783),(1606,8633913996085943459883),(1607,1008905284121591904),(1608,8117486230121823240336),(1609,70729023428980979902242951),(1610,837756402310529047),(1611,100065758928919),(1612,8633895931661399801870),(1613,810742502202146832),(1614,1035926881885814886),(1615,981891933634019483),(1616,40686628233247),(1617,56629815271455),(1618,3691298847),(1619,1008893184392421391),(1620,87421510344839),(1621,4026785817),(1622,265742617134940179),(1623,86871619592215),(1624,1135035756071837744),(1625,1035914785915191329),(1626,134704738664600),(1627,1085463728873529489),(1628,139100905865274),(1629,792729753027199111),(1630,122408351372412926619615298),(1631,1139539913039372463),(1632,106665245892767),(1633,132506990542880),(1634,7584145505),(1635,123315045737123898165051424),(1636,139102919475354),(1637,6510157856),(1638,57128644847296550492373022),(1639,102816082550929),(1640,846779546430816403),(1641,10847144907794660253719),(1642,563012082808102960),(1643,10671562899),(1644,96217939001489),(1645,508966138500849741),(1646,824255500577259655),(1647,10671497355),(1648,117570471193471488694116358),(1649,1085497267669303441),(1650,6510051359),(1651,1085495068646047889),(1652,1026944424595701905),(1653,1026944423118971025),(1654,7584153617),(1655,96218407903247),(1656,117570471175457090184601610),(1657,9335137998015349260457),(1658,76473450416684750496833712),(1659,1053968771272278030),(1660,4766930814040091064588401508540555),(1661,10884029392041627942946),(1662,68917073743777711762456721),(1663,1139543212648267893),(1664,123709353853068),(1665,8670951602178875580575),(1666,8412728728487013326993),(1667,76473450479738995181224081),(1668,68727060521007),(1669,8892357587951123038353),(1670,30239925592105),(1671,16616688732437931716369072554770653190),(1672,481918149437308975),(1673,8194378238124608294704079677227042),(1674,1139544311153205436),(1675,1139543212648169648),(1676,132506252443793),(1677,15100223569),(1678,1085489020795371696),(1679,563012082338586656),(1680,139104060121269),(1681,125359426855066),(1682,9335043412525489553560),(1683,12683968544),(1684,9297807599672186454063),(1685,1085494517279621265),(1686,62129319837744),(1687,5866740214211574890543),(1688,522474738292637769),(1689,15101288656),(1690,67707889390456892790530080),(1691,596756016009297068013580206256),(1692,481918149437284378),(1693,972878136973926536),(1694,123708548259985),(1695,14698143894),(1696,68727195000882),(1697,76170370235846239772393504),(1698,8412566580757278351528),(1699,548886),(1700,96768164479022),(1701,3288653839),(1702,2751725585),(1703,222849156487367542845105913871),(1704,73148646198826344638726174),(1705,1035907085978312785),(1706,842269349196734606),(1707,819741997224288271),(1708,8412557569709665673355),(1709,981863890114265169),(1710,25840670990361),(1711,824254950418817166),(1712,12470512453667898179602),(1713,1085481872895901865),(1714,1062978719373934731),(1715,76170370253894175802261518),(1716,20605305834445075151186452002658992134),(1717,963145159215549239614530404367),(1718,86869069840414),(1719,827480),(1720,981884780364947479),(1721,409872648148041750),(1722,436899196801646618),(1723,1139531663614886033),(1724,76473487400253688703828142),(1725,2535548817784198423396314847182882),(1726,15369371760),(1727,981886983952621703),(1728,6863008500583537827867),(1729,1013422626436186257),(1730,72544293947000115701579948),(1731,828761847507370120),(1732,1139531664151756953),(1733,1008909131271159904),(1734,16175112400),(1735,852065),(1736,716157013416091783),(1737,851283145185804318),(1738,564566249851460304797359546511),(1739,7158160953350030549130),(1740,481939042305794095),(1741,1080962878159519856),(1742,517967839324758071),(1743,594245071879327059109264850984),(1744,9298244509318241558704),(1745,9298212975316300472413),(1746,9298149907334297763988),(1747,129205704016046),(1748,842273747041992855),(1749,4243165518152599871519),(1750,8043600154838469697559),(1751,4243233079294842822703),(1752,123155906461726),(1753,1080990366889312314),(1754,62129319632943),(1755,8855491099955487432747),(1756,9298140900131283918875),(1757,8670956114573656211590),(1758,1080947480969617441),(1759,86871619936289),(1760,981883686357368922),(1761,131956831289415),(1762,1035914782559707169),(1763,684626314707828768),(1764,1135034110293819417),(1765,1134990677303369817),(1766,837753100084912186),(1767,1135040163111370840),(1768,131956764057681),(1769,1035911484024823897),(1770,103366643761311),(1771,76473450479738993033724076),(1772,9298212957725321977899),(1773,1058470170803527819),(1774,1103514962096447634),(1775,563012082741289048),(1776,9298244509318174343337),(1777,1080950778497736734),(1778,76171255940845882294796338),(1779,1080987066072694873),(1780,120407194738827),(1781,73148646149302694207176847),(1782,1135040163111698544),(1783,1053939631262097546),(1784,9298240005718076661856),(1785,123709554401361),(1786,123157584068704),(1787,8264857497636711743584),(1788,1080987619050061968),(1789,1135040163112337496),(1790,1080987620392239248),(1791,1035947768780881942),(1792,62129319321614),(1793,123708481142865),(1794,8670811988390934077609),(1795,7158178974346951868550),(1796,123157785288762),(1797,76171182131326297667141807),(1798,126454038577241),(1799,9297870665463286956064),(1800,138553498501209),(1801,9298212923639857995875),(1802,1008905284121591897),(1803,131956428636249),(1804,62129319976974),(1805,8855094756801476157472),(1806,6457076578413041164321),(1807,1008908581313396769),(1808,62129655578671),(1809,1085468127255675049),(1810,139094731194400),(1811,8855153307995417395312),(1812,1094503367009583251),(1813,66801121378429599340478600),(1814,7584096288),(1815,139101241565343),(1816,12684369951),(1817,1089973372794585120),(1818,58639802099289691528446086),(1819,309520374886547457787579154472),(1820,7583563793),(1821,122105197404644304371384354),(1822,5829828728713110102049),(1823,828746454143230088),(1824,6899793937529641377825),(1825,1135026960583049304),(1826,123155504037921),(1827,990876590349754399),(1828,63225610018854),(1829,14160814168),(1830,990912324880359512),(1831,8633787845820836724762),(1832,1094503367077224661),(1833,1080947483117223969),(1834,1053921485226066024),(1835,1080963973106810897),(1836,563012083009536042),(1837,129207784169611),(1838,9335137998015014060236),(1839,8634058098082430205982),(1840,414381199000559647),(1841,1053965465220816927),(1842,981863890114265121),(1843,1053965467771551777),(1844,981871586695659553),(1845,1053965468711075873),(1846,1053965468308422689),(1847,8892357587952935305410),(1848,8264798946442770391065),(1849,463901001343385614),(1850,1008926173902356513),(1851,8634085085595334041626),(1852,56628540153878),(1853,8633792379110902775914),(1854,8633724795426053505040),(1855,5387097863744825712655),(1856,1080983763846643793),(1857,16175112241),(1858,30238717501457),(1859,1085494517279613073),(1860,1139543212648112304),(1861,7583793199),(1862,433326771706860244160326934561),(1863,8486213904776502493214),(1864,1080947479962943576),(1865,73450656103665879947215002),(1866,53332488224785),(1867,7158178970498392875142),(1868,8892168412026620747834),(1869,601709588411321238805166506118),(1870,1085463728806281351),(1871,8389550105),(1872,1080992017096761486),(1873,124807120380038),(1874,5866749242857078439960),(1875,7158178969948368552070),(1876,8855473083357954695207),(1877,1008906382692761633),(1878,96768431890447),(1879,100066162573335),(1880,1035927980457377842),(1881,8855274888140710928435),(1882,43985163116575),(1883,53332421484576),(1884,72846193360510446223368386),(1885,2080555025),(1886,51132660031502),(1887,8928940286488809095282),(1888,1089958531266912370),(1889,72845197015616696140071048),(1890,63228093358106),(1891,63228026109978),(1892,1139544860908789941),(1893,6510313552),(1894,8928940288138948984946),(1895,25840603840534),(1896,269901155251897012058617086018),(1897,8154397733217776050312),(1898,309519165665512367493443182626),(1899,1450044),(1900,544759209185919667458597331084),(1901,936852637952909448),(1902,93469629595694),(1903,14315231909132372639788),(1904,59927343505434),(1905,76473487368722993284546764),(1906,8412728728488221622417),(1907,3154370585),(1908,16980386008),(1909,1058448727910498350),(1910,121503216263194),(1911,107212048482320),(1912,1013430876933537806),(1913,63228026077206),(1914,85214298890262),(1915,9335137998015148130492),(1916,71032878224385271357874344),(1917,9335151512112028410066),(1918,12012937247),(1919,2080587801),(1920,16242204839),(1921,7674638264415126954119),(1922,1085491218274975889),(1923,1548336),(1924,1085492869622939801),(1925,7969682571958972121223),(1926,1085494517749383337),(1927,84672328212541),(1928,990876590685708428),(1929,563013732679901244),(1930,30239858278415),(1931,508963386433069070),(1932,1089987120515678387),(1933,9335079445720152088721),(1934,463901001410535441),(1935,819742003801415705),(1936,2312442300355490579888528234397719),(1937,2312442301262406305528384630046738),(1939,16442597479),(1940,59380809293866),(1941,563003285842821152),(1942,63229099991066),(1943,8634058111278113013786),(1944,8929278093845598552090),(1945,1035927977437364278),(1946,15053052125886106181698),(1947,1053969871657287846),(1948,4766938248330156740082952647827598),(1949,8486322025257252274310),(1950,277330306866150144393750110242),(1951,563012079787966481),(1952,68727195009083),(1953,2028466292051489242523460824023046),(1954,8302025709759648366730),(1955,8855288438526039097456),(1956,716157013416034358),(1957,136123914096138964260731154650329780404230),(1958,842273747042099354),(1959,13623943182),(1960,3357573164031870754841),(1961,16980386000),(1962,139100771664031),(1963,8929260022269464936496),(1964,626470808561485763232178651289),(1965,1139530565042823258),(1966,9335047916672053362721),(1967,8892357563211104788655),(1968,596756014607177867081553363110),(1969,123155906756641),(1970,563012083009585199),(1971,76171182126806199794270238),(1972,63228831555606),(1973,9335079442970366541992),(1974,76171182126842483678380079),(1975,9298167939323516395550),(1976,62127104729102),(1977,819734300642762767),(1978,48383209693209),(1979,66195846811884692344004763),(1980,6510313504),(1981,6510215200),(1982,8080516178032161185927),(1983,8892366568210933571752),(1984,8892393607402762928297),(1985,6641602578040927420431),(1986,1080990365009625118),(1987,8892389113699881328817),(1988,8043492053605683707934),(1989,8855473103151311831054),(1990,1080943082922696719),(1991,1008885487811043375),(1992,76171182131347190468673708),(1993,76170960720874307978510362),(1994,76171182126842491328790570),(1995,1080990369439449184),(1996,1035914783499362334),(1997,1080950781651591198),(1998,1080950779504091151),(1999,18611321801994104493192790222855045154),(2000,1035927980457377815),(2001,1035927980054610002),(2002,14160691222),(2003,9597173830),(2004,1035927980457263186),(2005,1080959577744703520),(2006,6641625099887354978334),(2007,1026944424797028539),(2008,626454183654511533765113831454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea792cf290ee5 0x33341558dc909be 0xe1c6c98fad124a 0xe3c3c18f630a86) (w 0x2eaa26fc74306ee 0x4bc48f492583de 0x1dac23483370efe 0x7ec0178219018e)) (q (w 0x1bd404e82b1013a 0x299c3bd874317fa 0x1bd25d5cf6309be 0x2eac56c88e317fa) (w 0x137c5fe4bab89be 0xdac18f819297fb 0x33360b5825d00de 0x3eb417082f70959))) (q (q (w 0x14ec49744ad9756 0x37262e98ba30f06 0x1dec30783d71c05 0x16f430688df0b36) (w 0x3c9246fc77d0ae2 0x372446f8e9302de 0x12b41b682410542 0x3d8c5fe8ccd0dea)) (q (w 0xad416a8fad0efe 0x24943bc877d1756 0x7ec19944ad89be 0xb8417b8c5f0ed6) (w 0x3eb40b3836d0dea 0x21fc6298add14d2 0xd443b8828f095a 0x7bc1f544ad89be)))) (q (q (q (w 0x87415943eb895a 0x1bd462a8c6c89bf 0x3a416a8fad06da 0xa3c43f8c5314d2) (w 0xcd246fc3510ee2 0x2eae09f892581f6 0xc6c3b586f5007a 0x3cc17082f705f6)) (q (w 0x1dcc794877c97fb 0xdb41b7824102de 0x237c3c18ba317fa 0x12b41f58d9314ce) (w 0x3c0c2348f9297fb 0x1dc40a5816f1d2e 0x319c4ab4c5585aa 0x23ec0cb807505f6))) (q (q (w 0xb5462a819306de 0x1dc43bc80f317fa 0x364c53388df095a 0x31942fc4bfd87d6) (w 0x1cc1468c8116b6 0x2ff47d68b5f04aa 0x364c46f877114ce 0x191c52145f987d6)) (q (w 0x290e196814911bf 0x2eac3b54b5b974a 0x2d6c17082f70636 0x317a5adcd9301e6) (w 0x2dbc37a813f006e 0xd44147887f01d2 0x1de416a80bb16b6 0x3cc6c98a670ee2))))) (q (q (q (q (w 0x3a5c01e8a428177 0x3cc190832718f6 0x314c0f98b970ee2 0x3ec409543218ee2) (w 0x1145df8d3b1e06 0x14f450d8d1d179e 0x21fe07987710ef2 0x196c37a8bcf1e05)) (q (w 0xc8443f8a1115e6 0x1dc43bc80f30176 0x29ba05dcd9314ce 0x320437a809d007a) (w 0x299c05d8fad16be 0x12b41f58d930bf2 0xc8678f87428177 0x14ec774896b12b9))) (q (q (w 0x1de43b88a0887d7 0x17e65f18f32895b 0x50243fc0871665 0x1ca20a3c147064a) (w 0x25760d48115116a 0x18b2521c4d11311 0x276c4f54a678aca 0x70c39449eb8bd2)) (q (w 0x2d6e0e1873094df 0x1f5a5b7c59d0e71 0x2d747794ba59b02 0x33ca5d5c7730f02) (w 0x70c1cf4bfd85a6 0x31964a8873d18ab 0x35824afc95f0ea5 0x2d747474c6787a6)))) (q (q (q (w 0x30c44254c818efe 0x183a666c82110a2 0x24b42ac460f857e 0x291e29d81f3148e) (w 0x360640f86af1039 0x11e47628a3d0c61 0x291e3338a469b27 0xfc65eb83f10ab9)) (q (w 0x3b225ebc4d10e85 0xeac2e84dc9864e 0x2d64701c25f075e 0x9240468e729d1f) (w 0x32b60878cac9d93 0x3bce0d48a3d0669 0x16ea550c9851541 0x345278fc417083e))) (q (q (w 0x158c3f94d158a7a 0x2e543f04f258fea 0x3e4e1258878972b 0x2ac27d6ca090ab5) (w 0x336465b8b550236 0x51416d4ab1985e 0x16e448a41459a2e 0x3ec61e884451ce6)) (q (w 0x25ac2ac8a831bf1 0x222c5574fb39542 0x17a42128e5c9f6b 0x110c1f0854a884b) (w 0x3976226854f0346 0x12d633a84b5066d 0x3ede39e81c30efd 0x3352537ca6f0ed5)))))) (q (q (q (q (q (w 0x1e14332839716de 0x1cbc39b8f0896df 0x3ee60df81c30e3e 0x1d0450483dd16dd) (w 0x1cd439b872d0e46 0x3ee47db81c30e5e 0x1cb6444853b0a16 0xac25b7c5111d95)) (q (w 0xca40cc4fbb9846 0xca6007806f01f2 0x72e22981cb0aa1 0x1a6e0b28ca90d35) (w 0x2c22654c49d0281 0x2c26417882d11c2 0x21027b5c8bb1ed5 0x15e42b9881914c2))) (q (q (w 0x1cc46a0874094c3 0x3efe7c487829f7b 0x1cea7e0cb5b0ee5 0x1df27e1c7391862) (w 0x3f163bd87731862 0x21a242ec85d073d 0xafc3088d2d1b8a 0x1dfc0e3882e9f8f)) (q (w 0x17227e3cfc71f93 0xe52030c0610516 0x3bfc3af428b9db6 0x25ca76dc77f119a) (w 0x3f2e3b187831b72 0x1e0c3b1810510d5 0x23ac3994fcd904a 0x361e1a48d869f9f)))) (q (q (q (w 0x6627e8c667061d 0x1de03b828d0862 0xd1a146c4a31951 0xb3c15544319fa2) (w 0x2562654c21904aa 0x125c33f495983de 0x27cc37286510ce6 0x3f4630685a30732)) (q (w 0x3f4e1cc86050d01 0x2cf27eaca450ab1 0xa242e54fd7897e 0x8043dd86748513) (w 0x1aa3ddc59d1cf2 0x9745644fd98a4a 0x2e1a564cc011ab2 0x3f6e22a8d59810e))) (q (q (w 0x299a7eec2c90e75 0x1a9449a87030c9e 0x20aa327c4030802 0x2bb43d34a679ba6) (w 0x1d526e9c1d703b6 0xaba7efc7d918ea 0x20467042af9efe 0x16f2040c1ad0352)) (q (w 0x2fda7bfc1d703b6 0x2ec41f58d0100e6 0xfae29d855b12ea 0x25d628984710f61) (w 0x343a2abc5571565 0xa41054bf79586 0xa246368e0a9a1f 0x70c45a428984be))))) (q (q (q (q (w 0xacc39f80a30f02 0x3a8c12f821d18be 0x97c1b8814b122e 0x28c05086fe9c17) (w 0x3f8e6cb81b49fc3 0x148a7f2ca83114d 0x1f32291cbf912aa 0x3fa60e68fe790f6)) (q (w 0x126c1f384491f3d 0x19d42a8831904ea 0xe6c55c839f0ce6 0x7342a188110f5e) (w 0x1d847f4876109ba 0x31662988c589573 0x204c26dc4db0ab5 0xad42348ab91062))) (q (q (w 0x21ec1cf873f10ae 0x20c43e682a911d6 0x33ac39f4ab99572 0x1f34409884311d6) (w 0x13e27cfc2a91572 0x3f9a7f4c1a901a6 0x53c7f44fe78552 0x8fc07a84e49fd3)) (q (w 0x1cc5a6803f0696 0xf401980c91b0e 0x1bfc0638ab91f3e 0x391c55c80f10276) (w 0x67c4068ed900de 0xe7c15a8b3701f6 0x1f3404a81ab0296 0x142c2a884471572)))) (q (q (q (w 0x3e7c15488310a9a 0x139648781968277 0xd403980471699 0x118406380c9078e) (w 0x11e4098843007a 0xf1c5a685f70869 0x32403380450086 0x11c37f806f018a)) (q (w 0x139407880f501e6 0x1534223850b0276 0x20c440988430aa2 0xe7c15a8fe710ae) (w 0x1f3404a81ab0296 0x4ee55c8f9f0552 0x2d3403b818f00e1 0x19c0228043078e))) (q (q (w 0x1bc06280c900ca 0x3cc5e780470dfe 0x204c42180f101ea 0x150424786e4808f) (w 0x216c1bb844913e6 0x286c1cd854f1cba 0x2efc272850b0612 0x210c09d84bf008e)) (q (w 0x215c4188ab91026 0xad459b80fb1fce 0x1ebc408839f0572 0x2540d5814b1082) (w 0x11e7cf82a90f9a 0x1c61e884c90975 0x1de15488eb0f99 0x29ca023c0470e7e))))))) (q (q (q (q (q (q (w 0x3afa09dc14515f2 0x3b0455c41459d9a 0x1dc39f80470f02 0x1de52a8bb2808f) (w 0x6e40718cdf0dfe 0xaa4023809f19b2 0x1cfc71c8856831f 0x27920c7c18f0552)) (q (w 0x182200ec01d06aa 0xc5c00e443589ba 0x4c40998335009e 0xaa4408880d0b86) (w 0x763c087e5022a 0x20c478d89990e7d 0x204c42181151c5a 0x19a43f241318552))) (q (q (w 0x1e0442b81310267 0x12fc0414131831e 0x20c418bc53b1dd2 0x7221ac2a9086a) (w 0x10d43b0401d89a2 0x2a92098c8570262 0xde41cf88410f5e 0x314c6358c46886b)) (q (w 0x204c2ce84350ff2 0xaa421ac377008e 0x245c42688570cee 0xd5419a44e58262) (w 0x40e08181a90a83 0x11c5aa8c2b0289 0x204c4218ac8828b 0xad41ce45f7808e)))) (q (q (q (w 0xddc67c8e050f9b 0x210c56e8aaf146e 0x2106023825d001e 0xde01b803110ed) (w 0x1bfc58580e3155d 0x279602380371026 0x3c0443b48419082 0x279442080631232)) (q (w 0x6a2420c2a9008e 0x1e040a580fb0552 0x26643c049e582ea 0x11c4718bff0e7e) (w 0xcfc19c87e4954b 0x2ae60fd80fb05c2 0xacc55c8d2706d5 0x17dc3c081ad00f6))) (q (q (w 0x97407d8aa5056a 0xdae15489e5008e 0x1bfc07188131c69 0x313c47b45f786d6) (w 0x3ca42e98b87088e 0x38c66c88f790a6 0x210443688230482 0xa8c03d836b0dfe)) (q (w 0x6b43c085f7008e 0x279607d82a900f6 0xb2a552c0e3036d 0x17542ee839d0446) (w 0xe3c1c3885b169a 0x6a40488ac10d9a 0x20443d781ad1332 0xb2e1bb8047051e))))) (q (q (q (q (w 0xb2c3c089e51549 0xaa443688231e52 0x904420885301f6 0x11c60085f704aa) (w 0x204c1b586ff01c6 0xb2c03b80468597 0xaa444940778552 0xe6a165c7f910b6)) (q (w 0x63c3b087810206 0x180c03b87f90552 0x63e2cb8bb48207 0xe321b5c4d11ee9) (w 0x1a2c493438d8712 0x1a2e27e892e8bef 0xd7a366cfe10371 0x3a2477b46ff86fa))) (q (q (w 0x23164a188c49083 0x180c409884307d5 0x95452389d29287 0xb244a1873e93cb) (w 0xddc30184e5073e 0x250e276843e89cb 0x2a9623d810d1ae5 0x38ca55cc2a90735)) (q (w 0xaa4023881316b2 0x2be61548f7a9593 0xe7a5a6c9f30735 0x19a41824bb58552) (w 0x30061f3870697ff 0x215c311859b1b1d 0xad457c844708a2 0xc644584af9976a)))) (q (q (q (w 0x19c413a83e509a6 0xc12458c39b0cea 0xaaa10dc2190436 0x87462f418f831e) (w 0x204c53c82ca989f 0xeec57c88310782 0x2f940dc4a799086 0x5147a9896b0206)) (q (w 0x20c442b80470a76 0x2a143c087e515f2 0x1f9453c87f90552 0x3eca629c2cb0cd2) (w 0x210c5508103185e 0x20c429280471026 0x3bd444c410395f2 0x210c0818781022a))) (q (q (w 0x20c429282a91026 0x1f94629882315f2 0x215c53c82cb0cd2 0xb2e1bb8ab88207) (w 0x40c09882891c16 0x1b343c04103808e 0x2b74074814b0b86 0x11c12f80770552)) (q (w 0xe34564885a80ef 0x19a45b187e500ee 0x1de081804704be 0x3f92098c2cf031d) (w 0x95c098438d8a6e 0x1b3668e8e6e8263 0x11a46488257031d 0x156c2ac83c10952)))))) (q (q (q (q (q (w 0x204c42186cd1482 0x2be44188103008e 0xad4538418f8596 0xe3442d818f0597) (w 0x210c03b87f90552 0x204c57c88310206 0x6a42a0839a80ef 0x45478a839e8207)) (q (w 0x67c15487e5101a 0x5143b0418f8cd2 0x1e040fd83370212 0x24a44114145831e) (w 0x3f8404f824111ee 0x51415882ab00f6 0x63c3c08077008e 0xad45da40778266))) (q (q (w 0x1bdc6b0407780ee 0x204c4218a088267 0x15640a2caf91062 0xe3657c8831031f) (w 0x111c03b8c3517a5 0x1d840848c3e8a83 0x123c27088db101b 0x12fc2a088570d12)) (q (w 0x210c40887af071a 0x213457c88311026 0xe36223885300ee 0x1ac270880d1045) (w 0x1dc40988430d12 0x2be44188559097e 0x1dc61a867480d7 0x1ac2a0c857097e)))) (q (q (q (w 0xe3442d88b30ab2 0x2be441888131086 0x20c40a2855a80d7 0x72035c06b15f2) (w 0x216c44987f9199e 0x34f43b0839b09ca 0x2be441882a9008e 0x1cfa00ec06b065e)) (q (w 0x76154801d1c72 0x7442b86891ea5 0x2be4418806b077a 0x30620a2c8431026) (w 0x16b41cf82b5055e 0x215c34481450e3a 0x11c4098843003a 0x1dc57c88310552))) (q (q (w 0x1ac1de83bb065e 0x2b2421a839a803b 0x1dc48b884d0552 0x210442d406b803a) (w 0xe6c15a83771592 0x741548843073e 0x262200ec06b10ae 0xe6a035c2a9097e)) (q (w 0x1344041414589ca 0xabc5518760855f 0x2ccc03d80850f02 0x111c03b884d0552) (w 0x118c459801d0fca 0x11a439f88431026 0x2cca00ecaf91062 0x7442b8f570bfa))))) (q (q (q (q (w 0x1dc426844707a2 0x20c41548144803b 0x14ec2aa414595f2 0xe3600e8af91062) (w 0x215c1c6801d00d5 0x1ac2a0401d828a 0x1e0459f87f880d7 0x1efc07d81051126)) (q (w 0x150422e89850ec2 0x204c42184bf00d6 0x213457c88310552 0x1ae00e885b00ee) (w 0x2be44188463031e 0x3c245218760828b 0xaa44098843028a 0x2f4a0a2caf91062))) (q (q (w 0xa244298c35136a 0x245c57c8831008e 0x1dc035801d10b6 0xaa4719814510ae) (w 0x6ba00ec01d10b6 0x134425d404782aa 0x14141fd897c80d7 0x1de664853108de)) (q (w 0x1b7c17484770c65 0x295c385870d0d32 0x9dc11486050bce 0xa641f180530046) (w 0x170420d8c15053e 0x192478941458ac6 0xaa62778440831f 0x139a174c5631301)))) (q (q (q (w 0xe362f48a5112da 0xd6a21ac6650eb5 0x11de1768b151916 0x77a272c6650039) (w 0x1d1a2a0c16102be 0x2e4c21f45ad82be 0x1efc25e84c70a92 0x12cc27a45fd87a2)) (q (w 0xe5c14c470d8a8a 0xf4c221471d86be 0x151427989350126 0x1cfe26385490982) (w 0x1d86286850f1185 0x1cfc25e80cf0e19 0x17f2386c3d1095e 0x15242598b330126))) (q (q (w 0x250c2a5470d8e1a 0x10042c88b928a97 0x230c35f8d6b088a 0x152c22684490a8e) (w 0x16461e8847108f2 0x1d1c07d801b0bf9 0x336404f815f0372 0x36fc3ab87451856)) (q (w 0x1d223c0ce450eaa 0x1d3c3a287810b22 0x1d222c8c7550eae 0x1d142c887810e1a) (w 0xca22c8c7550eae 0xca60b08a3f0952 0x1392386cb1f132d 0x164421a474f88f2)))))))) (q (q (q (q (q (q (q (w 0x3a9221ac479003a 0x12e22c8c5fb184a 0x26c3a380cb0e7e 0x1d140da81b701f6) (w 0x36fc66c87490eae 0x6e239fcdbf19be 0x36fc27a85451742 0x5840af87470136)) (q (w 0x10d46df873f0296 0xd6a21ace450eaa 0x15161768b150522 0x1d6a39fc5d3044d) (w 0x25dc00e86650f7e 0x33243b180fb17d6 0x1c3434d874701ce 0x5940da8e450b22))) (q (q (w 0x10d43a987551b7e 0x19962a887748b23 0x1f8a386cb231fbd 0x1d4a3a2c75f0212) (w 0x12ec25e847909a2 0x1d540848c3c8e93 0x1ebe7ec88a68f03 0x22e23f2c5250a05)) (q (w 0x23f41ad47f98a4a 0x20461478a74901b 0x3802023c095008d 0x10142e04813810a) (w 0x5dc360424f849e 0x20c622a887e9047 0x16ec3d886790c59 0x2a1c00e46798802)))) (q (q (q (w 0x3f740c787409087 0x3e6c1cf484d8592 0x215e11d814890a7 0x168c42dc4cd0ce9) (w 0x12b62568d0490ff 0xe6244cc5a30ce9 0x12b247bc6e514fa 0x319a256c77117f2)) (q (w 0x4242c840038006 0x25b60e187389287 0x25f63c1888d0ed9 0x3aea4c0c07b19ed) (w 0x9dc35c4989820a 0x1c840df871e947f 0x7240e1874294af 0x2a045d24a5794ae))) (q (q (w 0x75419c4a7992ba 0x30dc4284a8783b2 0x2ae623c8ace9543 0x177e28a85df0cfd) (w 0x2b260a9840309f1 0x1102552c14f1549 0x25475a8a25944a 0x2e8604a877095f3)) (q (w 0x72187c627061d 0xbf400e46678cce 0xbfe17f801c85fb 0x198232cc6590039) (w 0x222c00e46618c4e 0x15c631385709117 0x72321c6430039 0x18fc00e463d8c7a))))) (q (q (q (q (w 0xc36313830c8c7f 0x7232bc6570039 0x121400e44818902 0x12263138488890b) (w 0x72246c6270919 0x190400e4487890e 0x19ae313866a8c83 0xc2a181c3030039)) (q (w 0xc1c00e430b8c4e 0x24ae313892a860f 0x245a49dc6271275 0x189c49649178c4e) (w 0x276e4ed801c925b 0x28ea4ecc9d90039 0x14a400e4a3b8c4e 0x292e525801c8a53))) (q (q (w 0x248a45bc627116d 0x189c4c649238c4e 0x296e3138a5a931b 0x72546ca8d0039) (w 0x189c586456b8ad6 0x197e313865e961b 0x72075c0eb0039 0x189c5c84af195e2)) (q (w 0x12ae31384aa9723 0x3142539c62714e5 0x189c4234bb58c4e 0x2a3e3138a8e908f) (w 0x37b2245c6270915 0x189c6fd4bd38c4e 0x30d63138dce97f3 0x37925f8c62717e1)))) (q (q (q (w 0x189c3e04c378c4e 0x5f6313817c8f83 0x14b261ec6271af1 0x189c036452d8c4e) (w 0x2c763138b1c80db 0x7261fce510039 0x3a4c00e406980d2 0x314e74d801c98a3)) (q (w 0x7229bc6270a6d 0x189c447496992d2 0x317e3138ee2911f 0x724eac62713a9) (w 0x189c58146458c8a 0x319e714801c9607 0x1e1a635c6271e61 0x189c51b47878c4e))) (q (q (w 0x129e31384a6946f 0x3542645c6271eb1 0x18dc00e4c918c4e 0x274e31389d28c6f) (w 0x72590c6271641 0x27ac00e4a97952e 0x2f565ea801c93d7 0x725d5c6271755)) (q (w 0x189c09d4ccf9a2a 0x235e31388d68277 0x72530c62714c1 0x189c6ee4cf99f6a) (w 0x34763138f189a2b 0x2792396c72d0039 0x189c5b049e58c4e 0x1e06313878096c3)))))) (q (q (q (q (q (w 0x37aa00eca9d0039 0x21a467646278c4e 0x23b60f688ec953b 0x34f65788ea706e1) (w 0x19c2584cc871611 0x98479d4d518c92 0x233a6b0c0070142 0x2b841b748cf82c2)) (q (w 0x302a6b5c1f304d2 0x7dc34986910be6 0x35ce2b185bc9817 0x32167948c850b79) (w 0x66a6bcc4c9102d 0x3ca43f540f781ee 0x377679487e09b9f 0x37963fa8bdf0fe5))) (q (q (w 0xb9c68883190c61 0x2bd40bf81989bd7 0x6662ce8c1482ff 0x1fd43f98daf0fa1) (w 0x10d60e6843495eb 0x36be3fb86090fd9 0x37b63f186090fb1 0x154a6fdcc770fc5)) (q (w 0x17fc5c6455385da 0x19143238672971b 0x382e04881ae9c0b 0x13a2714c9770fcd) (w 0x127445b44e98776 0x174c5004e33981e 0x14dc52d87e31c6b 0x261478d88b30e52)))) (q (q (q (w 0x391e3ea87dd09c6 0x394627f849d1245 0x1a0272ec0a300fd 0x3a4e3248a7b1da2) (w 0x1f5c281814b1dfd 0x325c5138a9108de 0x1d2c29d876b097e 0x1f5a74dca450fce)) (q (w 0x1f847b98447170e 0x322c78d8f530916 0x1dac52287e71d36 0xeca245c7d50fba) (w 0x193c35684f30a26 0x242c01380d10232 0x1f6c23c8a91152a 0x4b40cf87d30f12))) (q (q (w 0x168c4398985082a 0x391c3f386490cde 0x122c78487e3097e 0x12321d9c7dd0faa) (w 0x594280819501c2 0x108c21783b30fae 0x26142708a091f5a 0x122c3ea87dd09c6)) (q (w 0xf1c21789f68767 0x2c7c6ca8afa882b 0x6d420a83c10952 0x149c4b5855b036e) (w 0x2d403c441582ca 0x65c0d9828700b6 0x288c763405b832a 0x3ec07f805b0296))))) (q (q (q (q (w 0x11e425b84b9004e 0x1f6c1e0848f0952 0x1f5c3a584bf0f12 0x1f743ea83b3082a) (w 0x2a4202dc48b0ab6 0x25ac273428781f6 0x38a202dc3b300b6 0x16e25f805b0a76)) (q (w 0x38407c831f06dd 0x3e624e816f032e 0xe3c1d9ca450fcd 0x7044cf8bd101f2) (w 0x16c3ec84bf0e96 0x3c45798e2881f3 0x142c5e8849d091a 0x16c3ec84bf0a9a))) (q (q (w 0x3e402d87d9038e 0x6ac0298ec681f3 0xf7c3b0869902a6 0x43408985510a9a) (w 0xd0c0e381c19522 0x12fc3e987890fb6 0x1f5c3b5805b0fb2 0x19d207cc76b01f2)) (q (w 0x27f41cf442f897e 0x19341cd86e506f6 0x122e1f386730c96 0x21c42a6841d085e) (w 0x1f4c3c487db038e 0x1dac02d87d9097e 0x1f6207cc0f90fa2 0x10be3a581cd0a76)))) (q (q (q (w 0x1f62273cd2d15f9 0x1e2a438c53b039e 0x21ce4cb8bbf01e2 0x21cc4cbccdf0bfd) (w 0x21ce3ea87dd1436 0x364408f8185177d 0x1f743ea8a1b10e6 0x364404d818890e7)) (q (w 0x30c03785fe8313 0x25c7a449f78366 0x10ac0c48aad13ee 0x1f5450d804510e6) (w 0x21c43948eab0fba 0x3aaa0c4c42f0a76 0x10be3ea87dd1e36 0x26c5568f110f15))) (q (q (w 0x2d60db80b5012e 0x2d4438cc0d1559 0x1a4411988a4816b 0x6040c385ff027e) (w 0x31c06189f700de 0x26c5c640b5816a 0x2b3205ac0b5012e 0x10c5568d771b12)) (q (w 0x10bc05ac0b5007a 0x1394799442f8312 0x12fc439c05b0fc6 0x7343ec8ee91a32) (w 0x10be217874b0312 0x16c3f182c909cd 0x156c7748f09088e 0x73c0e487d90e96))))))) (q (q (q (q (q (q (w 0x1ca40c487d50fba 0x292c3ef4189885e 0x3aac43881b6885f 0x1f543ee8ceb10e3) (w 0x25c04d878a914b 0x27f6018878a93ef 0x3aac579cd831309 0x1f742ff878b01c6)) (q (w 0x4fc01881490faa 0x25c0954afb914a 0xc457d8b8d801e 0x3aaa57dc8a5027e) (w 0x1f543ee8bbf99d6 0x229457d80f113ee 0x30c5e782dc914b 0xc8c14542dd8182))) (q (q (w 0x57c0d981931b2a 0xa2e09e8139167e 0x6243ea87dd177e 0xc8c5664afb914a) (w 0x3240ce8d778466 0x1f745d8853911de 0x2fa6c1c3c10faa 0x30c16e842b0506)) (q (w 0x3aac61789f70182 0x1f741e08afb1b06 0x229409e81390faa 0xa2c4fb81b895f7) (w 0x1f7457d89851d56 0x229409c81890faa 0x2bee606878a8517 0x36940cb831d01dd)))) (q (q (q (w 0x129424e8afb02be 0x4e459f813d0312 0x4f447483c6827b 0xe6474582b50fc6) (w 0x2cfc3db87d106fa 0x1bc4c28eab185e 0x1f543ee828b00ea 0x229409c81890fce)) (q (w 0x6046c8878a8273 0x4e42ff814101e2 0x63467e413d80de 0x4f45df428b81ea) (w 0x30209ec7d50fba 0xe54119816b13fa 0x6740718323159a 0x62429a88ef032a))) (q (q (w 0x27f44cb8eaa93fb 0x265e4528135027a 0x64c4778d770191 0x1e2c75580e31762) (w 0x4d43ea87dd0bfe 0x2e34452813d132e 0xa0c16e48ef8062 0x47c5568c2b0326)) (q (w 0x30c5d88eab0bfe 0x4d44cb88ef0182 0x4f445287d50fba 0x2ec40dc8eaa826b) (w 0x4f43ea87dd0186 0x4e409a814101ea 0xd3411980c88327 0x64c4fb8eab1762))))) (q (q (q (q (w 0x4f445287d50fba 0x50407880f5028e 0x231a09ac139026a 0xf475589f7155a) (w 0x1f543ee8ceb026a 0x1f743ea8cea826b 0x1d405e8ab68273 0x21c205ec0451412)) (q (w 0x10ba09ac139026a 0x254c30887e10b3a 0x21d422382c9085a 0x1f8c02d898509c2) (w 0x1f6478485590ab6 0x1f9c3ea87dd039e 0x4e609a87290312 0xe643e8837714d1))) (q (q (w 0x17fc4a987e1111a 0xfcc1648141088e 0x28243f184e3113a 0x29bc0e787d91e12) (w 0x6243f387d50fba 0x4e609c81350e52 0x1f8c02d844709cd 0x1f6478485590ab6)) (q (w 0x6d40c281cf057a 0x1edc2ff87d50fba 0x1e2c09a872916aa 0x173a09ec13901e2) (w 0x1f8403280671c6a 0x15743f1844712a6 0x73c15e87d91e12 0x6243f387d50fba)))) (q (q (q (w 0x30ac3db81350e52 0x6dc09c81b5026e 0x2bf209cc13d02c2 0x4e4537413d9c02) (w 0xa2c0a04135826a 0x3eb203ac075130a 0x1fa09cc7d50fba 0x32641208185978a)) (q (w 0x2a9c2b58ddd0c1e 0x247c33985a50fbe 0x103c3eb88990cea 0x6fc3b58329082a) (w 0x6243f387d30f12 0x16c25f81350e96 0x11a43f1845f088e 0x64e2ad87dd0faa))) (q (q (w 0x2e41418aeb0729 0x3b942ad84a9017e 0x1f740c981bf0ed6 0x4d43a581890faa) (w 0x1f441bb8cc08173 0x1f9c3ea888d0732 0x1d2c0df876b0312 0x1ee43f140bf826a)) (q (w 0xad41cb87850d0a 0x1f4c3c487db017e 0xf741fa81890fce 0x2e42858a090856) (w 0x1ca205cc7d50fba 0x1d2c05c81938392 0x33a40c940b9826a 0x4d43a587d50fba)))))) (q (q (q (q (q (w 0x39bc2ac40b98172 0x2e40e687d88327 0x1d2a05cc1350e96 0xa2e3ec8135039a) (w 0x1e1216ec2b5017d 0x1f8c2d188f70a2a 0x194405f83971a16 0x1ca45f186750ce6)) (q (w 0x1f4c3c487db0392 0x4d43a587d50fba 0x1f5c14580b90622 0x2e616e81890fce) (w 0x2e405fc1651809 0x2e614587d50fba 0x1d2c05c81bf0ed5 0x54c06640b9826a))) (q (q (w 0x1f6c08284d112e6 0x33605c87d30f12 0x33ac5f1846910e5 0x4d63ee87d519d2) (w 0x24d42228a4d09ed 0x11c423d80fb020e 0x3e8c1e887bf0ed6 0x1d2c3c487db019a)) (q (w 0x1f5c5f184e50fbe 0x142c4dd83dd0a4e 0x33a402d81350ab6 0x3363ee87d519d6) (w 0x2e409ac8930fcd 0x111c59941898fa2 0xb763ef855b0517 0x12bc03d8b930889)))) (q (q (q (w 0x3ec75781070372 0x28241ee83d10f7e 0x1f543ee87890fb6 0x41e3eb84bf0e96) (w 0xca605c8ae70ed5 0x13943ef810705b9 0x228c3b5410780b6 0x41c04380850f6e)) (q (w 0x1d2a083c0cd0e52 0x3abc0d642dd8652 0x41c20a82dc8653 0x41a16ec7d50fba) (w 0xb74042876b082a 0x33439487d50fba 0x2bac76a87d0820f 0x1f4c3c487db00f6))) (q (q (w 0x3ba43f383dd0a16 0x282429a86890fc6 0x15743ee87d50ab2 0x12e407f864e85bb) (w 0x38047998b9309ca 0x1e243ed8be307a6 0x110c220874b0fa6 0xf7422380cd0e52)) (q (w 0x3ba43f385270fae 0x282429a86890fc6 0x15743ee87d50ab2 0x2a4c3c540ff85ba) (w 0x21c3db8b551856 0x35432742dd80f6 0xf4c23c8ec51216 0x11042218e01027a))))) (q (q (q (q (w 0x1f5c3f180ff05ba 0x14d4223868907ba 0x1f9c2858a090a4e 0x1f6c77485590aba) (w 0x1f543ee87d30f12 0x326207fc0cd0e52 0x4f670087df1496 0x10b416e80bf0fae)) (q (w 0x4e43f184470846 0x41c4c284e31e12 0x1f543ee80ff00b6 0x395a07fc0cd0e52) (w 0x1ca2083c7e30b3a 0x64c3ef8107019a 0x41e02d87d50fba 0x1ca44cc8f091d5d))) (q (q (w 0x2e43ea87dd019a 0x2a2a09cc0ff0ed6 0x15943168633062a 0x9c2788ac10e06) (w 0x2e1c22080cf02a6 0x266445a8f711106 0x1f4c3c487291ee6 0x33439484550172)) (q (w 0x1dac3eb81390fc6 0x41e083858301fe 0x41c293805b0aa9 0x22d451a84408273) (w 0x1dac05c87291ee6 0x41c066852701fe 0x3012083c139088e 0x1f7445a8a790296)))) (q (q (q (w 0x3dcc39480b90faa 0x4e607f876b019a 0x3d4c0c9c42d0d25 0x10b409e42dd871e) (w 0x156c3f1844710ea 0x3dcc27087291e12 0x3ebc3eb89850ed6 0x41c09c87dd0faa)) (q (w 0x4f6066855901fe 0xfce3ee87d51e11 0x326422083fb0ad5 0x3dcc22a8b330fbe) (w 0x14ec29c83f30fc6 0x1ca407f876b027a 0x1f547d787d7019a 0x4f608381390fba))) (q (q (w 0x1dac05c8f730651 0x33609e80cd01fe 0x251207fc4471d95 0xa0e141813d89ca) (w 0xca62fa85310d26 0xad41678f1d00fd 0xe4e1c98a7287e7 0x139441543298652)) (q (w 0x19cc264873307e6 0xe4c2fa868f0c8e 0x4f21f9c393027a 0x14ec1c983f305ae) (w 0xe4c14185f50d26 0x329458a876c827b 0x7b412a8c388507 0xcd466983328727))))))))) (q (q (q (q (q (q (q (q (w 0x4c71e87fe87e7 0x12fc14343f5801a 0x348400e8c071c7e 0x398a00ec391008a) (w 0x1912143ce5f0f62 0xa1c237847905fe 0x142c00e85e90d0e 0x281450d85311eba)) (q (w 0x767b18889002e 0x1ce16b80730191 0x1cc00a82d91ac5 0x286c5e78045003a) (w 0x5c4448a051ec6 0xe4095401d8a7a 0x301c690861507f2 0x323c01ccd3b028e))) (q (q (w 0x114039801d05b2 0x504018879a828f 0x2d0c063818d00de 0x71c7b18045028e) (w 0xfd41e38889179e 0x51e29e853f003a 0x19643f682fd0c89 0x323c73b8dab02aa)) (q (w 0x294456f88e905b2 0x1cc0e38147097e 0xfd41e38bcf008a 0x142c4448f631eba) (w 0x14fc298853d003a 0x1c5432a8672828f 0x112423c84710dc6 0x2ef41888ecb1cbe)))) (q (q (q (w 0x1dd43b787770cee 0x12fc44483dd0ee6 0x14c428588e914a2 0x14f43b8853f078e) (w 0x3c2c0544287828e 0x31c0c6806f175a 0xe45de40c98192 0x2f3c02282870192)) (q (w 0xf1c00e88891ec6 0x14f429f81470ee2 0x73461d401d940a 0x3264a18c768073) (w 0x13d4279815710cd 0x11e44138799097a 0x132c26784c5102e 0x14ec28585310b22))) (q (q (w 0x14ec29885910072 0x205c5098df48073 0x2e401c812f039a 0x14c42c88e1f0192) (w 0x1ffc71740398a76 0xe47b18f5b086a 0x151201cc53b0a62 0x126c31640c9872e)) (q (w 0xf9c1e7412f88e6 0x1f8c29683b2828f 0x16c3ec80b90c12 0x142c3eb8e33097e) (w 0x1f6425f80b90a9a 0x2a0c714415780b6 0x1f5425f84eb02ae 0x2b8449641578fba))))) (q (q (q (q (w 0x1f6455489f10d22 0x19d20c6c50b00b6 0x1f4c3c487db0916 0x6343e8850f0aa2) (w 0x1f642a689a30fce 0x1f5c05c84bf00b6 0x1dac0e08342831b 0x1f6c25f87d7031a)) (q (w 0x1f6405c87d30f12 0x55c3f1418d80b6 0x12fc02d87d90c12 0x3e20abc18d0172) (w 0x16c274853f016a 0x12fc2a88ad102ae 0x1f9c02d87d90172 0x38743cd405b948a))) (q (q (w 0x37b205ac0a10146 0x2a4472140f98172 0x25dc3b141578212 0xa1e24f8488831b) (w 0x1e6a16bc1751619 0x1e3a17fc019039e 0x28c26f43b394da 0xfe625f8a90879f)) (q (w 0x108e62781e31735 0x2e43ec899f055d 0xccc51e8ec68857 0x2b1c1c487970802) (w 0x1c4c1d683ab03f2 0x278a217c1fb03ba 0x32e40b880e9054e 0x3a616b8351085e)))) (q (q (q (w 0x15fc0b88acb1899 0x97c7018c4703ba 0x84c10e859701d2 0x3a633488a305ae) (w 0xb5c0b88b99155d 0x25045cd442f9c06 0xf3c21781e103c6 0x19a416b825f1c06)) (q (w 0x10d61518f54885f 0x117e76384010e25 0x11c60a581711196 0x142c38987c30f2d) (w 0xe241b78d6b05f6 0x2e1c1ed8b7888e7 0x1c4c5c5879703f2 0x28c03d85711d4e))) (q (q (w 0x296c2aa8b3a8913 0x174c223850b0c42 0x11e47948b870f62 0xf6c1c78a8e8917) (w 0x12a62b88dc1093f 0x122c2b8849f18f9 0xaac12084730952 0x11c404f807b086a)) (q (w 0x10d633482d70146 0x11c421a89290c4d 0xb5e33482d70146 0x2baa21aca550561) (w 0x1fc074842f05ae 0x189c6a0879681d3 0x2c1216bc4711142 0xdbc17082d7002e)))))) (q (q (q (q (q (w 0x3a4155825f08e2 0x375216bc0a10146 0x28da16bc2d70546 0x19a40b1837513da) (w 0x189c1c38488885f 0x122612f83670142 0x391460f86cd1e89 0x6d446480db1ca6)) (q (w 0xe64426839b002e 0x97c15183670912 0x3a416b8377085e 0x351206dc09f0142) (w 0x1ed216bc289183e 0x2b2c6cd8c7d031e 0xddc16b847116ce 0xdc45cd847085af))) (q (q (w 0x165c2ca82d7171e 0xa9c10980a10146 0x36e07480db054a 0x3a62b286dd0bc5) (w 0x1fc06dc0db15d5 0x304431a883a854b 0x206c2bf83c30af6 0x1efa217c44705af)) (q (w 0xd543f844718212 0x11e47628d931216 0x29ec1bb85271036 0x7d40f887b5108e) (w 0x1572244c50b03ee 0x327433984bf085e 0x7d40f8848909ca 0x10ba245c52703ee)))) (q (q (q (w 0x10be25f855d0a4e 0x11a47dc81151de5 0x330441f8b5f12b6 0xefc11387f1123e) (w 0x7d464e88050afe 0xddc3ee81f703e2 0x1ed4245867b085e 0x7d42728c9d0a16)) (q (w 0x122433381f703e2 0xe64741883e877f 0x139464e891f085f 0x122e0fb81f103ea) (w 0x20043ce87bb154d 0x1a0c24584cd085e 0x142c3da83bf0d0a 0x7c40fa84e5193a))) (q (q (w 0x122433387dd03ee 0x2d7c4e18b3c877f 0x11e458887f1054a 0x19ac0fa81f103ee) (w 0x3f543da442f865e 0x7d40f881f7077e 0x32744e1891e8913 0x7d40f8848909ca)) (q (w 0x248a244c3bf03ee 0x327416b83d113c2 0x7c40fb86670cd2 0x111c1df83c503ea) (w 0x20fc2bf857d0c36 0x22343f8448b8912 0x10fc7c183fb145e 0x7dc16b83d11666))))) (q (q (q (q (w 0x186c22381f503e2 0x307c15a857f0afa 0xf2479c807e85af 0x110421f807b010e) (w 0x248c45b83fb0b96 0x15fc1e283c30af6 0x20ea1e2c4e5088e 0x206c608842f1ab2)) (q (w 0x20dc2728847078a 0x1ed41e1857b05ae 0xefc0fb81f503e2 0x11a439b8447183e) (w 0x20fc2bf857d0c36 0xb5e24587dd0912 0xb5e16b853b1175 0x336403d89ab0e6d))) (q (q (w 0x10044df8779036e 0x307441d82d71052 0x142c3f8818b1036 0x15fc2c0868f0a62) (w 0xafc6be43bf9176 0x6dc03d8887056a 0x1fc69c81550ef2 0x206c60e883b077e)) (q (w 0xddc3f8818b0a62 0x22ec2bf85810d1e 0x16041c7868e8317 0x35ca0c5c18b0afe) (w 0x374441443bf8baa 0xf0e2238d8d05ae 0xf1616b8f7b1051 0xf265a685a10ce1)))) (q (q (q (w 0x19ca1e1c3c30789 0xb5c27288471c2a 0x7dc0fa81f10316 0x3c408d81428317) (w 0x30341828719069a 0x73c3ac8c9b19be 0x7dc4738a05039a 0xb5c41481f503e2)) (q (w 0x1a5a0c5c18b0786 0x149c5e841f18a16 0x7de25f84ae83eb 0x3c6a16bc5271171) (w 0x1e6a1a6c18b0ff2 0x132425c43c39c7a 0x10be43d87f6878b 0x242a244c87b0efd))) (q (q (w 0x92c739448b85da 0x19d43248e10893f 0x350c3ec44a98ce2 0x55e0c681570172) (w 0x6361e0840b1245 0x22ca1e3c18b078d 0x62c49544c58316 0x133e0c588be8997)) (q (w 0x261226fc18b0d11 0x62c00a44e18316 0x2e0c5800a802b 0x2a0a271c18b1399) (w 0x62c50644e78316 0x143e0c58a4089d3 0x286a184c18b0611 0x62c3d245358316))))))) (q (q (q (q (q (q (w 0x14fe0c58afe8a7b 0x2f1a2b5c18b1761 0x62c5b6457b8316 0x15fe0c58c4a8afb) (w 0x34122c0c18b1845 0x62c67545958316 0x173e0c58c828b2f 0x17a2f1c18b14ed)) (q (w 0x62c628405f8316 0x186e0c589548bff 0x2f3a313c18b1411 0x62c00846898316) (w 0x11960c584648023 0x229a347c18b19d1 0x62c62e46978316 0x1c560c58f088dbb))) (q (q (w 0x3c6a38cc18b1a45 0x62c4ab47378316 0x1de60c58eb88eb3 0x2d3a3cec18b16f9) (w 0x62c62647a58316 0x1ee60c58f608f6f 0x129a3ddc18b1809 0x62c64544a78316)) (q (w 0x1f760c58fae8f87 0x17aa3f8c18b1ebd 0x62c42045eb8316 0x20160c58fba9003) (w 0xfaa291c18b0a45 0x62c2fb43eb8316 0x14860c585208bef 0x12b240dc18b1a6d)))) (q (q (q (w 0x62c3d744ad8316 0x1b360c586cc8f5f 0x2bca20ac18b0829 0x62c05e48298316) (w 0x1d60c58074817b 0x143a05fc18b017d 0xedc1e083bb0c4e 0xf064768c188317)) (q (w 0x124406b89ff08fd 0x2441e887bf097a 0x11fe0d681a9009e 0x20de1bb8efd06dd) (w 0x35b241dca250885 0xdac63486750b0e 0xcbc3a18eaf18ea 0x4546a3483f97ae))) (q (q (w 0x21364dc83369083 0x219e1848169032d 0xe6c15a83771001 0x3e9c0dc4871873e) (w 0x351c07d83a10746 0x140a1d1c8410ede 0x1f4a3b7c5250c82 0xac2420c3a30cce)) (q (w 0x33bc0d6487385a6 0x19b425b4875873e 0xe9c1d0862d10c2 0x19a44038841074a) (w 0x11b21d0c3a30fa6 0x1cdc16e855b0e2a 0x155216ec53b12d6 0x54c0d543a38d0e))))) (q (q (q (q (w 0xe1c66843a58116 0x1f4e1098872874f 0x6aa403c6890c41 0x210603d809d14ae) (w 0x1fda430c2c918a9 0x1aac1b64873850a 0x19cc32687068d57 0x149c2af489d8cea)) (q (w 0xadc15c86a89143 0x24c45658010914b 0x1a4a453c25f0582 0x7b477c48b389fa) (w 0x1dc40df87509177 0x231e00b83f4917f 0x239e3ff81cf0e5d 0x33e2474ca810fa9))) (q (q (w 0x23b67018b9d1d46 0xe12477cf9b16c9 0x1fda495c2c3058e 0x1a624aac8591126) (w 0x255e1d08093011a 0x9041a9836d0fed 0xc4c55f8957053e 0xccc1cf82e101a2)) (q (w 0x1eac3f18ea9066e 0xe6c1bb887b107a 0xe7c14a8ca4930b 0x34c24cbc115035a) (w 0x109451c459f8b3e 0x111405780b0884b 0x1b6a057c401170a 0x13cc27c804f14ca)))) (q (q (q (w 0x13342618935088a 0x1e8a058c3a108f2 0x1b6e0ea81db18e6 0x267e1d28cf10ec1) (w 0xe842a8854d089a 0x109621285ea9387 0x26f22f5c3a113e9 0x332442c49cd850a)) (q (w 0x20bc0e3839b06fa 0x5a4281877f0a4e 0x212a4f0c7f7090e 0x13443df89e389ca) (w 0x6d407d8b570ebe 0x18da4f0c9e102d2 0x5c004888b12fe 0x5a4243850913c2))) (q (q (w 0x5a40078b73001e 0x1c242d3497f890e 0x12ec21d855093c3 0x14bc19d875893db) (w 0x5c58580df1b4a 0x332417c8009001e 0x140a17cc0ed02d2 0x37c0b489710eb2)) (q (w 0x2400780171616 0x25fc185831b01da 0x379c74842f985f2 0x140c2858527105e) (w 0xbe617c80ed02d2 0x71c185c1f5105d 0x1d660da831b8efe 0x27524b8ce8f00fd)))))) (q (q (q (q (q (w 0x2a024fac97f121e 0x27d24fbc77f1f3a 0xbe43ac830105f6 0x240078b0b01da) (w 0x27da4fac01702d2 0x27d412f807f036a 0x2400b8b0b0eb2 0x3c5b983010fc6)) (q (w 0xbe617c816901da 0x1d6600783011399 0x30d24e6c88710a1 0xbe41b749f59c2e) (w 0x27fe48789fd82d2 0xc6a185cdbd0615 0xc2e4ff830b1192 0x5c0a0882913e9))) (q (q (w 0xc6e021897f02d2 0x319407080e7071e 0x1dfc4fe8ee70ebe 0x5a41858aaf00fe) (w 0x23261c389fc9053 0x23246cd825b06e9 0x3d1a414c1691052 0x24f2464c9fd0716)) (q (w 0x1fc03d873d0426 0x4544fb81ad1332 0x32ac3af493d8efe 0x24f47db838f0636) (w 0x45425e8dc31192 0x1dfc41487590fc6 0x39c23789fd06ee 0x6d40b4830b01c2)))) (q (q (q (w 0xbe40b4830b01ce 0xbe62b1885081c3 0x1d2185c1690e31 0x31dc3fb4075817a) (w 0x4544bf80e1017b 0x120c1e3431b8efe 0x5c1848503031a 0x120e3348258831b)) (q (w 0xc2c417831b0fc6 0xc6e0b9830b8012 0x5a40da80fb1bf5 0x25fc07087f70636) (w 0x13b4257431b8616 0xdac2728dc28eb3 0xc6c410875f18d2 0x20a61978cd70e8a))) (q (q (w 0x6d2464c6670fc5 0x30943f1493d82be 0x81463a48299052 0x2bc40df890e92ff) (w 0x2666414877f02ce 0x19d41b5858713c5 0x1cf434784bf18ea 0x26643fb8f51037a)) (q (w 0x1dfc18d8821002e 0x3edc0d645879052 0x1dfc08a8999810a 0x1d7c2cb88290e7a) (w 0x1cf22c3c0170b0e 0x161c46449e398fe 0x1d7c2cb89e28b0f 0x1dfc466801712e6))))) (q (q (q (q (w 0x1fdc18d88211052 0x25ce63488209193 0xc6c07d811d0ebe 0xa1c0ca49e38b0e) (w 0x1d7c078807501de 0x278c475873d144e 0x1fc410801708f2 0x23240b38301050a)) (q (w 0x20a43bf85870636 0x3be00b859680eb 0x1d40df875f1f6e 0x2cf203ac8290efe) (w 0xc6c41084bf08f2 0x1d43f188290efe 0x266439e41958b0e 0x1d43f1811501de))) (q (q (w 0x1f8a077c8290efe 0x1cf40de80751d0a 0x20a43bf80ef0ebe 0x5c0ca868e80eb) (w 0x2924576407580ea 0xe844cf40ef8802 0xe8448041959996 0xa1e1d08724837b)) (q (w 0x122c3c3a10d3d 0xe8435240058742 0x1a961d086a68d3f 0x1472353c3a11389) (w 0xe8436f451d8742 0x1b8e1d086e28dbf 0x1b92392c3a11185 0xe8435e46e58742)))) (q (q (q (w 0x1a661d086988d7b 0x1e1234ec3a10d39 0xe8428d47858742 0x230e1d08ac08a37) (w 0x2aea464c3a1154d 0xe8412849018742 0x7fe1d081fe84a3 0x1c3a4c1c3a11305)) (q (w 0xe8465e470f8742 0x236e1d088da9333 0x33c2047c3a1011d 0xe8447e499f8742) (w 0x27161d08ce091fb 0x5722f2c3a10bc9 0xe84514415d8742 0x27de1d08d4e93c7))) (q (q (w 0x56a0acc3a102b1 0xe8450e415b8742 0x13561d084d493fb 0x35a24ffc3a11da9) (w 0xe8414e4a058742 0x28261d08f4a853b 0x331a506c3a11e69 0xe847e84a1b8742)) (q (w 0x28961d08bf6943b 0x2a2a327c3a10c9d 0xe840404a298742 0x22c61d088b08103) (w 0x35ea0a2c3a10289 0xe844064a2f8742 0x1d861d08760901b 0x3a4a47bc3a111ed)))))))) (q (q (q (q (q (q (q (w 0xe840e04a358742 0xe861d0847e8383 0x1f8c03f8ea9066d 0x28f61c1898288ff) (w 0x1a23d7c7f90f5d 0x324c572406980da 0x1cb60cf872c80db 0xe741abc3570535)) (q (w 0x12f2522c1ab1483 0x3ee44444a4988de 0x215444987f49497 0xc6413a8706949b) (w 0x19d4672839f089a 0x29460e38f7b0ce6 0x1c92534c60910b1 0x71c4194a6f8d32))) (q (q (w 0x9cc1284a738f06 0x9ce2008aed0b76 0xa6a53bc90d00fd 0x3dea53cc2bd010e) (w 0x18ac25c4a8388a6 0x424315c673066a 0x27b64f681ac9517 0x6fc2ce8cd50ec5)) (q (w 0xe7c1cc897d1966 0xafc66e807e9527 0x25f2549ca93056a 0x3b9c3a64aa79f36) (w 0x2745744aa98eda 0x1c2b78b9a955b 0x2aee29d8f6a956f 0xc8c193853b0d21)))) (q (q (q (w 0x66a560cabb068e 0xc9619183250a72 0x3e243f9881310e5 0x14e67de8d671696) (w 0x14e4409cd8714ad 0x184192834705c2 0x1ec0058ac11f22 0x28c6bf809d005a)) (q (w 0x15f412b8241122e 0xc410c8669000e 0x41438f4061956e 0xe7c42982c9035a) (w 0x10c41a58a571db6 0x27403d806103de 0x2401882190146 0x32547b44061956e))) (q (q (w 0x3f2c44987eb0fe6 0x10c41a58a57064b 0x1c54192453983de 0x109429c800b1026) (w 0x245c2be825700c2 0x8640068009000e 0x19a4051809d005a 0x1863338031156e)) (q (w 0xc963958c951d75 0x2d2c3a089890ec5 0xd3c5b88241064a 0x14e663682aa869f) (w 0x210419283550735 0x2c1a58a57069e 0xd3e051809d154e 0xc94409c8930e81))))) (q (q (q (q (w 0x2d241a4886114ae 0x18042e483fb069e 0x864553853904ae 0xc96051809d00f6) (w 0x3724005834b1bf9 0x27419285f10a4a 0x19a403089170f82 0x28ac24643258cce)) (q (w 0x1e4293819c869f 0xd1c21881f3063e 0x1f0400383251656 0x8643348061122e) (w 0x2404e86670062 0x1d6c7a78b20833b 0x6b40d581050296 0xabc74f8e0e864b))) (q (q (w 0x1c5452b83250e86 0x18400680090a4e 0x28c3338669033a 0x2a051c07b013a) (w 0x32a471187b90d56 0x318c144419d8432 0x199c5b8800b148e 0x274018819d12b2)) (q (w 0x864051825f0556 0x14945448bf0864b 0xd1c48b8289069e 0x6744ac83250cd2) (w 0x28c12f86670556 0x24018809d00c2 0x8cc00840618432 0x2f4a051c2b10862)))) (q (q (q (w 0x19a4333819d9526 0xd24191832712de 0x2dd40518959185e 0x8641588009000e) (w 0x14844b7819c8467 0xd1c3338d15063a 0x30bc00682330cd2 0x1c5ba80a312b2)) (q (w 0x184158800910ee 0xf44b3419d8432 0x3e441dd83d90076 0x2dd405189590467) (w 0x19a41588009000e 0x86403088770ade 0x7bc1a38abb033a 0x240038b750146))) (q (q (w 0xc7610c806110ee 0x8cc6e48039073d 0xc741a4856f0cce 0xad44ac819d0cd2) (w 0x1c5ba80a30562 0x2410c806110ee 0xfdc1f6803a833b 0x3e1c119c55d1376)) (q (w 0x199c1588669122e 0x1c5410c8061033a 0x256a18ec19d001a 0x155472885c514be) (w 0xec291804a8647 0x34191846307b2 0x19a455681ef0566 0x1c5ba80a3063a)))))) (q (q (q (q (q (w 0x86403088770012 0x10201dc19d0cce 0xd242708347063e 0x186c1198219001a) (w 0xc744c6803b0ef2 0x24051819d0cce 0x1c43b8b75001a 0x37fa01dc21900c2)) (q (w 0x18421a4041897e 0x1c643a9404b8432 0xdf41af814b02aa 0x25f40df874d0ec6) (w 0xad415982410096 0xec09181270562 0x12e10c806110ee 0x25ac00883911a49))) (q (q (w 0x295c01c8ee91abe 0x12c0038b75073e 0xac415a81270246 0x86403088770076) (w 0x1541ae403b8cce 0x165c3af404b86b6 0x3edc0e381bf105e 0x1a82030c77f101e)) (q (w 0x71c3bf40a38d32 0x8ce7508598833b 0x1db2159c09d1d19 0x71c3c1431d838e) (w 0x5a418485068647 0x38f20b4c3b9077a 0x36fc0628f0300de 0x1be2a188890566)))) (q (q (q (w 0x33cc191898f09c9 0x1d9451f40c585a6 0xe6411384490ca6 0x2dbc33989a506fa) (w 0x5a418e8e690a22 0x25dc05c848511da 0x2dfc11f83230696 0x132411185b30c06)) (q (w 0x2746df82d30086 0x22241e882b30132 0x3160628dc50a86 0x22f40728aaf1b49) (w 0x38fc25284e7023a 0x47607a83b90292 0x474116823b0189 0x11840f7809d0566))) (q (q (w 0x22241698dbf0086 0x25dc46d40c58a86 0x13245b789a50eca 0x215c5bf414987a2) (w 0x52405c416989ce 0x123c0638d5f088e 0xee407a81690646 0x150c444804308c2)) (q (w 0xaca184c2d31b7e 0x3714184809d023a 0x11840f785ab0476 0x22241698dbf0086) (w 0x2ea41ca43238a86 0xb4c0f681ef10ce 0x3120f6c3b9077a 0x47411681ed081e))))) (q (q (q (q (w 0x7bc04e80990566 0x10c23080f502d2 0x36fc1dc888905a6 0x371204cc3230a86) (w 0x26604c87d30612 0x22241fa868900dd 0x358c1e3406f8a86 0x26403780170d12)) (q (w 0x22246df804308c2 0xf1a037c54305a6 0x5c08d80f11d86 0x1bf41d984e48133) (w 0x22b2062c4bf0f7e 0x31477480f58dfe 0x192445640c58f1e 0x26f4683811d8ce2))) (q (q (w 0x203c17085990b36 0xad415f81fb066a 0x336403f829b053e 0xeb456383a903c6) (w 0x5a60db807b0756 0x1dc20f6c5d51e51 0x8b607d81150376 0x8b4159c14b14d9)) (q (w 0xbb412081fb0672 0x18542e4422d83be 0x8cc2cc890d0562 0x8b41d583a9076a) (w 0x1e2c27281df03c6 0x226c08e422d8f1e 0x8ce0f183ab0b36 0x4543b88ced1715)))) (q (q (q (w 0x166c3c7870118ee 0x9a409e811c8613 0x16642cd83090466 0xea40f1822d054e) (w 0x9aa08ec32f03be 0x78c08e822d94ea 0x1f5208ec1df0756 0x77c08e82338cd2)) (q (w 0x16c42cc411d89ca 0x87e12f889b043e 0x6a2135c50b1d89 0x3ca2153c53b07ea) (w 0x4541538ad70ba6 0x9043c586f50e26 0xeac33481ef043e 0x78c0ef83b50752))) (q (q (w 0x52c1a888ab023a 0x139414780db18f6 0x19a40f7821f04ce 0xed41d483ab023a) (w 0xa9e0f981e303be 0xbf41b4894708e5 0x78c0f7821f054e 0x77c1d583a9076a)) (q (w 0x2f9a10fc11d0cd2 0x2a3c4f784bf1c56 0x8ec11e81150972 0x166437a812b0b56) (w 0xa3c701821301b6 0x1e2c1db83a903c6 0x36e0fc83b90cc2 0xa640fd894d0c19))))))) (q (q (q (w 0x226c2e98701057e 0x36c03f84cb0b92 0x139433084791122 0xee41d481e30482) (w 0x77c3cb811d0756 0x170a06dc21f0cd2 0x1e6c4a3814b1c82 0x36c56387f90dea)) (q (w 0x4740ef83ab075a 0x251a06dc6690f16 0x84e0ef811d02de 0x139408a84c91521) (w 0x1e5c334878b0f36 0xc7c0a1421f8426 0xddc1b78b91061a 0x1924762814b0d06))) (w 0x45474f875107f2 0x22b408e81df0256 0x67c109879701b6 0x95c6690f16)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1522279352253988871),(2,1805962143481282566),(5,98967590600839),(8,810744151738220686),(10,98967590600851),(12,657604719695413264),(14,9335137991967364071457),(27,1058448728514551943),(28,1139532211961094177),(29,1058469619772547207),(31,824251650810216583),(32,1035947775626207254),(35,409860004838105110),(36,114910240563337),(37,32989308665867),(45,119309226369078),(46,66498963705999737104793746),(47,8892317028063934292107),(48,131951999451169),(52,66195625441946408410243206),(53,4697825302),(54,8633913992795529773191),(55,72846451389718905391685665),(56,6913007638),(57,1085481871016599688),(58,131956496031856),(59,626463854249141467536410763291),(63,1425454),(64,117570212826463366564462609),(65,139102985584672),(71,14942074387581001416719),(76,596751179531057170876994838664),(81,247603725516224686323537100806),(82,86871284777103),(83,648596970684858415),(87,58829979566097),(88,284756435538836109223329415174),(90,8264929562377642434593),(91,1053968762749452302),(92,12214255649),(93,6899870500373311791134),(94,8855274888140710928406),(95,123709756555423),(98,4564002718647124327661292182781974),(100,4243016879571070214177),(102,15100985398),(109,9335092926828998901894),(112,1080984319642722416),(116,33853944816855327812714540),(117,9003029042994028437618),(119,110016824881923523582058572),(122,76167713706561581011517466),(123,8117526762519073603724),(124,1080987068085764150),(127,14026547292),(129,265742616732360726),(131,123707272880182),(142,8523233525602546958470),(149,571979985115705052347377614879),(151,63228496027733),(152,1085496718316134573),(153,15053056623987235405842),(154,1135007165615357984),(156,123707541864502),(157,76473450479729096623521907),(158,139104395567159),(162,168799163856272483143475468774585410043938),(163,56631426162761),(164,47757182024720373359706167),(171,76170591758951444411998296),(172,14942272559708702466054),(173,17530678898131968718880774),(174,27202970916778938684489734),(180,21102604466179399604452796660932531104189392437270),(185,120408805466259),(190,986391132329042035),(191,66498963705999737104728202),(194,96768432128015),(196,138550948839478),(197,16175079629),(198,8670956112923382145139),(199,563013182924087356),(201,1139531666031222972),(202,2028481148843671267346272359800855),(204,517976086736068646),(206,1080950779504500769),(216,716157013214765191),(222,264949393471234821048244518918),(224,2332724721747608004240888501108767),(226,53332488216593),(229,53332219731985),(233,80273610948643),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(246,563012083009675306),(248,1139544861982556253),(250,123709756686523),(251,14563467346),(252,107214464712872),(255,255045873156951779398740230154),(261,10847144907794660253702),(262,10847144912192706764806),(265,8523382144390250184838),(266,824256599686324359),(269,100617059360865),(271,69823730994285666609709087),(272,1035927981128999046),(275,68726725247035),(278,8338838150707705897098),(281,15503745078),(295,58830449238027),(296,17531121683048928624328710),(297,10994736881380184383498),(300,1080990366688133217),(306,8707921672960638042284),(307,1053937981860438154),(308,1053944578930204810),(309,121503753134106),(313,264948790447220592726694248454),(321,837756399827476518),(322,1080966727188471920),(323,222657816240204),(324,9298240006267967332527),(325,14026596366),(326,959382729375531144),(334,247605841542273417491121324046),(338,8523238029752802369582),(340,418884798493450254),(342,792729752825872427),(343,139102985125913),(345,698121168120897578),(349,62129655111721),(352,1058448728514699406),(357,97315168149536),(363,15101288643),(366,1139534413803511961),(372,4612203994514123972699),(377,11289668611578937106450),(378,11289920815357093109778),(380,8855491060922825105507),(382,102816485367922),(383,8264798949741574537249),(385,102816619585650),(386,126456119214177),(387,102816350888050),(389,1080984317696565360),(390,819754100241612915),(391,837768498751094899),(395,16980385824),(397,131956093378672),(398,837756398619541537),(400,819742003801415710),(404,139104395944109),(405,563013182924087388),(417,8043600158138682769478),(422,1139534415480955025),(427,2250768515762013560846),(437,4698071065),(450,307039355139028688265558687778),(454,1139543212648243352),(457,8486344547104082747565),(464,34458186293638775955513366),(465,9335156013512968044752),(466,50029926801419),(467,102816485163155),(479,4612203994514123972650),(480,76171219020333935068840108),(481,8264852994036614610977),(482,6510231574),(483,116561924391106),(484,123617277264088448836583456),(487,1040427732599824519),(491,8560329705973458714759),(493,1085494518957334697),(501,76473413581746696768422033),(504,131957033541800),(505,10847144912743133724712),(506,1008913529519095841),(508,119304729878550),(515,563013182521303071),(516,12175328519691929477130),(519,119860459298954),(520,128656552321162),(521,128657491845258),(522,68010158004614959843238040),(529,581901641973834159522176966794),(530,1139543212648317146),(531,8855504637149830373548),(532,1013396787845799966),(533,9335061407675028258841),(535,1080966169043001376),(559,70727547518295753483837466),(560,1085480221950484616),(562,1139534415279964305),(568,56630754861081),(571,6494042107106497617975),(575,8855473083362115977238),(576,120410819158130),(577,131953677353057),(579,120410684416114),(580,1080950775141892126),(581,563013180843319351),(582,116562393710707),(588,1675407238754009140),(591,3948067134974747598862),(595,1103505618529640563),(596,138553498427496),(597,1139539910891774067),(598,8892344040315849678878),(599,6912933970),(602,57179369824294),(610,1139534415615557826),(615,1139532216458084546),(618,15052993577442018426905),(621,1085491219214647472),(623,1085491219483205826),(624,1013429226861772953),(625,9335151509363584729282),(626,1892466),(627,9335137998014409965762),(628,76473450479742294186164418),(637,792729753027223687),(647,1085491220020101314),(653,30226687684112130608037960),(654,37480390175752495332687944),(656,1013430325701976209),(657,1085491219952844953),(660,1139540462795399282),(662,1139543211574403187),(666,139103053611202),(667,1139543211977056371),(670,98968060395688),(671,9335038905077571535002),(672,873792346625630342),(674,4243021385370123509807),(677,3579078226249826041926),(681,4243233054552609906714),(683,8301971640721771012122),(690,194620672491619),(691,194621209362531),(692,194621209395299),(693,1013426478418247825),(694,73753109108662251763974322),(695,1859767),(696,15705333875),(701,8892344074404938547394),(702,1058465771481809034),(703,842273747646120104),(704,8892393593657189851303),(707,1787947744971800582),(712,123155503128600),(714,1013430875457790097),(715,123708078497937),(719,63778587426889),(723,13282160193960348811304),(726,5866762756954025672728),(727,128108541313192),(730,37783212025555049519997010),(737,30238717501466),(743,98967590625448),(749,284756435243629658348332335110),(751,563013732679770189),(752,76473192009122789901680778),(753,120410080870554),(754,37480722275694266527842348),(755,13429788193594314162220),(757,30226244885682719197118474),(758,1085496718249025709),(759,1139544861915750605),(760,1139539913509036205),(763,626471413245788021328593789104),(764,1035927980054814774),(765,100615985438855),(766,255045874817356898918243418118),(767,6936818041063652671602),(772,62128917250080),(775,62129655382063),(787,123709890822338),(789,63227824627734),(794,58830785044560),(795,68312389427989571186147442),(796,68727195058226),(797,9335115471769533120691),(798,15235440754),(799,15235178610),(800,14161436786),(801,124808731189362),(802,1099006966033170546),(807,170160293181962034983775755310433935966214),(810,13724936101522781667380),(811,139104664330354),(812,139104664068210),(814,68727060521001),(815,1103511663695790195),(817,16443482301),(818,8264852962146884255774),(819,1499250),(821,15436529779),(828,4612203991214985011282),(836,1085484072456175761),(837,9335115471219240378523),(839,123709555228817),(843,1139543211977146562),(844,1751918947952836614),(845,14698143879),(846,1769933346462318598),(847,1823976541990764550),(848,14315123789751604543522),(849,2312442300355490579888528234397714),(850,1841990940500246534),(851,2515298597342020327989539324428360),(852,15089887040847405711394),(855,63229502775399),(857,3318049),(858,3350817),(859,14499591230488700059682),(860,277331515939561726010775109666),(861,307039355139028687715802873890),(862,1769969634775760968),(863,3187043),(864,96217939001483),(865,3186983),(867,3186987),(869,2271877479334687806636249575604240),(870,1085491220087062704),(871,3186995),(874,3350835),(875,7785554023),(876,80273610948709),(877,1884195),(878,986391135013650600),(879,1787984033285242952),(880,3318091),(881,1824012830304206920),(882,1837523629186318408),(884,3318099),(888,3187027),(889,139102919286962),(890,711649014735487006),(893,6241845333),(894,1035908187906162790),(896,1080944184179867760),(899,277330306866150144393750085666),(902,8486511180288684195887),(903,33853944816845430664527916),(904,1382798666589732142444542366306068702817484834),(905,1053922586415644778),(906,132506252230809),(908,15101288602),(909,15705358563),(910,2176927492972508094490),(914,1747451636638908488),(915,12470512453669106647110),(918,995374690136760351),(923,1139534413803233425),(927,130300517253179),(930,1080963976328511511),(931,684627416971264024),(932,981868289368571926),(935,15502893139),(940,463921895017480267),(944,14315123814493904920648),(947,409872651034083359),(948,132506990739537),(951,9335065931621728469106),(960,67707889363445742870134839),(962,37783101277528365172490274),(963,71031291804385585078034547),(965,819735405792378934),(967,837749804301860922),(969,222109000089699),(971,981864992377716826),(973,1008886590141939808),(974,72846082621489861283414185),(975,114906146594907),(976,76171219020333936612573384),(978,70729023460508926341406892),(980,15101198429),(982,481935193411117087),(983,139104395993307),(984,58830046847058),(986,1135006073687965820),(987,98967590600871),(989,123709756555418),(990,2028466290842526529400892819693586),(991,6912933910),(993,76473229073769164979773555),(994,1053962721878720659),(995,76171182131347189529133243),(996,68727060889677),(997,517972787932651562),(998,11878760480),(999,1139543212648308937),(1006,123709756555451),(1010,1139534415481421978),(1016,1085466478256726191),(1020,139103322202307),(1024,1139543212648005808),(1026,8892393593657189851278),(1027,8892393609601316421777),(1030,2028389531003566467373077434023942),(1032,8670987639222432776239),(1033,1134986274894250000),(1037,72846082657523057020125360),(1041,120408268595339),(1044,131952066846832),(1048,62129319567377),(1051,842257796807712799),(1053,30226503176133495952130062),(1055,711652310115606558),(1057,842266599142613106),(1059,9297969755651815940211),(1062,87420704317478),(1065,1080950781651451934),(1069,852041),(1070,131953073455136),(1071,563012083009732650),(1072,7583555601),(1073,6980165667),(1074,9335137998014946844841),(1076,1035951067181686880),(1077,409860003831472150),(1078,1053962721878532243),(1079,8264979067335235330075),(1080,139104396075040),(1082,788221196402679830),(1084,463901001410535466),(1085,7583686688),(1086,10671513742),(1087,925769),(1088,15839617219),(1089,409860003831472142),(1090,7718191139),(1091,481917598943272974),(1092,123155906691105),(1093,7158178972145177116786),(1094,8389091376),(1095,8634062599486658658419),(1096,139104596893867),(1097,8389091360),(1098,68725986779167),(1099,1139543212648366288),(1100,7584022601),(1101,1139543212648317130),(1102,284760062722118820233354772514),(1103,139100771729562),(1104,123709756735696),(1105,100067303481398),(1106,15089887040847741313058),(1107,1058448728514576526),(1108,6913007698),(1109,85221144477754),(1110,1134987379708313724),(1111,837756952268292154),(1112,2109618216107070640640704792248352),(1113,9335115471219240435867),(1114,17594266632209),(1115,8634067138824843657331),(1116,14765744323),(1117,8671005642625155195053),(1119,107212988153889),(1120,123157516853302),(1121,14942272545964605792262),(1122,9335137998562622144688),(1123,123158389833761),(1124,37783248910037095853391906),(1125,842260551895662682),(1126,8855419042361449373723),(1127,96217938968715),(1128,277331515939638287204440408098),(1129,500184299868763656465291255862),(1130,1035947768780996691),(1131,8634112174264918368306),(1132,62129319755814),(1134,8633787858466026315806),(1135,2007257),(1136,8634112177563386011744),(1137,842269899086766219),(1138,1085497268004847784),(1139,123158389719073),(1140,878301985043111950),(1141,3154378769),(1143,1080950781652041758),(1144,94018915745931),(1145,120410617757855),(1146,14698438815),(1147,279804675123381625397900116002),(1148,1135037413930401964),(1149,102816753819802),(1150,247605841542286926641138581510),(1151,68727195140188),(1152,15089702383366206349318),(1153,7718240341),(1154,1135030261601239156),(1155,481917598876090382),(1156,1134993975368638494),(1157,68727194927154),(1159,1548320),(1160,8486322022507198136366),(1161,990912328639144095),(1162,56631425949743),(1163,15436898419),(1164,129207784136843),(1165,8892393616199057277072),(1166,129207784038539),(1167,7584145496),(1168,1139543212648317098),(1169,990912328773484659),(1170,10133889074),(1171,1139544862318485724),(1172,128657558593683),(1173,307043285586801987657675448354),(1174,134704738500723),(1175,139104060407989),(1176,842269349196808334),(1177,96218677321870),(1178,247615514018863101733507317766),(1179,8633913992245169840270),(1180,517946946456313882),(1181,134704335569011),(1182,10671538323),(1183,1085497268072161425),(1184,986391134678106271),(1185,1008889883105959959),(1186,1139543212312363181),(1187,14698438810),(1188,222108463186019),(1189,128100017651782),(1191,563012083009683516),(1192,131951059410991),(1193,563012083009585200),(1194,1135039059975864352),(1195,1751926095852224527),(1196,131953543487632),(1197,1085497268005109960),(1198,819734299166367770),(1199,119856968925274),(1200,1058442130840871051),(1201,87421510361227),(1202,16980385993),(1203,15101173912),(1204,842273747041992818),(1205,15101296841),(1206,1035907085977788447),(1207,1139544861244612796),(1208,129205165998112),(1209,8855419003328786538518),(1210,68726658130005),(1211,8389550168),(1212,247615513981974117185715519494),(1213,986391685037965471),(1214,1135009371282341918),(1215,56628540203033),(1216,1053968771272794192),(1217,31738103172507353634668578),(1218,1080990366620311584),(1219,132502963167313),(1221,1139540460647653546),(1222,1058469622188712051),(1224,1139539913509396685),(1225,62129655521327),(1226,62128917282848),(1227,30239724142623),(1228,14942425704640249831496),(1229,62129655578721),(1230,53332220125216),(1231,14351814606019314769930),(1232,120960977617043),(1233,563003285842886688),(1234,48383209693215),(1235,62128917282904),(1236,62129319985222),(1237,53331280142350),(1238,819738705199775887),(1239,14027415622),(1240,923349533773119624),(1241,8633923006042299809964),(1242,15101263953),(1243,62129319977034),(1244,10671472663),(1245,123709018407064),(1246,8633918497494601515146),(1247,414381198463688735),(1248,15101296721),(1249,2028481148239097677074515515138071),(1250,14351832620417824284678),(1251,10671570967),(1252,53331280257041),(1253,3691397145),(1254,72544182757539843632652302),(1255,986403780672577675),(1256,3691397151),(1257,9334894774494520754291),(1258,6936818044912748806259),(1259,123709823844433),(1260,9335133493865563725938),(1261,1139540463198052466),(1262,5906186247),(1263,247610677356250354299502420008),(1264,15053047625036465766440),(1265,2535588436399407120580972234022984),(1266,9335065914029274144883),(1267,9335151511563212128465),(1268,139103993299117),(1269,626470506330017337229587062898),(1270,436897544514297878),(1271,9335151511563212128460),(1272,139100771729567),(1273,15089999657227509891106),(1274,1135039062526025840),(1275,27202970916781138311790607),(1276,32040297801453765893636102),(1277,1053937981860438159),(1278,37783101205464172722520098),(1279,37783101277528365172482082),(1280,7584186385),(1281,10671538191),(1282,2515296122368783587787465577086982),(1283,63225878470681),(1284,16616546745664767841152857628687286278),(1285,797232803033186448),(1286,1837530777085706321),(1287,129207784521837),(1288,139104597278907),(1289,63228831555672),(1290,1040428282691272873),(1291,10670497807),(1292,7158129430352400441490),(1293,15053106169082507100192),(1294,309519165960696303667630112802),(1295,139102985822240),(1296,139104597278752),(1297,247615514018863101183751503878),(1298,2028387050589462625693962508394502),(1299,5503180825),(1300,143617366974359995321851920390),(1302,8855473063568490938456),(1303,309515236545922659105659748386),(1304,10670530583),(1305,120960977551387),(1306,309519770128440199103352733756),(1307,6899902032168378056819),(1308,1139543212648267957),(1309,1139540462862499955),(1310,309516747924517576079019769890),(1312,2176931999320511832078),(1313,132505110052889),(1314,2176931999320511864846),(1315,139103321907373),(1316,14160543766),(1317,1085454381278830623),(1318,1135035761440931872),(1319,130306826453197),(1320,4132530093005151158303),(1321,1134993975234273310),(1322,1450016),(1323,86871620321313),(1324,58830449516621),(1325,1139540462862540915),(1326,1085463728873414795),(1328,14630674533),(1329,15906463915),(1330,6241755206),(1331,1035951069798907993),(1332,9298239945236414136352),(1333,120402764980251),(1334,517946396431958042),(1335,247613398103517339262421909510),(1336,68723436552224),(1337,1135030262003892257),(1339,8633913987295756763182),(1340,3154460689),(1341,68727195009084),(1342,15089945614031377539106),(1343,56631425949737),(1344,30238717501454),(1345,6509821969),(1346,409860005374984223),(1347,3691274262),(1349,63227824627737),(1350,120960977100914),(1351,76473413581726354863652979),(1352,63228026224662),(1354,63228026224710),(1355,9334926302440825340018),(1356,100615985512595),(1357,9335137999114123043026),(1358,1035951067181613073),(1359,139103322202320),(1360,1080992568865276009),(1361,100615985504398),(1362,6107160595),(1364,837756402310529071),(1365,62125561430054),(1366,1085463728604979335),(1367,1058448728716075162),(1368,8892204438073652748433),(1369,58830046847002),(1370,563012081197621296),(1372,68727195058267),(1374,8389042208),(1375,14315123789751940145186),(1377,3959857184),(1378,14905419600110645796898),(1379,986403780672577695),(1380,50033282244619),(1381,102816485294234),(1382,819754099772031030),(1383,68727195058258),(1385,120409141239978),(1386,1049465718582927530),(1388,1040428282691068039),(1389,1085463728873414798),(1390,1058449279075868826),(1392,139102986346675),(1393,120960977551507),(1394,8633913992795529773222),(1396,1085463728604979342),(1397,12550660238),(1398,58830449500202),(1399,1058470171877130378),(1402,579425458483194323611368767535),(1403,1049465169229701254),(1404,247615514018885605987748929554),(1408,522480785270726711),(1409,1103481976277581939),(1410,873801694353547418),(1411,76473450479738993235148974),(1412,5111761502069724888022543034572896),(1413,873796744135131270),(1414,6899902034917157068915),(1415,7158124910807975280774),(1417,129204025663563),(1418,63225878470694),(1419,29922832695026112912244742),(1420,1058470171944280203),(1421,139102919409823),(1422,986399381619040371),(1423,100065759912075),(1424,986399379404505203),(1425,8486511180284925698087),(1426,562982392705753130),(1427,8043496572600890507354),(1428,1135026960717471834),(1430,70730203750352729691340850),(1431,129207784546474),(1432,86871082655759),(1433,6912868366),(1434,62129386676241),(1435,25840670990358),(1436,463901001410535438),(1437,131956428898385),(1438,48384014999583),(1439,12550660246),(1440,1085496717980688557),(1441,67707520536664406315245599),(1442,62128917135374),(1443,6912819214),(1445,68723436568618),(1446,15089999657226100555808),(1448,837768498281513018),(1449,96217938968711),(1450,96217938993287),(1451,120407194804371),(1452,1058452577610752032),(1453,981863889644036127),(1454,126454440976414),(1455,810742502202261534),(1456,76473413581726355199197299),(1457,1085494515534741673),(1458,8855148803293526229022),(1459,9298244509318241452204),(1460,100615985512601),(1461,986399381686542483),(1463,68725987041360),(1464,101716571013289),(1465,1053962723422060682),(1467,1139543212312354989),(1469,9298140881440928964640),(1471,1139543212648366256),(1472,224308023312483),(1473,4612212995665527406632),(1475,58829979648014),(1476,1053944578930204827),(1477,788217355763310608),(1481,30226503171627150095958022),(1482,8634112154473641828406),(1483,9335151511563211866284),(1485,8670987648018593210506),(1487,8670951592830543413382),(1488,107212987293711),(1489,8855491084563197567006),(1490,8043618185727237677083),(1491,15100256345),(1493,8486484145494296870934),(1495,788223404620783751),(1497,96768768532615),(1498,1135039055345377392),(1499,129207382007947),(1500,62129655570480),(1501,62129655570479),(1502,8892141388778314014750),(1504,139102919286954),(1505,2028471242300489109506482273075206),(1508,16174030880),(1509,1139544862318485692),(1510,1053962170175938590),(1514,139102986346610),(1515,86871619870750),(1516,486447590205251631),(1517,9298140884736309698590),(1518,15053101674829869383732),(1519,517972787932479526),(1520,102264782659642),(1522,72543260834744847966658703),(1523,684627416971264089),(1524,76171219020333935337275560),(1525,15033630809),(1526,711652310518538270),(1527,57181517307951),(1529,1135035763588563019),(1530,96768768655499),(1532,1135039062928679000),(1533,127004197142558),(1534,9335137998015349252265),(1535,12282019937),(1536,277330306866190676790396420130),(1537,1080963972637270070),(1540,25840670990362),(1541,76473450412170705508991157),(1542,87421443252359),(1543,1053963273782313164),(1545,8080367511959618453526),(1546,517972787999858726),(1547,1134986279256858705),(1548,76171219020333934464827560),(1549,224308023345251),(1552,138553901154375),(1554,12282224787),(1555,15100256337),(1556,1135033558256984169),(1557,11745353867),(1558,58639654547857848767987850),(1559,96217938968721),(1560,517972787932651570),(1561,76171182131329593450250374),(1562,1135039055211135064),(1563,76171182126845782951591986),(1566,76473450479738993033724019),(1567,1053963273782337650),(1568,76473192009125538680750227),(1569,139104395952301),(1570,1139540463198101692),(1572,124806650757288),(1577,579414578187675272741955616882),(1579,1135039063264878779),(1580,139102919409851),(1581,1058466323049701515),(1583,76473192180282118280675443),(1584,96768432914478),(1587,1053962719663906930),(1588,63228025708566),(1589,8634058098083973283866),(1591,120410617364555),(1592,66195846802871445708161179),(1594,3691298841),(1595,63225878470678),(1596,8375664084311025746090),(1597,1139513522210095258),(1598,1053941280395296874),(1600,1080990365010116638),(1602,8486484121854327742506),(1603,1008926170479853643),(1604,7584145425),(1606,8633913996085943459883),(1607,1008905284121591904),(1608,70730646661362233630933022),(1611,100065758928919),(1614,1035926881885814886),(1615,981891933634019483),(1616,40686628233247),(1617,56629815271455),(1618,3691298847),(1619,1008893184392421391),(1622,32439284318227),(1623,86871619592215),(1624,1135035756071837744),(1625,1035914785915191329),(1626,134704738664600),(1627,1085463728873529489),(1629,792729753027199111),(1631,1139539913039372463),(1632,106665245892767),(1633,132506990542880),(1634,7584145505),(1636,139102919475354),(1637,6510157856),(1638,72544183289052015333605426),(1639,139102516641906),(1642,563012082808102960),(1643,10671562899),(1644,96217939001489),(1645,508966138500849741),(1647,10671497355),(1649,1085497267669303441),(1650,6510051359),(1651,1085495068646047889),(1654,7584153617),(1657,9335137998015349260457),(1658,76473450416684750496833712),(1659,1053968771272278030),(1660,581890458266250536891381235826),(1661,10884029392041627942946),(1663,1139543212648267893),(1664,123709353853068),(1665,8670951602178875580575),(1668,68727060521007),(1670,30239925592105),(1671,10847144921538958262311),(1672,481918149437308975),(1673,8194378238124608294704079677227042),(1675,1139543212648169648),(1676,132506252443793),(1677,15100223569),(1678,950359589014364275),(1679,563012082338586656),(1682,9335043412525489553560),(1683,12683968544),(1684,9297807599672186454063),(1685,1085494517279621265),(1686,62129319837744),(1687,5866740214211574890543),(1689,15101288656),(1690,67707889390456892790530080),(1692,481918149437284378),(1694,58639839069350577686233202),(1695,14698143894),(1700,96768164479022),(1701,3288653839),(1702,2751725585),(1704,8389550184),(1705,1035907085978312785),(1706,842269349196734606),(1707,819741997224288271),(1709,981863890114265169),(1710,25840670990361),(1711,824254950418817166),(1712,8671005642625087955083),(1714,1062978719373934731),(1715,76170370253894175802261518),(1719,827480),(1720,981884780364947479),(1721,517973337956999210),(1722,436899196801646618),(1724,123159932780633),(1728,8634112174264851243098),(1730,72544293947000115701579948),(1731,824258247879999624),(1732,1139531664151756953),(1733,1008909131271159904),(1735,852065),(1739,7158160953350030549130),(1740,481939042305794095),(1741,1080962878159519856),(1742,517967839324758071),(1743,594245071879327059109264850984),(1744,9298244509318241558704),(1745,9298212975316300472413),(1747,129205704016046),(1748,842273747041992855),(1749,4243165518152599871519),(1750,8043600154838469697559),(1751,8855446063957603205152),(1752,123155906461726),(1753,1080990366889312314),(1754,62129319632943),(1755,8855491099955487432747),(1756,9298140900131283918875),(1757,8670956114573656211590),(1758,1080947480969617441),(1760,981883686357368922),(1761,131956831289415),(1762,1035914782559707169),(1763,684626314707828768),(1764,139102986379445),(1765,1134990677303369817),(1766,837753100084912186),(1767,8043618145048864440362),(1769,15704219683),(1771,76473450479738993033724076),(1772,9298212957725321977899),(1773,1058470170803527819),(1774,8633895941007986835498),(1775,563012082741289048),(1776,9298244509318174343337),(1777,1080950778497736734),(1778,70730646787462470421659686),(1780,120407194738827),(1781,4243233067197262110767),(1783,1053939631262097546),(1784,9298240005718076661856),(1785,123709554401361),(1787,8264857497636711743584),(1788,1080987619050061968),(1791,1035947768780881942),(1792,62129319321614),(1793,129205704024239),(1794,1053957773471924312),(1795,7158178974346951868550),(1796,123157785288762),(1797,17044175241223),(1798,126454038577241),(1800,138553498501209),(1801,9298212923639857995875),(1803,131956428636249),(1804,62129319976974),(1805,8855094756801476157472),(1807,1008908581313396769),(1808,62129655578671),(1809,1085468127255675049),(1810,139094731194400),(1811,8855153307995417395312),(1814,7584096288),(1815,139101241565343),(1816,12684369951),(1819,309520374886547457787579154472),(1820,7583563793),(1821,122105197404644304371384354),(1822,5829828728713110102049),(1826,123155504037921),(1828,63225610018854),(1829,14160814168),(1830,990912324880359512),(1831,8633787845820836724762),(1833,1080947483117223969),(1834,1053921485226066024),(1836,563012083009536042),(1837,129207784169611),(1838,87420772081710),(1840,414381199000559647),(1842,981863890114265121),(1843,1053965467771551777),(1845,1053965468711075873),(1846,1053965468308422689),(1848,8264798946442770391065),(1849,463901001343385614),(1850,1008926173902356513),(1851,8634085085595334041626),(1852,56628540153878),(1853,8633792379110902775914),(1854,8633724795426053505040),(1855,5387097863744825712655),(1856,1080983763846643793),(1858,30238717501457),(1859,1085494517279613073),(1860,1139543212648112304),(1861,7583793199),(1866,53332488224785),(1867,7158178970498392875142),(1868,8892168412026620747834),(1870,1085463728806281351),(1871,8389550105),(1873,124807120380038),(1875,7158178969948368552070),(1876,8855473083357954695207),(1878,96768431890447),(1879,100066162573335),(1880,1035927980457377842),(1881,8855274888140710928435),(1882,43985163116575),(1883,53332421484576),(1886,51132660031502),(1891,63228026109978),(1892,463903200903553035),(1893,6510313552),(1895,25840603840534),(1897,8154397733217776050312),(1899,1450044),(1902,93469629595694),(1903,14315231909132372639788),(1904,59927343505434),(1908,16980386008),(1909,1058448727910498350),(1910,121503216263194),(1911,107212048482320),(1912,1013430876933537806),(1917,9335151512112028410066),(1918,12012937247),(1922,1085491218274975889),(1923,1548336),(1926,1085494517749383337),(1927,84672328212541),(1929,563013732679901244),(1931,508963386433069070),(1935,58830449418317),(1936,2312442300355490579888528234397719),(1937,2312442301262406305528384630046738),(1938,8634112156672665083962),(1939,16442597479),(1940,59380809293866),(1941,563003285842821152),(1942,63229099991066),(1943,8634058111278113013786),(1947,1053969871657287846),(1949,8486322025257252274310),(1950,277330306866150144393750110242),(1951,563012079787966481),(1952,68727195009083),(1953,2028466292051489242523460824023046),(1954,8302025709759648366730),(1958,842273747042099354),(1961,16980386000),(1962,139100771664031),(1969,123155906756641),(1970,563012083009585199),(1971,76171182126806199794270238),(1972,63228831555606),(1973,1139531664017686696),(1974,76171182126842483678380079),(1975,9298167939323516395550),(1979,66195846811884692344004763),(1980,6510313504),(1981,6510215200),(1982,8080516178032161185927),(1983,7248633891),(1984,8892393607402762928297),(1986,1080990365009625118),(1989,8855473103151311831054),(1990,1080943082922696719),(1991,1008885487811043375),(1993,3948067134974747607087),(1994,76171182126842491328790570),(1995,1080990369439449184),(1996,1035914783499362334),(1997,1080950781651591198),(1998,1080950779504091151),(2000,1035927980457377815),(2001,1035927980054610002),(2002,14160691222),(2004,1035927980457263186),(2005,1080959577744703520),(2008,481941788668846094),(2014,9298140877040935911440),(2015,9298140884737517305886),(2016,981871589849776161),(2017,70730646598311287481319440),(2018,70730646931601301017346078),(2019,72544035688044840194793505),(2020,1080987066475348001),(2022,76170370127790087701225504),(2023,1008885487811026976),(2025,563013732679884860),(2027,119302514991135),(2029,508965587872243729),(2030,1053921485226065969),(2033,7158160953350030573706),(2036,409868250168680467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c08a83f90ab1 0x84c3cb821f0256 0x4ae334878b09ca 0x3ec09b81691e89) (w 0x1d442858163167e 0x202a09bc78b1d3e 0xeac2da867f141e 0x19240f1813702d3)) (q (w 0x142c0b4413788f2 0x19240f181370ab2 0x4de456879708f2 0x4dc3cd851102d1) (w 0x1e5c0f184790c92 0x13940958771115a 0x4740ef82410426 0x35ca06dc0db0cd2))) (q (q (w 0x26e47b4411d828a 0x1ec5758ba08257 0x9043c5807f1ce6 0xeac11680db0dfa) (w 0x3ad209bc1e303be 0xf443cb8a131a36 0x5141d681f4828b 0x1bb422d41458dea)) (q (w 0x105c15f81698d7a 0x11142218a790536 0xf4450984c3099a 0x150c0a28ac70f2e) (w 0x5161d583ad0db2 0x514109c3050f35 0x78c1d5822d026e 0x77c06d86fd00fe)))) (q (q (q (w 0x4ac3cb41378482 0x4dc03d8ba1158e 0xeac1d681e3045a 0x36c37e807f03be) (w 0x1e2c1208e72826f 0x36c37e81370cce 0x1894407414580fe 0x18d44db859b088e)) (q (w 0x1e5c3cd840117de 0x87e1d583ad158e 0x338c11dcdb50e01 0x5145d08e7f043e) (w 0x1c4c1338def0502 0x8b4333878b00fe 0x4dc0f181df0756 0x12f20a2c0db0dfa))) (q (q (w 0x1a7c3cb810f08f6 0x2e840468093158e 0x1e4c1d583ad03a6 0x5142d983d1122a) (w 0xeac11686670f16 0x1bf403f813703c6 0x1e2c73981df01b6 0x1bf403f81370cce)) (q (w 0x24d209bc24101b6 0x2a943b384c70982 0x5161e88a1308f2 0x14ec7748d891a49) (w 0xdf43ff81f9102a 0x1f541bb81451abe 0x327c0aa8a6d06be 0x202c12f82570f1e))))) (q (q (q (q (w 0x1b640e982410f96 0x1bf409b81df076a 0x5160cf879701b6 0x107c1f289790979) (w 0x3ca431a83d10f7e 0x5543f48e030e26 0x1b640e98241034e 0x36c37e813703be)) (q (w 0x1f5210fc08b0122 0x87c0d481150cce 0x1cbc0a2879703be 0x1ec04881df010a) (w 0x114c617872e828b 0x77c0388f7b01f6 0x1dc406d86fd026e 0x2aca10fc1df028a))) (q (q (w 0x3ec0a587bf174e 0x380c38981b9036e 0x1bf40ef81370f2e 0x52c062422d81b6) (w 0x1e2c0dc81b701f6 0x199c062c22d0482 0x1dc403d821f0ffe 0x4aa10fc1df028a)) (q (w 0x5143b8821f00f6 0x77c3cb80db0dfa 0x314038879a828b 0x31603d80db0dfa) (w 0xf4425e84790ccd 0x1e5c06d86fd018a 0xcda062c07b1372 0x23f41c2421f83f6)))) (q (q (q (w 0x2ee42ce827919aa 0xcd41cc83370402 0xb4438081f90622 0xac457482b5059a) (w 0x1b640e9878b043e 0x3bb40bf422d8dfa 0x95413f827d0e26 0x8f63cb813704ae)) (q (w 0xddc40a853b00b9 0x1763c7835f06fa 0x199c70187cb0e25 0x8f40fc80f300ba) (w 0xfd41168d5f117e 0x1e5c06d86fd0482 0x68c39781df026e 0x214048808b034a))) (q (q (w 0x77c0a280c50dea 0x22ac4a3405d80f6 0x77c02e835109d6 0x52c29880f4818b) (w 0x77c02e89471172 0x176062878f0482 0x22e2062c8f503bd 0x38f40d540f38a62)) (q (w 0x1bd402e89470296 0x77c06282d70f36 0x3d62008b46818b 0x1c4c02e80db0dfa) (w 0x1e5c09b81df1c06 0x45c7a14137818a 0x1c420b8403089a 0xf445a38b330992)))))) (q (q (q (q (q (w 0x1b640e986670f16 0x3143cb805d0dfa 0x3864380407181b6 0x1bf41d581e31136) (w 0x14445078226828b 0x1f2c4058145115a 0x90409b878f00e2 0x36c37e83ab03c6)) (q (w 0x77c062879700ba 0x2d1c27884bc80e3 0x6d407d814587a2 0xd7c0a581550ee2) (w 0x3d4a0e9c6fd06fa 0x1bf40e988150516 0x1c43ff81370f1e 0x36c02e80c50f2e))) (q (q (w 0xdaa02ec24103be 0x3592038c75f1b86 0x3acc3f140c584c2 0x4de00b805c81b7) (w 0x6520e9c5850c5d 0x65628887b3108a 0x302a0fcc7070ce1 0x1b92116c3910a6a)) (q (w 0x10642a7423d94fa 0x3c32130c4490882 0xc4c1cd427f85b2 0xaa42a7428185e6) (w 0xa9e34c87608517 0x10fc220802307c2 0xaa61d2814f09de 0x267c4e184d30e49)))) (q (q (q (w 0x89436542b1874a 0xe7c199837906f6 0x3ec63b43098736 0x90c12488fc8647) (w 0xcda192c35d06be 0x2c8c14c43279646 0x20b444387ec8693 0x1ce40e7882a869f)) (q (w 0xea66e2882a872b 0xea218ec31d0fd9 0x17457743b389ca 0xeee0e4872a8773) (w 0x1c021ecccb700fd 0xdf434043e580ea 0x297403f43ed8c92 0xfe616a807e87ef))) (q (q (w 0x163a20fcfd30ce1 0x46c73d4431896a 0x57c3894435836a 0x399c606843502c2) (w 0x150c21ace6b1cda 0x161c373840888e7 0x123e75b82b0890b 0x52c60944a590d6)) (q (w 0x15444c38674896b 0x15402b85c0898f 0x13be167807e8997 0x1fa12ac25500fd) (w 0x15844a544f19262 0xb06160807e8a0f 0x14e63eb8a130fbd 0x32ca2aac8a700fd))))) (q (q (q (q (w 0x20fc3b945878f7e 0x1a9460d81468b1f 0x70454a45999726 0x1efc4f6882a8383) (w 0x1dec50987728b57 0x1c9c37887248b63 0x15445328517089a 0x2d7425d45b58a9a)) (q (w 0x4246ff45ab8b56 0x15c5a345398a72 0x12bc2ed808b0356 0x15440898a65089a) (w 0x11361e887bf0a9a 0x2d7a300c86f102d 0x59c1d3460d9472 0x1fbc3c6844c874f))) (q (q (w 0x20f422646159c12 0x1b6c71684c91096 0xeac02e85d08c37 0x18543b645d1802e) (w 0x19865098d5a8c2b 0x212a167c2cf0725 0x70441043938c12 0x36c666467f8f56)) (q (w 0x116622c85508d57 0x19e235ecabf073d 0x1dcc3c1877d08f2 0x2a143fd467991ba) (w 0x1f5a36cc8250fce 0x157a373c7e1080e 0x12f425f81a104d6 0xa7a2afc479152a)))) (q (q (q (w 0x742376c1d703aa 0x230407c46b38d66 0x1bc67048dae81f3 0x22ea37fc5c31e5d) (w 0xe445e5472f859a 0x114431a43918cb2 0x12bc1e8854a8ecf 0x2cec2a883951cca)) (q (w 0x1de63ed85b48a97 0x1e0a3c5ccfb07e5 0x1a94382478f9126 0x54c4bc47938ad2) (w 0x153c21c84f68f73 0x134c0488a6e8873 0xad415884c7035a 0x1fbc3c6839f1996))) (q (q (w 0x5540a78ba51d6e 0x31223e0c3a50c02 0x2ff41358c43125e 0xac2135c5e9084a) (w 0x3adc3f787d11996 0x15cc07788388fa7 0xbb418448418e16 0x1f0413586fe90af)) (q (w 0xe0c0fc48678cd2 0x2af41cf8ccb03f3 0x36e43c6839b0c92 0x1f9a437c60102aa) (w 0x6a421c8511032a 0x224c41941958356 0x65443bc7ed10e7 0x180c2c1886710de))))))) (q (q (q (q (q (q (w 0x35c463b41958cd2 0x19a40ca87eb0fae 0x2ae477080e8832b 0xff41358a7307da) (w 0x5543d684f91cd6 0x65473a831d08f2 0x3a60cf86030b06 0xc440de80270889)) (q (w 0x1fd45a88dcf0802 0x345c78685d30bea 0x1b920cac7ef0c42 0x268c1cd89f309a6) (w 0xae422381951ace 0x332c1cf828b056a 0x18040a787ef1d6e 0x67c6048b371106))) (q (q (w 0x3a403f80950dda 0x18b467f8a72832b 0x1a9438285651572 0x2b24089850b1cd6) (w 0x2a940238e610f5a 0x160c0ca831d08f2 0x1fc04a86ed033e 0x192c338404781d2)) (q (w 0x1a9438486e50b4e 0x32820cac2b9004a 0x1b8434f8409004e 0x9ae14f83591a26) (w 0xae415b8195120e 0x2cdc5208151029a 0x1fac66582611812 0x11c40c88171cea)))) (q (q (q (w 0x3a403f80950dda 0x13943018583033e 0x3a63e987ec808f 0x1c942008fe90d31) (w 0xa2e1d287db0fc2 0xa2c252899f1081 0x3adc21c850d1996 0x2440d483a51ba6)) (q (w 0x31a43a6428b8356 0x1fa438a83ed822a 0x10e602386690fa2 0x3322fac8150e29) (w 0x10e4334886b022a 0x12fc6d54439808e 0x11a42ad855d0a16 0x11c0cf84391496))) (q (q (w 0x1c546d6443989ca 0x6fc38a87528dc3 0x1b8408147d38ffa 0x1fac3e986690fae) (w 0x11e02384390ffa 0x1a5a21cc37d1271 0x17a429b888109ce 0x67c3e98e748dc3)) (q (w 0x219e4bb87fa9083 0xe6c6a6837b1c75 0xb4c786486f8d3e 0xb2e16586209103) (w 0xdf416585d30d01 0xf9c44e42cb8c92 0x35e46c788a79ef6 0x24aa45cc795102e))))) (q (q (q (q (w 0xe6c19a8f2b05ca 0x1fdc228839f01d2 0x1fbc3c687d10fda 0x129426c89c29177) (w 0x1f8c3d5883d017a 0x19a445d8e2d008e 0xb1c50440bd808e 0x444441839f0116)) (q (w 0xbb449c833506f6 0x1f643cc8827105e 0x11c45d8155017a 0x38b440b40bd8cd2) (w 0x2f602380bd1042 0xfb63f4873707d9 0xe042ef828703c9 0xfb43fd88670c92))) (q (q (w 0x218416182c70e56 0x1f443fb839f0736 0x1f8a1f6c7ef0f1a 0x45408344a58b86) (w 0x2f433483ed10d6 0x1cdc39843ed808e 0x21844128dad1177 0x19a43eb889318ee)) (q (w 0xfb43fe87eb1042 0x18205ec047017a 0x2f402383ed833e 0x22f608a8c76808f) (w 0xc7433488bf8172 0x23b605e88db833e 0xa1c34f83d31529 0x2a9456485650e06)))) (q (q (q (w 0x19242038ab90bbe 0x1cac3a687370ff6 0x11e43f487ef0f1a 0x4540df81c318ee) (w 0x23d463b87ea91eb 0x23b433480b9022a 0x11e05e8583008e 0x139205ec69f0da5)) (q (w 0x6541354047808e 0x1bb40d68151029a 0x98460482b70572 0x14642a7414d9996) (w 0x135450d41518892 0x17dc250853e832b 0x14b44008e89078e 0x536422814c84d7))) (q (q (w 0x29ec34085190d71 0x5341be8649157a 0x1bb452082b9056e 0x29ec4688680829b) (w 0x20cc1be8649157a 0x29040a682b9056e 0x28e20a6c0950dda 0xb1451744d5899e)) (q (w 0xe7c67281c509b2 0x1fec3c687ef10ce 0x295448d45198fda 0x146429fc52d0bd2) (w 0x11a28cc0470e56 0x1a7c364453f8a7e 0x1ae645e87e68bef 0x14fc35c88930a31)))))) (q (q (q (q (q (w 0x302228cc6690a32 0x33cc5a8414d829a 0x24fc2678a391d32 0xca63f485e90652) (w 0xe6c26c838103f1 0x1fec324878d10ce 0x1fb419481f9873e 0x146430180470b06)) (q (w 0x2b342c985f08653 0x1fc16a8bfd16fe 0x140c0a589391812 0x28e434984a106ee) (w 0x24fc26783c7124e 0xf1e079852d0bd2 0xde436582251629 0x1ecc055860306f6))) (q (q (w 0x22541cf839b108a 0x16cc275814d026a 0x19a428c8329078e 0x21cc2c180470c06) (w 0x19a428c8329078e 0x5363788135808e 0x240438285650c65 0x2edc23787010036)) (q (w 0x16cc0a58cc90a62 0x1f8c2e1831b0f56 0x38b42c1804701b6 0xc6e0a681350cd2) (w 0x1e2a194c89310b1 0xbb43d9884506f2 0xb1c0c488930736 0xca443d839f0586)))) (q (q (q (w 0x53409a85830cd2 0xb1c3c541898636 0xe6c1cf837b06f2 0x1f6418dc2ed10f6) (w 0x1e6441386690653 0x4d40a68189105e 0x15414f41358b06 0x4d4272414d841a)) (q (w 0x2543768a50826b 0x62626486090992 0x28ea1e3c1150c55 0xbbc4fb44cf8bd2) (w 0x4540d481ad066a 0xbbe275878d0fa2 0x41c28cc1150205 0x11c33482ef85de))) (q (q (w 0x236c09ac4e5026a 0x17c601e828c8a7f 0x1d3229fc53f09c9 0x31dc39545958b2a) (w 0x6fc2ca46c98172 0x19a405c81150d92 0x11c29f82d70a4e 0x45463b81350386)) (q (w 0x139409a86690172 0x1fb44ca87f6826b 0x14fe704886685af 0x14c429f8f7910e5) (w 0x20ca2cac50b008e 0xc740e385311e82 0x11c0cf850b0b2a 0x7e60fc87ec8b2b))))) (q (q (q (q (w 0x1f9c3d9884510ad 0x128451046d39126 0x215e2968c0f116e 0x6247bd84530da5) (w 0x19a442b853f10e6 0x4d402385830c06 0x30241f941898b2a 0x89435086c3138a)) (q (w 0x2c541bd83790222 0x36c1cf839b0206 0x36e3d5883d0fc6 0xfce2ba85771335) (w 0x16562c18e2d01b5 0x16543cc88270651 0x62433486f101b6 0x9dc38740db8b06))) (q (q (w 0x22fc18e41898a2e 0x236c06d4329833e 0x1b942698a1a81b7 0x2e228bc1511996) (w 0x36c27245958cd2 0x1b4e383867481b7 0x82a387c1110359 0x1bdc36180031d16)) (q (w 0xb0c1638a7d0d42 0x12d40d440038732 0x75455587aa896b 0x1bb44e28abe8def) (w 0x2a7a42bc1ab1482 0x14943d784a713ce 0x112c15d8a1c894f 0x1fec15f8f650baa)))) (q (q (q (w 0x22fe3f787f50fee 0x19a406d82ef008d 0x63c3fd42ef89ca 0x1d32468c7f50fee) (w 0x1b2463b87e90a42 0x4540e181bf0172 0x36c17786690172 0x205a023c4e5008e)) (q (w 0x321c76340db9cee 0x1a6438542ef902e 0xc140778fe90036 0x3c9475b8401074a) (w 0x1e343f687f50fa2 0x24450240ef8fd6 0x220c5768fe90b76 0x16ac4358d788d93))) (q (q (w 0x221415345ab833e 0x2a5423c808907be 0x2262a8854d1106 0x2243ca844d1039) (w 0x37241a3408980fe 0x864711800b1ed6 0xc1400382690112 0x13242a6850b1886)) (q (w 0x43408980fb14c2 0x11c48b84250b56 0xa9e177882c8113 0x245c21280890c02) (w 0x2e941454089808e 0x3bc04487d70fb2 0x19dc0238917084a 0x272439540898c06)))))))) (q (q (q (q (q (q (q (w 0x1f44182821b155a 0x52c1af40ef8fda 0x1a4c25083771992 0x3bc29884cf124e) (w 0x24842e4824107f6 0x11c48b85e9187a 0x18543f940ef8112 0xc12177c19f0fda)) (q (w 0x52c2828411000e 0xddc3e644cf9812 0x128411686910f4a 0x303c62188b7077a) (w 0x81c42b44a18a62 0x20ac6538deb120e 0x1fc267882d104e 0x14c4607846f0942))) (q (q (w 0x3bc177819f01e6 0x3ce02380890a5a 0x18b43238e310d21 0x2e542988c0f08de) (w 0x14b407780f30fb2 0x1aea044c0470112 0x1f2c53f833504de 0x3c94074839f0736)) (q (w 0x1fbc3c687f50fe6 0x3a6023832f0fd6 0x1472077c1550515 0x192c04281c504c2) (w 0x207459683091996 0xcbc07787951032 0x25424f40f385da 0x3bc079881d103e)))) (q (q (q (w 0x22d418440ef865e 0x18043cc88271a6a 0x67c07482ed01de 0xc4c31740e9808e) (w 0x29fc13a83850c9a 0x1fcc792839f0736 0x3be33b87ef0f1a 0x303c2378a1f0c61)) (q (w 0x14b407782ed0a62 0x11c044887101d2 0x1b22044c6030cee 0x3a62dd89bf0842) (w 0x179203bc14b00ed 0x332c286839f04ee 0x1fdc3f682d71336 0x1fdc3f987eb0b3a))) (q (q (w 0x16cc0448677008e 0x1324304867e81df 0x2c2079c08914c2 0x43423c84af07a2) (w 0x220c4358091038b 0x205c3cc88271056 0x1a82145c04701e6 0xb5e0aa89c51032)) (q (w 0x186a077c28b01dd 0x134c353428b808e 0x114430489951996 0x22414542ef87e6) (w 0x12f40d38b468517 0x3324282846f07f6 0xc261e8814b0a62 0x29f42e98a0d0c15))))) (q (q (q (q (w 0x193432583770d2a 0xe7c1cd85310c8e 0x167441387991f2e 0x22441780ef1056) (w 0x1c92077c0470516 0x29647f4869908ea 0x321c12787ad079a 0x1e64416881701b6)) (q (w 0x26a40cc8029104e 0x20b43f6882b105e 0x3bc07988e10c02 0x1f7a014c0470112) (w 0x212c41a87a30636 0x170415a82ac81e7 0x10ec21e807f0c22 0x6ac0fd807b10f6))) (q (q (w 0x1dc4d4819910d2 0x20b43f6882b105e 0x3bc014828b11c2 0x145a014c0470112) (w 0x1fec3f986490792 0x11c01487ef0f1a 0x2ab4541874080ef 0x215a044c3050436)) (q (w 0x22403f80951586 0x3be182801b108a 0x29c434181890d01 0x3bc324815106fa) (w 0x3be30185b31996 0x1b2c35089c51169 0xdec1048225040a 0xbb41cd833306f2)))) (q (q (q (w 0x213c3f388450f66 0x1dc077839f1126 0x21dc02380290c06 0x13644f140778052) (w 0x144479589a309a6 0x6262ce8d5081df 0xa2e3fb87fb0fe6 0x16cc42782ef10b1)) (q (w 0xa4023828b112a 0x62441942ad80ee 0x1dc156882b105e 0x145a03bc029008e) (w 0x3c7c2a742ad8daa 0xe0c51784d31306 0xe6c53f88670ce2 0x18bc06c82ad05e6))) (q (q (w 0x19243168abd0b3e 0x1fd43fd87f31e4a 0x179a156c7ef0f1a 0x2714522870b056e) (w 0x170420d8c09012a 0x22403f8dd917b2 0x1ecc30183050036 0x1ae442788550ac6)) (q (w 0x11c0148077055a 0x91c2ee85bc8113 0xab444a80888637 0x226023802900ee) (w 0xf2642c8c290951 0x11c15680891126 0xa443b80770052 0x91c13b85bc8053)))))) (q (q (q (q (q (w 0x22638a875a80ef 0x6aa123c6e10051 0x3f4512869f00fa 0x1a8436580810202) (w 0x12fc347408183ca 0xb1433a80fd8e82 0x1d02080c8150b42 0x20447582779e0a)) (q (w 0x1d8c1cf82b50202 0x180c1bc837b0e2a 0x20543d988450ff6 0x91c156c84f0736) (w 0x1c52123c029008e 0x277c2dd43cd8fd2 0x30542e985a11ae6 0x1fbc57281fb0b02))) (q (q (w 0x1e94188828f0fea 0xe1418983348623 0xc443e88a7f022a 0x1fcc3c687ef16ee) (w 0xe7c13a82b51e4a 0xc44554807e8623 0xa41cd819f079a 0x222188c047048e)) (q (w 0x11a403c43cd9012 0x4c1db87f902fe 0x5fe38a853b1ea6 0xb142d78ce70e71) (w 0x1d6c40d8081077a 0x180c41a87a31012 0x302a040c28f056a 0x17cc29d881b077a)))) (q (q (q (w 0x158c20080e8877b 0x5c3fc880b0f2e 0x17cc04083bd0026 0x1b457281ef0b02) (w 0x22f429d80cd0f4a 0x2ddc1cf82b50c06 0x2060cf8b7702fe 0x1cd42b1824b0e21)) (q (w 0x346439d87390e46 0x1fc15e82b90a76 0xde41bd839f0102 0x91c301802906ee) (w 0xab41cd8311008e 0x3ba2040c029008e 0xc5c01440e98f86 0x2a84308885082ff))) (q (q (w 0x2fe443080fc848f 0x11c0148859102a 0x23fa040c08102fe 0x111c2e980851d7a) (w 0x1a3c311861d0e56 0x12fc26b859b1306 0x25dc3388383056a 0xa43a6839b073e)) (q (w 0x1fa40408abd0c92 0x1c5402387f30f1a 0x20444980290fd2 0x224c3248db28053) (w 0xa604080470052 0x1f02040c86513d5 0x150c3f580290cce 0x1144154899481fb))))) (q (q (q (q (w 0x1fbc07e88cd123e 0x11c3f587f30f1a 0x1c545f0808281fb 0x1a42041c53b0fd2) (w 0x23341cd83771e4e 0x3f43f6853b0106 0x20e6dc80470fe6 0x44416b82010665)) (q (w 0x40c13a837906aa 0x5543ca839f0736 0x15ac4b589ba81fb 0x2e92081c53b0e6e) (w 0x55440e80fd0cce 0x20e01480470106 0x150c07ece091c49 0x12040fb857a82ab))) (q (q (w 0x1fb43f2852508de 0x1fcc014894702aa 0x382448f4155808e 0x3c9c4b7417f8a86) (w 0x5fc3f6839b06ee 0x1fec3f981550fee 0xd547584155808e 0x39320bfc19f0736)) (q (w 0x13240fbcf790a16 0x5fe0a5866702fe 0x1f62044c0891055 0x3f5c09c42a98a32) (w 0x14c433382a90af6 0x5fc664846f0902 0x52c0148947008e 0x150c70881f68273)))) (q (q (q (w 0x289a0bfc84f0296 0x149c3b1850308de 0x4e40bf88330e2a 0x20c0a58155128e) (w 0x1bec28e4139808e 0x140c23784b707be 0x3de46b7850b083a 0x52c27584c91ef6)) (q (w 0xc2441541558106 0x52c4a380470f76 0x247a0aac08302aa 0x216442785431c22) (w 0x2d1c0d383a082ff 0x149c28283fb034f 0x213c3d9817f1066 0x20c275813902aa))) (q (q (w 0x20e0a58029008e 0x4e635487170931 0x23046ba8ccb1e85 0x1cdc1e8808b0fb2) (w 0x3e843ed87890faa 0x35c475785c312ba 0x6a40d5801f033e 0x55602380290cce)) (q (w 0x199a03ec07d10dd 0x170c07c417f8052 0x556041815483ef 0x5560aa817f0db1) (w 0xaa62128507112d 0x1f42156c4bf123d 0x124c53742d7822a 0x67c7d4808b1996))))))) (q (q (q (q (q (q (w 0x3dec7bc841d1ef2 0x1ca41a687d91182 0x4343ed878900fa 0x6ac00f8eaf0b86) (w 0x20c0d482d7033e 0x1f6023815502fe 0x6a403e81150fcd 0x1fa03ec08302fe)) (q (w 0x3c8c19a4083813a 0x44c0ae409d9cf2 0x69c1d08057019e 0x2b141cf415589d6) (w 0x1212047cabd011e 0x2ccc222841700ae 0x1a020d3c11302bb 0x27da16bc5790aee))) (q (q (w 0xc4619a81ad01aa 0xe0c06a8e791e45 0x4541a6c39b066a 0x1e343f7802900fa) (w 0x5fc3e880470fe6 0x224c0bf87d10b86 0x195c493402980fa 0x332423788a880fb)) (q (w 0x3da408980b082ff 0xd5650983d1154a 0x1e640cf80470752 0x39d401481c7104e) (w 0x32ca1d0c029033e 0xf7e4b688090b2e 0x11c014819f0742 0x1cdc0c488248877)))) (q (q (q (w 0x1f4c7e087531042 0x1b6c21d83550ffa 0x67c1d08a61037e 0x3d20c4c0470052) (w 0xaa4063882d00f6 0x249c73540c787a2 0x111c34486350cae 0x323c16c8043018e)) (q (w 0x39d400e8c4317aa 0x31e44488c71ec6 0xe8627b8b130d09 0x22c3df84cd12f1) (w 0x13e45a381a50122 0x12f426687bc8877 0x144c21d84ed095e 0x10f61e88aa50a2a))) (q (q (w 0x90421e83a101b5 0x31c539837d06be 0x209c3cc819f1cea 0xa1c33a40c7838e) (w 0x36e38184f707fa 0x299421d82870eb1 0x36e1e8870301b6 0x2acc2008a650875)) (q (w 0x36c2b443a187a2 0x16744d480db8742 0x39d41e880c7105e 0x71c4138799033e) (w 0x1be442d86de818f 0x175c66d43fd8a3e 0x13e427b849307fa 0x25e401088d887fb))))) (q (q (q (q (w 0x12cc26684b1035e 0xea40c480c68877 0x18040cf87ed008e 0x107a063c029038e) (w 0x11c1ef441f8ca6 0x12160638029033e 0x12140d081a30289 0x17d43b141458052)) (q (w 0x44c2cc8b32893f 0xe843df8403034a 0x35bc258c47b0db6 0x142c25f84f509ee) (w 0x292c2348d190aba 0x1cdc3fd44cf833e 0x135e3f4872b0e9a 0x36a283c2ad1dd1))) (q (q (w 0x30844d4884510c6 0x67c030859d0a0e 0x51426783ec81b7 0xa40c480c7090a) (w 0x10ec25843ed808e 0x167443187c90806 0x36c201c4f709ea 0x31c2428145099e)) (q (w 0xfb402380290312 0x51426780db087a 0x16744318189018e 0x11c014848507da) (w 0x36c2bc86d681b7 0x247a06dc48507da 0x1f244ff851b092e 0x20940a2c59d10fe)))) (q (q (q (w 0x3f043a988210e6e 0x1ff43ca88190fa6 0x71c0df80db0fd6 0x12140638029033e) (w 0x130c20b8168818f 0x1efc5998b47099a 0x68c1848a73028a 0xea427581c30342)) (q (w 0x71c4138799033e 0xb5454d880481b7 0x12f403d807f08de 0xf0a0b4c1af1d9e) (w 0x13fc146816d007a 0xfec491850515c6 0x5a407d81a5168e 0x36c4448f630652))) (q (q (w 0xf4406385310fda 0x67c02383a9038e 0x61c40041698052 0x11bc0608c0f1992) (w 0x11840d784bd00f6 0x14140c0813e8183 0x111c1fd834b1686 0x4545998b470172)) (q (w 0xb6406080fb034a 0x5a45ea8c8f0086 0x36c4448f631886 0xf4406385310fda) (w 0x67c02383a9038e 0x18a433840438052 0x17c41e140c1897a 0xfec4918ae309fe)))))) (q (q (q (q (q (w 0x30407d81a5168e 0x22247b188e1176e 0x26a42ce81c70a62 0x3060cf83a907a2) (w 0x303c38185b30ad1 0xf422589b1050e 0x5b41fd83c3087e 0x1ec2378cc909fe)) (q (w 0x3d8c0d787bf097a 0x2a341e889a91112 0x199c05c4169833e 0x3040b4811502db) (w 0x67c1d48043105e 0x11c3f680db104e 0x31c01481c70a62 0x10e014819f14e6))) (q (q (w 0x12f404584cd0bb5 0xf440d787bf1c16 0x16dc2e68e6a8183 0x3040d28b4707f6) (w 0x29ec34084210ba6 0x67c1d489170c92 0x1a9409940c18482 0x382c25e808b01b2)) (q (w 0x16e40a34133835e 0x1bac377840908b6 0x2d1c20b80590d4a 0x694089810d1666) (w 0xf440a280c10266 0x1e640cf83a90386 0xd7c1ae81c7104e 0x1fb406d804306fa)))) (q (q (q (w 0xa406384eb038e 0x67c1ef4043808e 0x30602380290086 0x12e42b584bf1141) (w 0x684281846f0902 0x13fa06dc5270296 0x12fc23788a1135e 0x4ce29384bb097a)) (q (w 0x228427f84bf1c95 0x2ccc5a3844707f6 0x149c1e88133034a 0x31c01480430182) (w 0x10e163839e8053 0x25e2060c0910e1d 0x2002063c44f0896 0x2c1c4908dd704f6))) (q (q (w 0x51618881a88267 0x51e2f489911235 0x1a320b4c89310a9 0x191c23789ef149e) (w 0x1eca0c0c62f0c66 0x75c0ed87a710be 0x15444d18e80830f 0x9ee26484b48313)) (q (w 0xd3a146cb290c5d 0x2f0a16ac88708e6 0xf2c1e98b3d0832 0xc2602b89a5134e) (w 0x11b2188ca8b0e99 0xd5a194c55b12d6 0x1304184434b8346 0x6bc0a78b4515f2))))) (q (q (q (q (w 0x8c46c4309822a 0x8e0888209035a 0x1162088c1db0f25 0xdfc688435789b2) (w 0x15c5a242e785ce 0x17421bfc08b0356 0xf0e1d7800d0026 0xf7e3f98f690fd5)) (q (w 0xfb61028c750e99 0x10263f988310e55 0x105e3f9891f0fed 0x367220cc5270a01) (w 0x252221dc11713f2 0x6d221fcd9d02b2 0x3ec60942b38566 0x10345904459836a))) (q (q (w 0x3dea206c00f02ee 0x3dbc2a7445b9bc6 0x62453444619bc6 0x367414641898992) (w 0x2d5c3cd428d85da 0x1c0c2b385c088db 0x16d44cc843707a2 0x332c7bd84c91ef2)) (q (w 0x11ce5038752886f 0x18cc2378c6f0b81 0x1cac6e681ca8903 0x74c33841cb8e9a) (w 0x74e1768649162a 0x1fa43fb87370811 0x12162688a8a8813 0x3400980170771)))) (q (q (q (w 0x2f8420b43af875e 0x1fdc6da87f28773 0x208c5aa8c32882f 0xaa258cb5700fe) (w 0x2ce408880b3022e 0x1cf476489151666 0x8146568dc31f1a 0x45c088402b9b6a)) (q (w 0x43c08b80b08167 0x1fac1ef8a1307a2 0x12ee03d8e00896b 0x1fcc46a848b109d) (w 0x13062ce80708917 0x1dec46e89091601 0x12fc3df44cf8eda 0x11744ad44d98ab2))) (q (q (w 0xc42273c7cf09ce 0xa1c4bb431197c2 0x2ae42ef85650e06 0x1fdc3fd87eb0c92) (w 0x83e107807e89eb 0x1fa12bc25700fd 0x86403f425f84be 0x87610e807e8433)) (q (w 0x1fa108c21100fd 0xb4c03f42ab8556 0x99e147826685a7 0x1fa16dc28f05b5) (w 0x28403f425d84ba 0x27e04f807e8143 0x1fa054c28f0151 0xb4403f42a38546))))))))) (q (q (q (q (q (q (q (q (w 0xb36166807e85a3 0x1fa150c2a100fd 0x258403f44f7926e 0x140656a807e89ff) (w 0x1fa281cb0f00fd 0xa3c2f0450d961a 0x146e50a807e8a23 0x1fa28fcb5500fd)) (q (w 0x2ebc03f456596ee 0x15ae50c807e8ad3 0x1fa2bdcb7100fd 0x2e2c03f45999736) (w 0x16d65fa807e8b57 0x1fa2decc2d00fd 0x2b6c03f45818b02 0x1746469807e8b9b))) (q (q (w 0x1fa2ebcbb300fd 0x32ec03f45db985e 0x1b6036807e8bc3 0x1fa2f3ccbf00fd) (w 0x31c403f45f198f2 0x99614782648beb 0x1fa300cbe500fd 0x355403f46159266)) (q (w 0x18a61478da68c37 0x30f232bc28f13f5 0x388c03f467f851e 0x1a56360807e8d0b) (w 0x1fa099c28f0265 0x17b403f46a79632 0x17e02f807e8bdb 0x1fa35cce9700fd)))) (q (q (q (w 0xa3c4de45ff8bfe 0x1b061478c528d77 0x1fa364cad900fd 0xa3c50546d99d0e) (w 0x1bae66c807e8dc3 0x1fa377cd0300fd 0x2b7403f40118022 0x1bee557807e8df3)) (q (w 0x26ca385c28f1881 0x228c03f470f851e 0xa16142807e8e23 0x1f121edc3db00fd) (w 0x2d6403f4759851e 0x1eb674e807e8f27 0x1fa3decb6300fd 0x3ddc03f47c19efa))) (q (q (w 0x1e963d2807e8f87 0x1fa3e2c8e300fd 0xa3c7d540bb8176 0x1fc63f8807e8fa7) (w 0x1fa27dc4fb00fd 0xa3c42e41318262 0x4ee147813a900b 0x1fa418cab100fd)) (q (w 0x33e403f48579e76 0x2176615807e90b7 0x1fa144c28900fd 0x279403f4037806e) (w 0x2186701807e90bf 0x1fa23bc47700fd 0x86c03f4865952e 0x21ae753807e8437))))) (q (q (q (q (w 0x1fa167c2cf00fd 0x34f403f44238846 0x220e6b0807e90df 0x1fa1e7c3cf00fd) (w 0x2d403f4895919e 0x2286572807e816b 0x11fa43ac87500fd 0x31403f428f851e)) (q (w 0x11fe556807e818b 0x1fa451cb5300fd 0x1bc03f403b8076 0x22a65fe807e80df) (w 0x1fa440c88100fd 0x1cbc03f44a18942 0x1fe411807e8e5f 0x4de0068013026d))) (q (q (w 0x140c3df811f17d5 0x6dc0dc80fb01c6 0x2ca071cb3300f6 0x6da059c9151d92) (w 0x30ca411c1b5135a 0x22d65ab8de9181a 0x6da1d7c7f9075d 0x1ec04381fb09ee)) (q (w 0x1d043b18b8718ea 0x33143bf48b7904a 0xa445ec77b0eea 0x9ac1fc8888918f) (w 0x1094536814b10e2 0x245c33f85cb0482 0x17a401487710eda 0x2ef440348cd918e)))) (q (q (q (w 0x17a43b888890722 0x2334438801d00fa 0x187a03ec029118e 0x52422385470e7e) (w 0x12bc2cd8673092a 0xe6415a8d8f0992 0xdf4662877f0736 0x1dd43bd807d0f06)) (q (w 0x6e203ec0290eda 0xe461cf82b50bae 0x1fb43f98cc50fed 0x7ec15a8d488c3f) (w 0xbfa39fcb15073e 0xbfe45185db16ae 0xbb419a80fb1a7d 0x233e197866a919b))) (q (q (w 0xb1c16183790271 0x1d5209cc39f0736 0x21a409c48d386d6 0x1fb446ac799104e) (w 0x236e33b88cf1c5a 0x1c041c8ce5d0721 0x220c46d882911c7 0x152a46dc07d065e)) (q (w 0x28b408d8b570bb6 0x2d4281454b8a3e 0x13242a5859091db 0x335c3cd48f5839a) (w 0xf4446988ff8a3e 0x220c46d88f51056 0x1792469c07d065e 0xdec4c989a70936)))))) (q (q (q (q (q (w 0x168e26485a31d16 0x3aa41478cad0165 0x19d433985a31096 0x2ce264832f0c3e) (w 0x16cc46788d30cee 0x20ac6da882e8b47 0x24522d1c8d30b46 0x168a088ccad0222)) (q (w 0xbfc15445e590e2 0x38c07d8943088e 0x23b217fc3c30f7e 0x7342c8851f19ae) (w 0xaa428f846c91a7 0x38c17f844717d6 0x234c41583d10786 0x168c44183c30bca))) (q (q (w 0x20aa071c32f00fa 0x142c07f42a9922a 0x191c2cd8927112e 0x3fe26486730cea) (w 0x38c09985610552 0xbbc42740e38b46 0xe6c1be88591066 0xaa607185b30c3e)) (q (w 0x1a7a17fc8830a95 0x7946568ec9022e 0x1eac4258ea9051e 0x194c74582b70572) (w 0xbfc059837d111a 0x16445fc86731ade 0x16cc19781cd0992 0x1f430f80e30552)))) (q (q (q (w 0xaa632988f68167 0x21fc3e4837d0ca2 0x20bc43488331f2e 0x187c0598799104e) (w 0x382433a40b381c6 0x1fec28b8b4d0b42 0xbfe3c687ef0fe6 0x2a0c6c785a10d95)) (q (w 0xe7c1cd827506f2 0x180c3d98845109e 0x224c07182ff0166 0x23f2236c0e305fe) (w 0x81419b8333022e 0xdf4422884f1d92 0xe7c1cd82b70572 0x21dc07182ff08da))) (q (q (w 0x1ec73942ff81c6 0x6ce0a583590366 0x234c09b83d911cd 0xc92236c88306b3) (w 0x45c0d9871d06a6 0x1684199833701f6 0x211442782050cea 0xadc1cc43538ff6)) (q (w 0x344351854b8706 0x16843298333066e 0x81433a89770ce6 0x168e3c687ef0fe6) (w 0x45c192c1b30649 0x814199833701f6 0x1c9a2f2c3990572 0xf8c1f386e916de))))) (q (q (q (q (w 0x17943d18707158a 0x15d43288653056e 0x19d44bb86730732 0x168c44bc37d0992) (w 0x132430180e306a6 0x1f405982ff08da 0x2fac3df40b3865e 0xcbc44188ff1286)) (q (w 0x20cc1be85e51056 0x2cc3f688271056 0x1f6071807d05fe 0x3ec08b82b90649) (w 0x2ce19b83990666 0x1dec43885070efd 0xa43b6807d0f1e 0x1dfc2f484e681c7))) (q (q (w 0x1dc477484bf123e 0x336c47b42ff8ef6 0x27fc7cc841f1192 0xe6426184cd058e) (w 0x1ddc3b2859d123e 0x295a163c37d0ef6 0x136c23483258e2a 0x11b61be8399056a)) (q (w 0xbfc3c182c70efe 0x1db403e80e30ee2 0xc5c03e40e38052 0x3ba438a838c85ff) (w 0x1bac2eb88ae89cf 0x1cfa2d1c72b0bb6 0x1d0409c873f813e 0x224c3d988451852)))) (q (q (q (w 0xe7c15a82c90b46 0x232607182ff12aa 0x206c05580791a01 0x1fa42d188d38d9a) (w 0x234c36548db8316 0x211440a884f0202 0x236c44983790f66 0xad41bb82750316)) (q (w 0x180c2f6839f0736 0x1f419788831192 0x21ec080c2ff01c6 0x1fa4782872a8bdb) (w 0x224c40a82769193 0x23ac1cf82b51192 0x1f408085ed12aa 0x38e4395410185fe))) (q (q (w 0xf441b542ff8fee 0x10c46a58b328bdb 0x12fc2ae84470c22 0x1c02218c91f0b3a) (w 0x20a403886118a3e 0x10c619788830862 0xb4443e85d70251 0x138419486010bb6)) (q (w 0x327433986470bde 0x2f5425f83ef13d2 0x10c47748f530a76 0x38c03e866b0786) (w 0x16bc27443ef865e 0x17a404087cf13b6 0xcbc1e1866b07de 0xbb420b43ef80fa))))))) (q (q (q (q (q (q (w 0x1cdc156875e8863 0x25fc20b802b08ca 0x8141998431075e 0xae03e83ef0b66) (w 0x3ba429d88df0d21 0x212c156ce8b06ee 0xae1f7807d0056 0x245c26289db0a1d)) (q (w 0x17a409987cf0c52 0xae03e83ef0056 0x272c70681d30ec5 0x12c41dc82ed17f2) (w 0x12d21d7c0e30056 0x2c441243ef8f1a 0x76c2c4810f022e 0xa3463b8b1503a6))) (q (q (w 0x298424581db87de 0xebe01583af17f2 0x1d8c1be87c90551 0x1b5c2f684c30af2) (w 0x1b6c03884c1123e 0x31d420f80028553 0x213c3ad837d0212 0x21fc36d82a9106a)) (q (w 0x13ac25883b900e2 0xe1d780e30056 0x50c11c80490ab9 0x6e425f80dd0282) (w 0x20a408d891f036a 0xaa2024c51f1866 0x1241dc807110fe 0x38c441802b00fa)))) (q (q (q (w 0x14543714049865e 0xb0c3c281e50a26 0x1974446841f10fe 0x212c427881d06fa) (w 0x1243f987a3106a 0xe1e1802b0006 0x2c5414685850ce9 0x12653083ef03b6)) (q (w 0x1c63a68be108e1 0x11a459980ad0e3d 0x223415a84db088e 0x1c41e8836b0ec6) (w 0xfe436640ad8e2a 0x4b41e641419a32 0x7240a087388287 0xc05681430eb6))) (q (q (w 0xf0c03e81010056 0x12cc485884e8007 0x2c541768c77040a 0x442056cbf90516) (w 0x4460d9871d0492 0xcdc07d8117082e 0x2b407182050666 0x40401580030b66)) (q (w 0x50e684884e815b 0xac05687f31096 0x148c02440ad8006 0x1f458a87e90e9a) (w 0x25fc10280ad0056 0x1c543a640498006 0x1241e181110367 0xccc19b80fb022e))))) (q (q (q (q (w 0x1f42d9820512fe 0x2b4001810101c6 0x136c23487388093 0x38e40482b5057a) (w 0x406427837d0732 0xc01580490fe6 0x1db2001c07d015a 0x3ec2ed402b8052)) (q (w 0x352439581fb066e 0x1261cf82b50592 0x1f62bc85730c5d 0x9c412980d10bed) (w 0xcdc028801f03ae 0x2ce443c8b150666 0x2b615f8e8b040a 0x124164809f0e55))) (q (q (w 0x1cdc6574049873e 0x44628c8c7710a6 0x147c39588af0dd5 0x76e3f68e1f039e) (w 0x6dc722811b0169 0x1c6211cc6eb036a 0x335c37e428d82ca 0x24543f942a98a3e)) (q (w 0xf364758812875f 0x1cca1f7c45b0ee9 0x2cec7bd882f1c72 0x4d437883ef0e7e) (w 0xb242d144178006 0x4443c74431856a 0x105c00181350eda 0x1e2a088c7f70092)))) (q (q (q (w 0xdec1bc822503aa 0x1f41cd839f162a 0x160c088822585da 0x8943f441118006) (w 0x44600185830222 0x1a7435b837b0095 0x1934141820b0d8a 0x19cc08b810f0b4a)) (q (w 0x82e17683350cea 0x160c3ba82838992 0x1ddc3b2876d0efe 0x1e0a20bc003026a) (w 0x12fc259890b1dd2 0x1ddc3b283350416 0x105c105c76d05da 0xc09a85830efe))) (q (q (w 0x13fc0af88ec882f 0x16440fd89c70a3e 0xbb44e58333066a 0x446088841703b6) (w 0x2fc18880e909e9 0x44422dc5830b66 0x122e00184170fde 0x228c0af8541173d)) (q (w 0xbb419a80fb138e 0x44420b80bf10ba 0x1e0a088c3c30916 0x1e0a0afc89310e2) (w 0x105e26480ff12ee 0x122e09e801d0c19 0x122c3c1837d08ed 0x57c444806f07f2)))))) (q (q (q (q (q (w 0x22a4306406f8eea 0x57e3c7813d0a76 0x295c23486d91375 0x1bc0af848b8e2a) (w 0x44400181350eda 0x444438853e80df 0x147c66b88ac82bf 0x160c11244b190ba)) (q (w 0x57e0af8003044b 0xf6437586c90a81 0xd6447f8e4507f2 0x444001815f10ba) (w 0x3a7c3a6415f80de 0x44427387150ff6 0x424634435982be 0x31da25ac49f104a))) (q (q (w 0x12d421c84c19462 0x57c1ac84e7017e 0x16b2037c11100de 0x3ec08481b51146) (w 0x3b5c23b411190ba 0x1be1e1806e82bf 0xa5c34f804f14d9 0x2c54686829d03ca)) (q (w 0x45c087837b06f2 0xafc17683350732 0x1dfc3b687650eee 0x10e6217806e86b3) (w 0x224c42c8e25105d 0x10e4037887b1c2e 0x1d7c3a289728873 0xcbc77480e9082a)))) (q (q (q (w 0xd6443d895510f6 0x10e4001813500de 0xe1413c8992882b 0x19cc33a83190b4a) (w 0x1fb415f89770732 0x1e343f787f71c12 0xa5c14e427980de 0x52c1ae8a6d072e)) (q (w 0x2c5403e81d5036a 0xbb419a80fb021e 0x1bc1ac8279052f 0x9e620a8003026a) (w 0xc09a845b06b1 0x9e603787ef04f2 0xa761be85451119 0x1bc1ac829704f1))) (q (q (w 0x9e620a8003026a 0xc2c1887103f1 0x229c25441f98c06 0xadc41987b31c22) (w 0x160c1cf88711126 0xc0fc860300de 0xad446441f984f2 0x9e4037839f11d6)) (q (w 0xad413b435983f2 0xe7c438889311d6 0x9e403781f906b2 0x382407f886683f3) (w 0x80c19c42778fda 0x34346894359822e 0x75c12183590d3e 0x2f2c1bb835b0096))))) (q (q (q (q (w 0x18cc317847d0c8e 0xbb42c185b300fa 0x1dd2025c1330ac2 0x9e413b8297082e) (w 0xc09a81f900de 0x9de38a83108487 0xa121c24304f2 0x90c13c806f0096)) (q (w 0xa5c14e87828097 0xc09a804b04f3 0xf0c12181f900de 0xadc1bc86d28097) (w 0xe7c1cd87ab1c2e 0x385c4ce406f90f6 0x1be43d806f105e 0xe001804b09c9))) (q (q (w 0xfba025c1db0639 0x158c31c41358052 0x14c40c041f985da 0x367473a81f914e6) (w 0xea4025856305da 0x60600181351cd6 0x20b442882ef1091 0xb0c1bc80a283f3)) (q (w 0xe6c0ea820901a6 0x1f458a8c77073e 0x826127804305da 0x3cc2b182ed0c66) (w 0x1dc6cf4243865e 0xe7c53f864d1996 0x12547bc8a590486 0x3cc2b1862f0c66)))) (q (q (q (w 0x20ba03bc2ed065e 0x158c31980770412 0xbb419781f901e6 0x1de30f80030cee) (w 0xcbc1e481d301e5 0x6e203bc61f00ee 0x24a405a80f38646 0x27c59d8cf683a7)) (q (w 0x12c0e980f300f6 0x1de001818100ee 0x1ce20c0c2f91095 0x37920e9c84f1e7e) (w 0xf7c1e88c310662 0xc3f987f50fd6 0x2dc22a8fc28413 0x3f14079807b013e))) (q (q (w 0xbb400180291b02 0x129c104c6ab0412 0x1de03b8003065e 0x233426742438516) (w 0xc03b82430052 0x2124700873a80ef 0x1dc19782088487 0x16743fb40778006)) (q (w 0xc19787f315ea 0x81458a420980ee 0x21440568848849f 0x3e82056c0770006) (w 0x93c63b814b138e 0xcbc10480ad0aa6 0x1243b6407780ee 0x8943fb8077008e)))))))) (q (q (q (q (q (q (w 0x43c0ad404980ee 0x12e459e89dd009e 0x156422384bf170e 0x3b1c279850b0ab6) (w 0x129c3f5840108f2 0xc3c687f50096 0x1d94141877e815b 0x1dc2c180470eea)) (q (w 0x12405682ed00fa 0x184023820a82b7 0x1dc2c1815b008f 0x335c722415b8092) (w 0x1e5a05ac09f016a 0x8262398b27127a 0x16408785b90875 0x36745368c771d8e))) (q (q (w 0x130402cc479110a 0x2d4253820b8412 0x56c0798e5d0142 0x1dc2c18003015a) (w 0x63c030415b8092 0xac1be8003086a 0x93e0ad804914e6 0x12403b8583008d)) (q (w 0x2d40794047849e 0x254a0edc1db049f 0xe5c25f850b13ae 0x76c46888670656) (w 0xc3fa8049008e 0x1260ad87fb0fee 0x1dc2c188cd0415 0x11c0798e5d0142)))) (q (q (q (w 0x75c37b40478092 0x56e21780468093 0x2012037c58300dd 0xddc43d880f07d6) (w 0x11c03b806f0736 0x2162037c15b0006 0x5a41258b4b10f6 0x11c0ad82ed00de)) (q (w 0x3c4246406f8006 0x14c466481970946 0xe142ec899282b7 0x3a2c33985a50c9a) (w 0x1fd43f78e091b1e 0x1faa0b4c7ed0006 0x1fd40a581651e5a 0x5a633b8168832f))) (q (q (w 0x3f6c39587370621 0x1fdc0b484a70fd6 0xc02487e90fea 0x7f40514169808e) (w 0x2aac1bc837b021e 0x3444051c04f18ee 0x10d416a824b0aa6 0xc176835900fa)) (q (w 0x10fc02c41d7857e 0x28c4434059903e 0x16412585531a22 0x1f415f81d7094e) (w 0x16600182ed06b2 0xe5c1a589c70efd 0x154c6888c770296 0x5a4176805910a2))))) (q (q (q (q (w 0x11c03b85830092 0x287202cc06f0006 0x175419582bb083a 0x1fdc3fd82bf1eca) (w 0x12402c87ef0fea 0x32c203bc0470006 0x28e03b80590006 0x52c1a589c70f05)) (q (w 0x154c688888d18ee 0xbb402c806f0146 0x1dc064804700ee 0xe7a023c04700de) (w 0x1fdc014876d0862 0x33b426b4059885e 0x1fcc038812d0b3a 0x1fdc023867709ca))) (q (q (w 0x8f202cc0590096 0x21fc5dc87c90ca6 0x1fbc3c6859d0dae 0x3ec3df84bd0922) (w 0xf44500872b0bb6 0x1fec2ea802b0fe6 0xc02c87f50fee 0x1be10f84f680b3)) (q (w 0x1bac04f807781f6 0x139402c40a38bb6 0x9b45cb4059808e 0x3261bb8677070a) (w 0x254c0b4c4571439 0xc6406487fb0baa 0xe6433985a50c8e 0x1fbc3c68e091b1e)))) (q (q (q (w 0x1fb43fb8059057e 0xee20ebc0030fea 0x75e0eb80590812 0x75c3fd85d51775) (w 0x16400187f50fe6 0x16dc22040598fee 0x29e4500808708aa 0x11c2728058810f)) (q (w 0x16471688d480b3 0x260a0ebc0470cee 0x87e20e81db8936 0x3de47bd8d8f0ce6) (w 0xe6c13a83791c2e 0x1eac425882f073e 0x1dea0ebc05903ae 0x1ba11ec775198a))) (q (q (w 0x6dc0dc80fb0006 0xa411e806f816a 0x2174308428383ae 0x1dfc4148dbd0517) (w 0x75c0148283105e 0x269c2e981f08507 0x3a2c32383771326 0xafc1a484c90ce6)) (q (w 0x164141824b065e 0xa7600181d7086a 0xb562f283971f25 0x22f414e883d1096) (w 0x1640eb84350506 0x11c27280030052 0xa0e087895683af 0x12da145c8290515)))))) (q (q (q (q (w 0x3814383846f0796 0xadc68882e105c6 0xcd214ec675072e 0xa0e47e86a10506) (w 0x224c4228c290271 0xc4aa8187008e 0x13940eb813980b2 0x1dc0db42ef808e)) (q (w 0xbbc45e80b50372 0x11c27280030052 0x50e662814280ef 0x1640a1889710b1) (w 0x20bc4348f6c8287 0x75c03b88bd0286 0x11c27280290006 0x50e2588a7280ef))) (q (q (w 0x2fa0ebc203066d 0xc5c03b42ef8ff2 0xdac3618d0e85f3 0x10c3b186a118ea) (w 0x25543d988450962 0xe6c1be837906f6 0xa43c781390b06 0x203a09cc05905f2)) (q (w 0x21ec4aa431190f6 0x138a09cc13905f2 0x156c1948647085a 0x14ec081867312d6) (w 0x27647748771097e 0xa403b8003008e 0x217428382a885f3 0x37e218ec4e50553)))) (q (q (q (w 0x370c057432392ca 0xc7442888210e7a 0x2764081832305de 0xc023807709ca) (w 0x16ac42b42ef85f2 0x20243cb863508aa 0x4dc3fc880f1016 0xbbc0068013002e)) (q (w 0xc19782f909ca 0x1b92177c077008e 0x2e0c52c82871132 0x3c4c53e81e50936) (w 0x107c4a785830586 0xb1c4be865d06fa 0x1df43b287770f06 0xc02c80290efe))) (q (q (w 0x28c163c2ef050f 0x1acc0f240a38006 0x197420f82c30592 0x12c41be82d7111a) (w 0x1dc2a1812d033e 0x4e402c8187058e 0x1d8a17cc00305de 0x27fa18ec7410392)) (q (w 0x37e419483dd0a16 0xc741be82d712ce 0x61c03b82f90146 0xc177813900b2) (w 0x30f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15772106807),(2,1805962143481282566),(5,98967590600839),(8,810742502202130478),(10,98967590600851),(12,657604719695413264),(14,9335137991967364071457),(17,4169428061658695327751),(20,1523743),(21,12483543098),(27,1058448726903808046),(28,1139532211961094177),(29,1058469619772219438),(31,824251650810216583),(32,1035947775626207254),(33,7583637536),(35,131953878523959),(36,16106512419),(37,1008908575005065249),(44,131953878057015),(45,119309226369078),(46,94018043199622),(47,8892317015968769466414),(48,131951999451169),(52,66195625441946408410243206),(53,4697825302),(54,8633913992795328143406),(55,8264979101967435808801),(56,837753100487311415),(57,1085481871016599688),(58,131956496031856),(59,131956429242423),(62,7718346802),(63,120407194689582),(64,76473450479738443814740082),(65,79724190687278),(67,62129588002833),(68,8892366578101772877848),(71,309515234700982517364443725839),(76,596751179531057170876994838664),(78,18943588275730673426828129971967541266),(79,87420906364974),(80,87420772114478),(81,1080966174881538094),(82,86871284777103),(83,648596970684858415),(84,711647365468045359),(86,76471420797366561929543713),(87,58829979566097),(88,284756435538836109223329415174),(89,393696066022225067278007132198),(90,1008893737302343713),(91,1053968762749452302),(92,12214255649),(93,6899793932026177134622),(94,1382623778508455942),(95,123709756555423),(96,30238717501447),(98,1062978719373680686),(99,279804675381667572573282582534),(100,42041784868923200195219895377486741538),(102,15100985398),(109,557139213525034809871573442587),(112,1080984319642722416),(113,8892366595144202723375),(116,9335110970917543682163),(117,9003029042994028437618),(119,309520072802662002024380063776),(121,716150413795483703),(122,58830785044494),(123,8117526762519073603724),(124,131956429209654),(126,9335061409874655526944),(127,139104396075105),(128,76171219002316782209294383),(129,1139534415011528849),(131,123707272880182),(136,716155907326984215),(142,20605366676720917908702815054700265506),(149,716150413795844187),(151,63228496027733),(152,1085496718316118062),(153,9335137998015013797935),(154,1080987068354773024),(155,1597611),(156,131953878032416),(157,76473450479729094610018351),(158,139104395567159),(160,1085491218274721838),(161,9298167903587106406433),(162,27202971011358380089663510),(163,626470506330021851826008490128),(164,47757182024720373359706167),(166,5963280979563838061115823297224710),(168,68725986926624),(170,542252195393146083993696067611),(171,76170591758951444411998296),(172,14942272559708702466054),(173,9335038892979856285811),(174,2150190460838583491911745569669126),(175,517946946456313902),(180,2535581007550024214238960537632802),(182,7650852897),(185,120408805466259),(190,986391132329042035),(191,1139531112583585889),(192,8855491124144945102947),(194,96768432128015),(195,1080966172734054446),(196,1135039062123225120),(197,16175079629),(198,8670956112923382145139),(199,563013182924087356),(201,1139531666031222972),(202,123315045737123897359466521),(203,8633913983448338292794),(204,517976086736068646),(206,1080950779504500769),(211,17614360255189675965759039053645365262),(216,716157013214765191),(217,8892344060109272858648),(222,264949393471234821048244518918),(224,284756435760206055202703540255),(226,284757342565251200929826529286),(229,837753103239094330),(233,76170812786576019994140704),(235,30239724060679),(237,289709707295992024076676071458),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(246,563012083009675306),(248,1139544861982556253),(250,123709756686523),(251,8855446061754821632026),(252,72544183289055314472419360),(255,255045873156951779398740230154),(260,539789917021660391287575502903),(261,539789917021660391288380809271),(262,10847144912192706764806),(263,100616656707630),(264,92919940833326),(265,8486511180838037700742),(266,824256599686324359),(268,100616522227758),(269,100616521916462),(270,127004801294382),(271,289709707295992026825455140898),(272,1035927981128999046),(274,8522913708450244837408),(275,68726725247035),(278,1139543210299244725),(281,15503745078),(284,1008893738040541217),(285,72540936247717696440295471),(286,1035951070201651230),(289,8634112133582786740238),(291,8855491124144340860976),(295,67705712480981069852950561),(296,17531121683048928624328710),(297,10994736881380184383498),(298,102815948431406),(299,129204227498030),(300,1080990366688133217),(302,102815813951534),(303,129205167022126),(304,53331481591822),(306,8707921672960638025775),(307,1053936882281431087),(308,1053944578930204810),(309,626470506329990310133056618611),(313,264948790447220592726694248454),(315,72846082540415167083528247),(316,76166569652601208942370846),(317,986341646855823382),(319,1085494517749325969),(320,11289668611578869841938),(321,136122750940505587311341935528522224320518),(322,1080966727187955758),(323,1135039059976241207),(324,9298240006267967332398),(325,1080951332011900974),(326,15101288607),(327,8855473083357954695190),(331,5866582561836069412897),(334,2609342375598761266881797845322131922003181601),(336,97318256042030),(337,97318255845422),(338,8523238029752802369582),(339,8634085152667086880794),(340,76473044606296539295260718),(341,96768433111086),(342,139103321333807),(343,139102985125913),(344,16617317566371062020419462410365296663),(345,5866740218609621458986),(349,62129655111721),(352,1058448728111824942),(355,1080966175753953326),(357,8892267460977691680800),(358,97318390079534),(359,8892366574258851520558),(360,97318121644078),(361,132503030800430),(362,393697275058905290334533967905),(363,8389435452),(365,797231703320035375),(366,1139534413803511961),(371,4612203991212367454255),(372,4612203994514123972699),(377,11289668611578937106450),(378,11289920815357093109778),(382,102816485367922),(383,1080966174814453792),(385,102816619585650),(386,126456119214177),(387,102816350888050),(388,18777373921610175507295451209581977614),(389,1080984317696565360),(390,819754100241612915),(391,837768498751094899),(392,131954481946656),(395,16980385824),(397,563008783870550061),(398,1134990678645768225),(400,819742003801415710),(401,1139542662220808336),(402,8892344060107394514977),(403,69521499588894111855665174),(404,1080987620392665232),(405,563013182924087388),(417,8043600158138682769478),(422,20771499883880000182899046885772976150),(423,70730425426523139070091278),(425,5111736728759209456951593179406369),(426,4243215062696504606751),(427,62128917127200),(447,508960086354550795),(450,307039355139028688265558687778),(454,1139543212648243352),(456,87420234481696),(457,8855473039376483287072),(458,1035951069262037025),(464,264950301936685116531574824986),(465,9335156013512968044752),(466,50029926801419),(467,12550840467),(468,1035951070201561121),(471,8486339997317047181359),(473,1008893185600831521),(477,837748699420696601),(478,626470506403804308026464575664),(479,4612203994514123972650),(480,76171219020333935068840108),(481,1925315),(482,6510231574),(483,63227824627743),(486,1134986274894372896),(487,1040424983082360878),(491,8560329705973458714759),(492,1085460979356147758),(493,1085494518957285422),(498,1080987614889164912),(501,76473413581746696768422033),(502,6862873399192055111727),(503,1080987066474692638),(504,131957033541800),(505,7584129121),(506,1008913529519095841),(507,1085460978416574510),(508,132503030603822),(510,2515298597644288676382993774362650),(513,313080549067172026095517303367296354607130),(515,563013182521303071),(518,1058466319626756211),(519,119860459298954),(520,128656552321162),(521,128657491845258),(524,1013430326776119450),(529,581901641973834143579191197742),(530,1139543212648317146),(531,8855504637149830373548),(532,1013396787845799966),(533,9335061407675028258841),(538,128657893703713),(539,309519468155257730725195366432),(542,2535556246331128585939734977830938),(550,284757342565278252214606102559),(556,8080390061294441136160),(559,70727547518295753483837466),(560,623994323614131752908215287838),(562,1139534415279964305),(566,72846082540399774591836193),(568,56630754861081),(575,1085458779393286190),(576,66194370739048437453832234),(577,131953677353057),(578,7717969945),(579,120410684416114),(580,1080950775141892126),(581,72846304040960040978726945),(583,2028481148238507381264156809486359),(588,1675407238754009140),(591,1135039612349022232),(592,344405803063988872269679180489533931503648),(594,8855256872087565099034),(595,1139539363686473843),(596,138553498427496),(597,1139539910891774067),(598,8892344040315849678878),(599,6912933970),(600,1134994527540445230),(605,78622665531409),(608,716135566630379547),(611,1085464273729814560),(613,58830448975883),(618,76473450479735145682714805),(620,123709822918678),(621,1085491219214647472),(623,1085491219483205826),(626,1892466),(627,1139543212648308930),(631,132503030833198),(632,842268248410013742),(635,8633913987296629211182),(637,792726452881645614),(639,1058437182568620078),(640,1049465718582886446),(641,7157994304219489812526),(643,139103321333863),(646,6899902023371278147630),(648,76473192009122788559372335),(651,1837537374155579424),(653,1040428282355720238),(654,37480390175752495332687944),(655,87421443170350),(656,1013430325701976209),(657,1085491219952844953),(660,1139540462795399282),(662,1139543211574403187),(666,139103053611202),(667,1139543211977056371),(668,8486484158688436879385),(670,98968060395688),(672,873792346625630342),(677,8388993069),(681,4243233054552609906714),(682,1058448727105191982),(683,8301971640721771012122),(687,68009751716821543875256351),(690,1139543212312338478),(691,194621209362531),(692,765704855117422638),(693,7158129427602614665262),(694,73753109108662251763974322),(695,1859767),(696,15705333875),(701,101716235460654),(702,1058465771481809034),(703,842273747646120104),(704,8892393593657189785646),(707,8486213926216307843094),(711,981871590386360350),(712,123155503128600),(714,15502589985),(715,123708078497937),(716,8670987648018592907310),(719,63778587426889),(723,13282160193960348811304),(725,716152614697680912),(728,8486484145494297346078),(730,96768164454446),(734,58639654475795856079536174),(737,30238717501466),(742,1085460978416599086),(743,98967590625448),(744,500184299868538469886584078382),(749,87421241925678),(751,563013732679770189),(752,792726452680319022),(753,120410080870554),(754,48058601809353645907959855),(755,1139539913039372334),(757,30226244885682719197118474),(760,8375664084310824402990),(762,66195846802871445372493870),(764,1035927980054814774),(765,100615985438855),(766,255045874817356898918243418118),(767,6936818037214422122542),(772,62128917250080),(775,62129655382063),(778,93469830922286),(781,842268247806033966),(787,123709890822338),(789,63227824627734),(794,58830785044560),(795,68312389427989571186147442),(796,68727195058226),(797,9335115471769533120691),(798,15235440754),(799,15235178610),(800,14161436786),(801,124808731189362),(802,1099006966033170546),(807,170160293181962034983775755310433935966214),(810,13724936101522781667380),(811,1053936882281472047),(812,139104664068210),(815,1103511663695790195),(816,65891770349261106879070289),(817,16443482301),(818,8264852962146884255774),(819,1499250),(821,15436529779),(828,76170960693819721980370974),(831,76473450479738993033240623),(834,1085468126920122414),(836,1085484072456175761),(837,9335115471219240378523),(839,123709555228817),(842,87421510311982),(843,1139543211977146562),(844,1751918947952836614),(845,14698143879),(847,1823976541990764550),(848,14315123789751604543522),(849,2312442300355490579888528234397714),(850,1841990940500246534),(851,1058470171943985198),(852,15089887040847405711394),(855,63229502775399),(858,3350817),(860,7158178970497050525742),(861,8633918497493259206703),(862,14315123789751805820960),(863,3187043),(864,579414578187585191953046585391),(865,3186983),(867,3186987),(868,1040428280677720110),(869,2271877479334687806636249575604240),(870,1085491220087062704),(871,3186995),(874,3350835),(877,1884195),(878,986391135013650600),(879,1787984033285242952),(880,797231153564221487),(881,1824012830304206920),(882,1837523629186318408),(883,70730204047595803460943903),(884,3318099),(885,87421510361134),(886,3154403342),(887,8670951602178875449390),(889,139102919286962),(890,711649014735487006),(892,1058449279075696686),(893,1058448728715903022),(894,1035908187906162790),(895,70730204047590300332580890),(896,1080944184179867760),(899,277330306866150144393750085666),(901,76473192009125537338515503),(902,8486511180288684195887),(903,8633923006042299793455),(904,100066228879406),(905,1053922586415644778),(906,132506252230809),(908,15101288602),(909,15705358563),(914,1747451636638908488),(915,12470512453669106647110),(918,995374690136760351),(919,8671005642624953622574),(923,1139534413803233425),(931,684627416971264024),(932,981868289368571926),(935,15502893139),(940,1053962721878499375),(944,14315123814493904920648),(947,508965588677959771),(948,132506990739537),(951,9335065931621728469106),(956,3691708067332390294966705320280096),(960,67707889363445742870134839),(963,71031291804385585078034547),(967,1134993971475644446),(969,1058452577609695264),(971,981864992377716826),(973,1008886590141939808),(974,72846082621489861283414185),(975,114906146594907),(976,76171219020333936612573384),(978,70729023460508926341382190),(980,15101198429),(982,1085460428459401262),(983,139104395993307),(984,58830046847058),(986,1135006073687965820),(987,98967590600871),(988,2028466290540331967985382945153030),(989,123709756555418),(990,1085494515199189038),(991,6912933910),(992,8080516178031087247406),(993,66195846811884692343840814),(994,842269897073451054),(995,76171182131347189529133243),(997,517972787932651562),(998,11878760480),(1001,1080943079433035808),(1006,123709756555451),(1010,1139534415481421978),(1016,1085466478256726062),(1024,1139543212648005808),(1026,131951059394592),(1027,8892393609601316421777),(1030,2028389531003566467373077434023942),(1032,8670987639222432776239),(1037,72846082657523057020125360),(1041,819742553691848850),(1044,131952066846832),(1048,8892204429277157007406),(1051,842257796807712799),(1053,30226503176133495952130062),(1055,711652310115606558),(1056,1085487363003785247),(1057,842266599142613106),(1059,9297969755651815940211),(1062,87420704317478),(1065,1080950781651451934),(1067,8486322022506594091054),(1069,581890458266155952502844833838),(1070,10671448110),(1071,9335065914029139451950),(1072,129205704024110),(1073,6980165667),(1074,9334926302438073712686),(1075,1135009368396988474),(1076,1035951067181686880),(1077,7158178967747667476526),(1078,1053962721878532243),(1079,58639839069339031471800366),(1080,139104396075040),(1081,1135030257842610208),(1082,747622829058678806),(1083,1135030263882711072),(1084,463901001410535466),(1085,7583686688),(1087,925769),(1088,1085494517749325870),(1089,8671005642624014049326),(1090,7718191139),(1091,481917598943272974),(1092,123155906691105),(1093,7158178972145177116786),(1094,8389091376),(1095,8634062599486658658419),(1096,139104596893867),(1097,8389091360),(1098,87421241876526),(1099,569500477484795082879218933807),(1101,1139543212648317130),(1102,284760062722118820233354772514),(1103,139100771729562),(1104,8633913992795328397358),(1105,87421241843758),(1106,15089887040847741313058),(1109,85221144477754),(1110,1134987379708313724),(1111,837756952268292154),(1112,2109618216107070640640704792248352),(1113,9335115471219240435867),(1114,623994324019964645924823834769),(1115,343043510197208535311452142996939453628471),(1116,4543799527835852444773783322329120),(1117,76472860107349846261448720),(1118,1080990369439793182),(1119,76171182126821589870043170),(1120,123157516853302),(1121,14942272545964605792262),(1122,9335137998562622144688),(1123,1080990369440022686),(1125,842260551895662682),(1127,15435980855),(1131,8634112174264918368306),(1132,62129319755814),(1134,8633787858466026315806),(1136,8634112177563386011744),(1137,72541415899094609534763040),(1138,1085497268004847784),(1140,878301985043111950),(1141,3154378769),(1142,554655776368823889530309689377),(1143,1080950781652041758),(1144,94018915745931),(1145,120410617757855),(1148,1135037413930401964),(1149,102816753819802),(1150,247605841542286926641138581510),(1153,7718240341),(1154,1135030261601239156),(1155,481917598876090382),(1156,1134993975368638494),(1157,68727194927154),(1159,1548320),(1160,8486322022507198136366),(1161,990912328639144095),(1163,15436898419),(1164,129207784136843),(1166,129207784038539),(1167,7584145496),(1168,1139543212648317098),(1170,10133889074),(1172,128657558593683),(1174,134704738500723),(1181,134704335569011),(1183,1085497268072161425),(1184,986391134678106271),(1185,1008889883105959959),(1186,1139543212312363181),(1192,131951059410991),(1193,563012083009585200),(1195,1751926095852224527),(1196,131953543487632),(1198,819734299166367770),(1199,119856968925274),(1201,87421510361227),(1203,15101173912),(1204,842273747041992818),(1205,15101296841),(1206,1035907085977788447),(1207,1139544861244612796),(1208,129205165998112),(1210,68726658130005),(1211,8389550168),(1212,247615513981974117185715519494),(1213,986391685037965471),(1214,1135009371282341918),(1215,56628540203033),(1216,1053968771272794192),(1217,31738103172507353634668578),(1218,1080990366620311584),(1221,1139540460647653546),(1222,1058469622188712051),(1226,62128917282848),(1227,30239724142623),(1228,14942425704640249831496),(1231,14351814606019314769930),(1232,120960977617043),(1233,563003285842886688),(1234,48383209693215),(1237,53331280142350),(1242,15101263953),(1243,62129319977034),(1245,123709018407064),(1248,15101296721),(1251,10671570967),(1253,3691397145),(1254,72544182757539843632652302),(1255,986403780672577675),(1256,3691397151),(1257,9334894774494520754291),(1258,6936818044912748806259),(1260,9335133493865563725938),(1264,15053047625036465766440),(1272,139100771729567),(1273,15089999657227509891106),(1274,1135039062526025840),(1278,37783101205464172722520098),(1281,10671538191),(1286,1837530777085706321),(1288,139104597278907),(1289,63228831555672),(1291,10670497807),(1294,309519165960696303667630112802),(1297,247615514018863101183751503878),(1300,143617366974359995321851920390),(1302,8855473063568490938456),(1303,309515236545922659105659748386),(1305,120960977551387),(1306,309519770128440199103352733756),(1307,6899902032168378056819),(1310,309516747924517576079019769890),(1313,132505110052889),(1315,139103321907373),(1316,14160543766),(1317,1085454381278830623),(1318,1135035761440931872),(1321,1134993975234273310),(1322,1450016),(1323,86871620321313),(1324,58830449516621),(1325,1139540462862540915),(1328,14630674533),(1329,15906463915),(1331,1035951069798907993),(1333,120402764980251),(1334,517946396431958042),(1336,68723436552224),(1337,1135030262003892257),(1339,8633913987295756763182),(1340,3154460689),(1341,68727195009084),(1344,30238717501454),(1345,6509821969),(1347,3691274262),(1351,76473413581726354863652979),(1352,63228026224662),(1356,100615985512595),(1358,1035951067181613073),(1360,1080992568865276009),(1361,100615985504398),(1362,6107160595),(1365,62125561430054),(1369,58830046847002),(1370,563012081197621296),(1374,8389042208),(1375,14315123789751940145186),(1378,14905419600110645796898),(1380,50033282244619),(1381,102816485294234),(1382,819754099772031030),(1383,68727195058258),(1385,120409141239978),(1392,139102986346675),(1393,120960977551507),(1397,12550660238),(1399,1058470171877130378),(1403,1049465169229701254),(1409,1103481976277581939),(1410,873801694353547418),(1412,5111761502069724888022543034572896),(1413,873796744135131270),(1418,63225878470694),(1419,29922832695026112912244742),(1421,139102919409823),(1422,986399381619040371),(1423,100065759912075),(1424,986399379404505203),(1425,8486511180284925698087),(1426,562982392705753130),(1431,129207784546474),(1432,86871082655759),(1433,6912868366),(1434,62129386676241),(1435,25840670990358),(1437,131956428898385),(1439,12550660246),(1440,1085496717980688557),(1442,62128917135374),(1443,6912819214),(1445,68723436568618),(1446,15089999657226100555808),(1453,981863889644036127),(1454,126454440976414),(1456,76473413581726355199197299),(1458,8855148803293526229022),(1459,9298244509318241452204),(1460,100615985512601),(1461,986399381686542483),(1463,68725987041360),(1465,1053962723422060682),(1469,9298140881440928964640),(1472,224308023312483),(1475,58829979648014),(1476,1053944578930204827),(1482,8634112154473641828406),(1483,9335151511563211866284),(1488,107212987293711),(1489,8855491084563197567006),(1493,8486484145494296870934),(1498,1135039055345377392),(1501,62129655570479),(1502,8892141388778314014750),(1504,139102919286954),(1505,2028471242300489109506482273075206),(1508,16174030880),(1510,1053962170175938590),(1515,86871619870750),(1517,9298140884736309698590),(1518,15053101674829869383732),(1519,517972787932479526),(1523,684627416971264089),(1524,76171219020333935337275560),(1525,15033630809),(1526,711652310518538270),(1527,57181517307951),(1529,1135035763588563019),(1533,127004197142558),(1535,12282019937),(1536,277330306866190676790396420130),(1537,1080963972637270070),(1540,25840670990362),(1542,87421443252359),(1543,1053963273782313164),(1545,8080367511959618453526),(1546,517972787999858726),(1547,1134986279256858705),(1548,76171219020333934464827560),(1554,12282224787),(1555,15100256337),(1560,517972787932651570),(1561,76171182131329593450250374),(1562,1135039055211135064),(1563,76171182126845782951591986),(1567,1053963273782337650),(1569,139104395952301),(1570,1139540463198101692),(1572,124806650757288),(1579,1135039063264878779),(1580,139102919409851),(1581,1058466323049701515),(1583,76473192180282118280675443),(1584,96768432914478),(1587,1053962719663906930),(1589,8634058098083973283866),(1594,3691298841),(1595,63225878470678),(1597,1139513522210095258),(1598,1053941280395296874),(1600,1080990365010116638),(1602,8486484121854327742506),(1603,1008926170479853643),(1604,7584145425),(1606,8633913996085943459883),(1607,1008905284121591904),(1608,70730646661362233630933022),(1611,100065758928919),(1614,1035926881885814886),(1616,40686628233247),(1617,56629815271455),(1618,3691298847),(1619,1008893184392421391),(1622,32439284318227),(1624,1135035756071837744),(1625,1035914785915191329),(1626,134704738664600),(1632,106665245892767),(1633,132506990542880),(1634,7584145505),(1636,139102919475354),(1637,6510157856),(1639,139102516641906),(1642,563012082808102960),(1643,10671562899),(1647,10671497355),(1654,7584153617),(1657,9335137998015349260457),(1658,76473450416684750496833712),(1659,1053968771272278030),(1670,30239925592105),(1672,481918149437308975),(1676,132506252443793),(1678,950359589014364275),(1679,563012082338586656),(1683,12683968544),(1684,9297807599672186454063),(1685,1085494517279621265),(1686,62129319837744),(1687,5866740214211574890543),(1689,15101288656),(1692,481918149437284378),(1695,14698143894),(1700,96768164479022),(1701,3288653839),(1704,8389550184),(1705,1035907085978312785),(1707,819741997224288271),(1710,25840670990361),(1719,827480),(1721,517973337956999210),(1724,123159932780633),(1728,8634112174264851243098),(1730,72544293947000115701579948),(1731,824258247879999624),(1733,1008909131271159904),(1735,852065),(1739,7158160953350030549130),(1740,481939042305794095),(1741,1080962878159519856),(1744,9298244509318241558704),(1745,9298212975316300472413),(1748,842273747041992855),(1752,123155906461726),(1754,62129319632943),(1755,8855491099955487432747),(1757,8670956114573656211590),(1760,981883686357368922),(1761,131956831289415),(1762,1035914782559707169),(1763,684626314707828768),(1765,1134990677303369817),(1769,15704219683),(1772,9298212957725321977899),(1773,1058470170803527819),(1774,8633895941007986835498),(1775,563012082741289048),(1776,9298244509318174343337),(1777,1080950778497736734),(1780,120407194738827),(1784,9298240005718076661856),(1785,123709554401361),(1787,8264857497636711743584),(1788,1080987619050061968),(1791,1035947768780881942),(1792,62129319321614),(1794,1053957773471924312),(1795,7158178974346951868550),(1796,123157785288762),(1798,126454038577241),(1800,138553498501209),(1801,9298212923639857995875),(1803,131956428636249),(1804,62129319976974),(1805,8855094756801476157472),(1807,1008908581313396769),(1808,62129655578671),(1810,139094731194400),(1811,8855153307995417395312),(1814,7584096288),(1815,139101241565343),(1819,309520374886547457787579154472),(1820,7583563793),(1826,123155504037921),(1828,63225610018854),(1831,8633787845820836724762),(1833,1080947483117223969),(1834,1053921485226066024),(1836,563012083009536042),(1837,129207784169611),(1838,87420772081710),(1845,1053965468711075873),(1848,8264798946442770391065),(1849,463901001343385614),(1850,1008926173902356513),(1854,8633724795426053505040),(1858,30238717501457),(1861,7583793199),(1866,53332488224785),(1873,124807120380038),(1878,96768431890447),(1879,100066162573335),(1882,43985163116575),(1883,53332421484576),(1891,63228026109978),(1893,6510313552),(1895,25840603840534),(1897,8154397733217776050312),(1902,93469629595694),(1903,14315231909132372639788),(1908,16980386008),(1909,1058448727910498350),(1911,107212048482320),(1912,1013430876933537806),(1917,9335151512112028410066),(1918,12012937247),(1923,1548336),(1927,84672328212541),(1931,508963386433069070),(1935,58830449418317),(1936,2312442300355490579888528234397719),(1938,8634112156672665083962),(1940,59380809293866),(1941,563003285842821152),(1947,1053969871657287846),(1950,277330306866150144393750110242),(1958,842273747042099354),(1961,16980386000),(1962,139100771664031),(1969,123155906756641),(1970,563012083009585199),(1971,76171182126806199794270238),(1972,63228831555606),(1973,1139531664017686696),(1980,6510313504),(1981,6510215200),(1983,7248633891),(1984,8892393607402762928297),(1986,1080990365009625118),(1989,8855473103151311831054),(1990,1080943082922696719),(1991,1008885487811043375),(1993,3948067134974747607087),(1994,76171182126842491328790570),(1995,1080990369439449184),(1997,1080950781651591198),(1998,1080950779504091151),(2001,1035927980054610002),(2002,14160691222),(2004,1035927980457263186),(2008,481941788668846094),(2014,9298140877040935911440),(2015,9298140884737517305886),(2016,981871589849776161),(2018,70730646931601301017346078),(2019,72544035688044840194793505),(2020,1080987066475348001),(2022,76170370127790087701225504),(2023,1008885487811026976),(2029,508965587872243729),(2030,1053921485226065969),(2033,7158160953350030573706),(2036,409868250168680467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577041 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c145c28b1ca5 0x28e1638139030e 0x202c2728f930df9 0x11c0068013002e) (w 0x4e600180a300b2 0xca20c3c9d90205 0xddc29d8f530326 0x1dc02381871d16)) (q (w 0x28c15f81390006 0x61e40781028273 0x61c4a88f8d1399 0x11c00189d90272) (w 0x1de051807700b2 0x1a6419a80cf06c1 0x159c2e0805311fa 0x7f435486a10e0a))) (q (q (w 0x3e4c4438aab0042 0xde41bd88451bb2 0xafc745888d1962 0x1dc0248059008e) (w 0x75a09cc0a30006 0x132c47e8187822e 0xae455f86bf0ace 0x2d2c2f28d39056e)) (q (w 0x36dc1be888d164a 0x4e441e885910a2 0x12402c8047050e 0x11e051800300ee) (w 0xad402cce09098d 0x1de3f68047073e 0x176c39582c50709 0xccc19b82e501f6)))) (q (q (q (w 0xad413a88a103f6 0x19dc056839f0736 0x1fbc3c68047027a 0x28e014876d0006) (w 0x3f12056cbc9008d 0x11bc056801d1df6 0x1dec32385630c66 0x11c3be87751922)) (q (w 0x28c17680290006 0x22241fc88a08273 0x11c19981fb044a 0x4f409c82ed0006) (w 0x228209cc0a3008e 0xccc1cf81fb056a 0x28c176813d0006 0x4e4051824f008e))) (q (q (w 0x1dcc38a883e8273 0xa40c9c7710f5e 0x3d4a0ebc139008e 0x82c2c180b7088e) (w 0x1ec72e80a10412 0x4e40eb87af01e6 0x28e02380030146 0x1dd405bc4c91c49)) (q (w 0x2643aa40f38052 0x111c44a8f7b0f36 0x187431180fb0be6 0x2bdc63a8337045e) (w 0x228403681fb0442 0xe7c1bb82b5199e 0x139409e80030736 0xcbc02380a301e6))))) (q (q (q (q (w 0x39d431a83b28133 0x188c2238689187e 0x13241fc86750b36 0x1dd43b88889003a) (w 0x2e2448840f3886a 0x139405a81b9036e 0xc197809901e6 0x28c0238029027a)) (q (w 0x185c4c08c608133 0x9a433986470d1a 0x3ba442e8447097e 0x1ebc09e853b1ea6) (w 0x64c27280470006 0x26402380290146 0xfec5198bcc8133 0x174c1bb85bf1a72))) (q (q (w 0x19cc323868d0d22 0x1dd4056801d0992 0x2643be876d0496 0x28e0018029008e) (w 0x1c84056c53b1a31 0x1df412580a314f2 0x11c01480030eda 0x81472440a38132)) (q (w 0x1e343f787f3070a 0x3ec14882b281e7 0x19dc0798c77162a 0xae415b839b0146) (w 0x1fb2079c099073e 0x104458d405980b2 0x1a6402688b90a5a 0x79453680cf02b2)))) (q (q (q (w 0x7541018291157e 0xbb463b8b1500fa 0x3cc2c1805906f2 0xadc15a80a30c06) (w 0xe6c04c839f0572 0x1fb2026c003008e 0x32b44ab405981fa 0x20b45918abf120e)) (q (w 0xcbc05b8799104e 0x1641bc839f0006 0x134272839b0132 0xa5c79283ae809b) (w 0xadc14c40598006 0x34408b86a3037a 0x16841998337062a 0x38246c782050ce6))) (q (q (w 0x1e343f787ed0fe6 0x35bc2f2829c81e7 0x3f668881d90732 0x132441385e51055) (w 0xa0a07ec43501fa 0x20d4010808d03fa 0x3e4c44382990f46 0x3f41cb837b06f2)) (q (w 0x16407984350496 0x10d405180470c06 0x8604c8003009a 0xc3158197138d) (w 0x840518e0909ca 0x3f614b84e480b3 0x134051802100b2 0x13618b80218132)))))) (q (q (q (q (q (w 0x1fa43f9871507d9 0x16602380210132 0xddc1cc85e501c5 0x35bc33986470d22) (w 0x16429d8ee9097e 0x11c01080a30132 0x4e61dd874c80b3 0x1fa429d87151a32)) (q (w 0x26407e805882b3 0x28c010804d02b2 0xadc43c4021808e 0x1b342ac404d848a) (w 0x219c1cf84bf056a 0x1663f480470042 0xe6c1be89cb093d 0x2661768021008e))) (q (q (w 0x1faa051c4b10639 0xad405f84db0f3e 0xc3fa87e9073e 0x1dc014876d008e) (w 0xae479040fd8fe6 0xe7c19983370702 0xa43c741598736 0x65e07e81938042)) (q (w 0x19d42a8821f0a99 0xde42588dcb120a 0x20cc427839b06f6 0x65c07e80210f66) (w 0x22da0eac0fd1126 0x12c405f844708d2 0x21541cf82b509b6 0x65c0018021102a)))) (q (q (q (w 0x3f4449804703aa 0x39cc03d884c83ab 0x92c0cb884f040a 0x3f40018021149a) (w 0x3f607e889303aa 0x10d446780f30095 0x89a025c0fd0006 0x1b2c0a485dd0a8e)) (q (w 0x8a433986530ca2 0x2ac6c784c9111a 0xea43ba87650eee 0x10d4301888914e6) (w 0xc010804700de 0x2ae025802901fa 0xcdc00f804f0d31 0x39cc69c82eb157e))) (q (q (w 0x22345a58b25040a 0xea43b2877706fa 0xd4a027c24b14e6 0x20aa079c0211c22) (w 0xdf416b85e5112e 0x12c055804f01e6 0x8402386030052 0x12e07e8003086a)) (q (w 0x13e42282d5109d 0xa43c1877108d9 0x3f401580470042 0x1c54038402b8096) (w 0x11c02587e90fe6 0x20540a080a280e3 0x1274170856c8157 0x4442ac8335196a))))) (q (q (q (q (w 0x118c19787150d9a 0x2232079c4db09be 0x2022088c0f3056a 0x111c03d844307a2) (w 0xedc09b87a110ae 0x1c4088800d076a 0xac0558003065e 0x11c01080fd0096)) (q (w 0x21541be85e48223 0xb5c05941499072 0x8140a4804f06fa 0x8402380710202) (w 0x44402580fd0006 0x64c3b6402b8056 0x164272404b8052 0x1392027c02b00ee))) (q (q (w 0x166015804f044a 0xe7c15c8b4d0a2d 0x2934260855280e3 0x12c02c80030042) (w 0x30047bd404b80ee 0xae435487170932 0x2114419837b06f2 0x224c1cd839f0f66)) (q (w 0xac2c180470c06 0x16403b804b0042 0x13c04c84e48097 0x2d9a025c02b0096) (w 0x19cc32986cb04da 0x363c264859b0452 0x13e15a8603039e 0x25f4027848b0ee9)))) (q (q (q (w 0x1d943bb87830ee2 0x8402380290056 0x6ca027c04b0006 0x1663f481410776) (w 0xdf4015815f09c9 0x13c03780ab00b2 0x13e02380210096 0x7f433a82290531)) (q (w 0x1ba41f1872680b3 0x1be15b8ac50e0e 0x139203bc9f313c1 0x840158e0910ce) (w 0x1aa41d88bdc8133 0xe6417182b71e7a 0xec432a40ab9a22 0x1aa438487170b4e))) (q (q (w 0x164055837b06f2 0x20cc7088d8f0ce6 0x2ae12587b3108a 0x159c26581871019) (w 0xb5c0ec86a90e0a 0x2c9415b82b91a72 0x2ac446837d1696 0x180c04c824b04f2)) (q (w 0x11c014802b0b06 0xc21a804f0042 0x9dc02340038096 0xac27280030fd2) (w 0xc13c84e48007 0xac027804b0052 0x7243ae40038042 0x3f7453840218e76))))))) (q (q (q (q (q (q (w 0x141c7b3402b90aa 0x11e3bf859d1f36 0x21ca025cdf71c89 0x1d1a027c9170cfe) (w 0x3e3c1a740999486 0x2ce49683a28157 0x2e470f88af16d1 0xc07c40fd8006)) (q (w 0x86472e8a768203 0x4463348259000e 0x20a410d84ff11c5 0x4d408081111c5a) (w 0x44600187108203 0x19d20a4c1210bb5 0x21a4399814917d6 0x1f64334815f953a))) (q (q (w 0x40409a882f0006 0xc3f1887b0203 0x2cec2fd8482830f 0x4d609a81871ef6) (w 0x40409a887b105d 0xc0af87d88203 0x4040018106826b 0x17246c28ae2820f)) (q (w 0xaac5a3825707f6 0xe7c0fd82b51a96 0x1a9c37a8f85131a 0x1dec48b81010076) (w 0x1df20c3c1070052 0x1dfc3bd81870d5e 0xbc47df41878052 0xf445eb80b10e6e)))) (q (q (q (w 0x2eac7c285b1004a 0x1d9408081870ee6 0x33b439087710eee 0x1dfc3b6877b0b3a) (w 0xf0c05f41878052 0xaa05fc1870202 0x2fc25381d30d5e 0x1efa015c10105fe)) (q (w 0x4940bb86fd17ce 0x1bac0a480fb024e 0x61c083802b0bb6 0x1fcc644872a8057) (w 0x13fc0658018817f 0x236401281fb0162 0x1cc41e88f691426 0x218c01d839f0592))) (q (q (w 0x1abc72a40198b3a 0x662ed859d0032 0x176c00c8e390e71 0xf447068dfe8033) (w 0x3ec09080b18e92 0x4040158a610032 0x1c0200cc187020e 0xae414840d0076)) (q (w 0x16d46a48e5d0e01 0x7ec065ca551052 0x370c015885117be 0x212c0c381070202) (w 0x22540ee402b8032 0x3da407d80cb0432 0x20a4425802b1042 0x41c0c38019101e))))) (q (q (q (q (w 0xae7b487968033 0x404065c0030199 0x41e5eb891e8203 0x6433341778852) (w 0x49c45140198202 0x640148488830f 0x37a42fd8e1a8327 0x64080819302e6)) (q (w 0x65c4028018832f 0x6ce43d8018832f 0x208438080970255 0x65c0d988291096) (w 0x199c08081930bf6 0x6600c88050202 0xa400186690ed5 0x6433481008257))) (q (q (w 0x1cac04387f48033 0xa40bb877a810f 0x1dec2ce88ef118e 0xc2ca41018052) (w 0x2242080c1010032 0x99413e81f30cbe 0x2eec2e984a90b96 0x199c4158869122e)) (q (w 0x4042fd8259026a 0x5de00180190172 0x2a8c05a82bf1a59 0x2e472283951676) (w 0x16420c9c0030032 0x34bc07d812100d6 0x20ac09a83d1057e 0x5dc12c80fd086a)))) (q (q (q (w 0xc05c81930bf6 0x13fa07ec0190202 0x27c2ed85bd068a 0x11942538040826b) (w 0x4d41a284f68083 0x4042ed86eb013e 0x4d600180190172 0x156c2e984470c1d)) (q (w 0x119439b803914b6 0x90445a8aee82ef 0x2a8c03d80630536 0x5cc207419396d2) (w 0x259c72d88111866 0x64c00180190172 0x2e42fd891702ee 0x3f415f80030032))) (q (q (w 0x2e433381350202 0x22ba0b9c0030032 0x111c0da82471a5e 0xe4020855b01f6) (w 0xc05c85fb0e6e 0x58445640418032 0x6dc0a58d3906fa 0x34bc443812500f6)) (q (w 0x12402088bf1962 0xc00c80b90bf6 0x4d408080fd057e 0xc05c866702e6) (w 0x3a419140418032 0x309442e8c3281d3 0x61c02080fd01d2 0xc00c80b90202)))))) (q (q (q (q (q (w 0x6400180b90cce 0x5ce1548322826b 0x2a8c03d818f0485 0x5dc0c7802082ef) (w 0x2fc0b980a306fa 0x199c00180190172 0x40400180b9026a 0x28e02080fd0032)) (q (w 0x204459784fd0651 0x18c14d824115de 0x2e45b48aa300f6 0x4d64a880030032) (w 0x2fc09a888d0639 0x254400c891701d2 0x40407e80a30082 0x2fc001816c817f))) (q (q (w 0x1ec12140bf8032 0x3a60908aa31a5e 0xc8c18e837d031d 0x2e404380e90042) (w 0x199c4a880190006 0x3f402080a3017e 0xc00c80b90202 0xc00c80b90cd2)) (q (w 0x20a42fd8e268083 0x6405c80290efe 0x3d4c42c40878006 0x20bc221888d088e) (w 0x1cf47c68951039e 0x1fdc6e180870516 0x19a400c80290efe 0xc00c80b90082)))) (q (q (q (w 0x12e0e6804a8083 0x21e02080290ee1 0x34fc697857d1015 0x4dc0908149057e) (w 0x104009880f0fd2 0x6400180b9010e 0x2f9c3348a2c8147 0x3400b80130146)) (q (w 0x6400180b90082 0x380433488088147 0x7243a88aa300f6 0x106205fc00d1dde) (w 0x28c05f40e982ca 0xc05c880f010e 0x11fa00cc0410032 0x111c7bd40418436))) (q (q (w 0x6410a800b00e6 0x48c6c38009061e 0xf6001876b007a 0xdf453d89991589) (w 0xc12039ca71157a 0x1dd4001876b007a 0x199c01480190e2a 0x19a400180290ed6)) (q (w 0xf601480030ed6 0x34cc29d88931f99 0x1db400c84691a32 0xde422481da810f) (w 0x15343398675056e 0x1d941cf839b0cca 0x2fb418280410eea 0x643bd80870eea))))) (q (q (q (q (w 0xf43b680030ed6 0x2fb426340878052 0x34ac29a8d190eea 0xe6c15a837d0f06) (w 0x6401e8087073e 0x1dd201ec0290eda 0x1e941828581077a 0x2514400806d1142)) (q (w 0x224c15a83770f06 0x1dac00c839f0736 0x1b6014876d0006 0xa4043c8eb0e41) (w 0xf6095803d00da 0x1dd2020c0410609 0x28e020806d895a 0x6405187151111))) (q (q (w 0xf400180290ed6 0x3d8c0a08a568147 0x19a405140bf8032 0xc014876b017e) (w 0x15c1af40a3807a 0x23414d8b47072e 0x46435680050492 0xc3df84af01a6)) (q (w 0x1dd418284c90036 0x1d943b680030ed6 0xa43bd80a3007a 0x15e00c8715025a) (w 0x346429385b10ccd 0x15c7b18a5717ae 0xf4001876b0032 0x65201ec12b0052)))) (q (q (q (w 0x1374263405782a2 0x6400187d90e96 0x8642a086ea811b 0x20c41fc8d49011a) (w 0x6401e83d9013e 0x4434581ba811b 0x51c1518d9705a6 0x109444d8921018a)) (q (w 0x6401e85650bd2 0x2fe0908d3e8147 0x225428f8c250425 0x3f608880c58242) (w 0x2fac43b816508b1 0x2dec43b410181fa 0x245c05180fd0202 0x28e01e808d0222))) (q (q (w 0x128207eca830e75 0x28c08880190a5a 0x9a476e4101807a 0x46600382191cba) (w 0xad415585d30b01 0x10041cf82410b76 0x238440b882d0f96 0x40408c83051056)) (q (w 0xf408880190aca 0xb2c60b41018146 0x2fac0e58551088e 0x3160888019018a) (w 0x296409789830b15 0x2af41e88a7b0636 0x20cc470882d06fa 0x3143f687991056)))))))) (q (q (q (q (q (q (q (w 0xf404680a30202 0xfec58d87d6811b 0x1f8464685c10f96 0x1cc3f3867f172a) (w 0x1f6c3ec87df1996 0x6400187d10f12 0x17ec18240a3922e 0x23405f80a2818b)) (q (w 0x2fac4bb40bf807a 0x14141fd8d290203 0x2fc6e381650a16 0x640998877018a) (w 0xf404680a3122e 0x2b1424986e2817f 0xdf4341862d0b3e 0x20cc173864914e2))) (q (q (w 0x17041fd83ff1636 0x20ac470882d0496 0x4663f688270f32 0x1c0048165111d) (w 0x28c05f8119060a 0x28a05fc03d011a 0x366441640a3818a 0x1fb440b804f11c2)) (q (w 0x19846a9404f8032 0x28c2648f7b018b 0xf404680bf009e 0xf43348110809f) (w 0x1b8c562408d809e 0x1cc05b87e68147 0x1f6c3ec808d1996 0x19a400187d10f12)))) (q (q (q (w 0x337c04c404f809e 0x642348715184a 0x157402d803d0bf6 0x13c001801908d2) (w 0x1ce146803c80b7 0x23601e828d009d 0x1e5c37e8be71425 0x1c54612818710ba)) (q (w 0x234027803d0032 0x32c334804f0196 0x23ac3954099809e 0x33dc50b8dfe817f) (w 0x3d4c7748447097e 0x6405f83cd09ce 0x26401e804f00b6 0x13c0658669011a))) (q (q (w 0x1c540e48746809f 0x217428188ed0b56 0x2e40c38019184a 0x16e027803d0006) (w 0x5945b4804b0b21 0x1324062404b8d36 0x2d1c1fd88110156 0x84c04d83951666)) (q (w 0x2da4551816100f6 0xc05c8c250096 0x337c738404b922e 0x23672285910bf6) (w 0x12c0018595009d 0x16c01e8c25011a 0x12e001804f0172 0x79c0f588470ce5))))) (q (q (q (q (w 0x337c01c84bf03d2 0xf46128d190d1e 0x1c54001804f0172 0x18c05380190096) (w 0x2c407d81b50372 0x12c38a805b00e6 0x34e201cc03d0032 0x4e40108887072e)) (q (w 0x103c40880390136 0x6d403d80630296 0x245c05880fb0372 0x640c58715007a) (w 0x16c027804b00e6 0xc02780b90cd2 0x86088803c8033 0xe601e816502fd))) (q (q (w 0x11ec27689570889 0xf447bc84b70ec2 0x1e243eb8ccb1182 0xf600187d90fb6) (w 0x23043f383d10ef1 0x6401e84eb0072 0x33400187d90042 0x199a010c0030fbe)) (q (w 0x6427280210032 0x6600c800302da 0xc3ea800d17fd 0x3a2010c0190ffe) (w 0x1dc401083ab075a 0x6201cc0190052 0x2a8c4dd403d8786 0x18d45a3844700f6)))) (q (q (q (w 0x1ff401e880b0802 0x202401083b50072 0x643ea80290ee2 0xc11940218006) (w 0xd44001c0190042 0x863c980028033 0x97c48b8bc10511 0x179c00140298006)) (q (w 0x97c0b783748073 0x18fc144403d8006 0xc014803d0072 0xe65818b968053) (w 0x1bcc2988ae1151d 0x18ea01ec003071e 0x1bcc2988cc914c6 0xc0b7838f18b2))) (q (q (w 0x954014803c8097 0x2f04001403d8006 0x354201ec03d009f 0x120202dc8551542) (w 0x158c0cc81450662 0x13ac3f38783109e 0x10c51740638032 0xefc195818f106a)) (q (w 0x18b2031c35700c6 0x22140318181176a 0x16c0b78b7308de 0x37c46b940638006) (w 0x1abc03040739056 0x16c03980630752 0x18e001824104ba 0x18c1cd837715a5)))))) (q (q (q (q (q (w 0x1abc1d440998006 0x26602d80990137 0x264070816f146d 0xc014803d00c6) (w 0x143468e8b72807b 0x18e0018acb06ea 0x20b204cc3bf0f05 0xbdc001407380e6)) (q (w 0x2fe17d80028157 0xa062c2fd0005 0xe1c00140cb8712 0x3a612d800281c3) (w 0xa088c2630005 0x222c001411984be 0x48e0bd80028243 0xa095c16f0005))) (q (q (w 0x5d4001412f82f2 0x4d61b480028267 0xa09bc3650005 0x58c001413982d6) (w 0x5260b88002828f 0xa0a8c1670005 0xdc4001416186da 0x5961b9800282c7)) (q (w 0xa0b3c36f0005 0xdd4001416b871e 0x5be00c825282db 0xbca0b8c01905e9) (w 0xc0c00141738032 0x5de12a800282eb 0xa0bcc25d0005 0xc04001417b860e)))) (q (q (q (w 0x62e1b1800282ff 0xa0c9c38b0005 0x64455419586ce 0x6664658002832f) (w 0xa0d9c8fb0005 0x210c00141c995d6 0x73e3e380028397 0xa0e9c9cf0005)) (q (w 0x144400141d58a1a 0x76e00c825083af 0xa0eecb050005 0x12ac00141e58b32) (w 0x82e77580028413 0xa10ac4f10005 0x316c001421f8afe 0x8962e880028443))) (q (q (w 0xa113cb6b0005 0x31ec001422998ae 0x9162f880028487 0xe12123c5f50005) (w 0x186c00142498032 0x93e6c580028497 0xa0bec17d0005 0x3a8c0014251963a)) (q (w 0x95635c800284a7 0xa12bccc10005 0x1aec001425b8bfe 0x97e360800284bb) (w 0xa131c6ef0005 0x25a400142659bb6 0x9b64ea800284d3 0xa13bc6f90005))))) (q (q (q (q (w 0x244c00142798df6 0xa0e436800284fb 0xa143cda90005 0x1c2c001428b8dba) (w 0xa5e4c58002851b 0xa14ccf550005 0xa14001429d8e1e 0xaa61608002850b)) (q (w 0xa159c7590005 0x1e1c00142c19e9a 0xb1e3798002858b 0xa164c7c10005) (w 0x28dc00142cb8f86 0xb5e00c86a285ab 0xa171c9f10005 0x25ec00142e79682))) (q (q (w 0xbb631b800285d7 0xa177c9d30005 0x2ec00142f18f8a 0xbce4b880028177) (w 0xa17ac7dd0005 0x216c00142f79422 0xbee00c8a2885f3 0xa144c2890005)) (q (w 0x217c0014037806e 0xbfe565800285fb 0xa180c8610005 0x250400143039c5e) (w 0x1a60348002860f 0xa187c8650005 0xb3c001431590d6 0xc5e2118002859f)))) (q (q (q (w 0xa18dc86f0005 0xa9400141f583ea 0xc7659f8002854b 0xa191c8370005) (w 0xb7400143299c0e 0xcc61d3800285bb 0x9ca1a2c5550005 0x227c00142738032)) (q (w 0xa0600c82808007 0xd320aac01902a9 0x640a243498032 0x27600c809c828b) (w 0x562064c0190191 0x9c41ce40198032 0x76a0acc1db04de 0x121c176405180a2))) (q (q (w 0x1f82137c3150242 0x9ec08a87e71cb2 0x170c08a834885db 0x1eac41e884b10b2) (w 0xb4427d43498fc6 0x9ee08a827a8697 0x1ddc3c184370ef9 0x9ee12084eb04f6)) (q (w 0x20ac3cc81550b85 0x12c07c827b0eea 0x58a01ec029007a 0xf409580f9921e) (w 0x2dcc08a8a48807b 0x4ac0aac0bb07a2 0x2e40bc88890752 0x5b213dc03d0052))))))) (q (q (q (q (q (q (w 0x4ac05d834d9dfa 0xf405c827b1112 0x9ee0bc888e807b 0xd1a1a7c2590012) (w 0x4ac1a7435196c2 0x1abc415434f8cce 0xd3c3338353905a 0xd3e01e82850052)) (q (w 0x3b740418b3b1ef5 0xa141a982590432 0xa401e834f0cce 0xddc0c78666869f) (w 0xa14163816714e6 0x1abc0ba42c78256 0xea421a8285058e 0xa6014803d069e))) (q (q (w 0x141201ec4c91f51 0x173c20882d319ea 0x5e408c80cb0a5a 0xd3e4878166858f) (w 0x384c42743538256 0x18c4319804b0c92 0x5e408c8b7308de 0xd661a9813505c2)) (q (w 0x1f643ba8e850e65 0xd2c5b9846f007a 0x62c1ac812104b6 0x4640bc8353026a) (w 0xddc3e682ca86a7 0x1a22165c16102da 0xaac1178ed30a56 0x3b43f880151342)))) (q (q (q (w 0x9dc16a82ff014a 0xb2c09580a5868a 0x9de1a98029059e 0x9921acc12b02d9) (w 0xbe46dd82210c7a 0x14f4155856b0422 0xd64062817b0fe2 0xd4c01482cf04ee)) (q (w 0x18c52a824684cb 0x74a031c26506a6 0x8440f380670c82 0x1fc429e82ab18c2) (w 0x18c16580c502f6 0x18e01482cf06a6 0x20c13c80a505f1 0x2224095805f0b9a))) (q (q (w 0xa416781191ec6 0x4ac02f8154814b 0x2947b188890752 0x18e01480630172) (w 0x29608c86850515 0xb1c2088227111d 0xaaa0aac52d02f2 0x2942b281550582)) (q (w 0xf04107834682ab 0x5fc14181d39832 0x2940bb8179111e 0x18e4419424782aa) (w 0xaac10d82e111c2 0x2940aa824702da 0x87c69381668437 0x86c15a84ef05a6))))) (q (q (q (q (w 0x2b3c539421b8cce 0x158c5b9815508de 0x22241d4805f07f2 0x199c10d84351ec6) (w 0x4ac0318029014a 0x17e1bb81608053 0xc54031c0bf151d 0x794487816702ee)) (q (w 0x29601481d5122e 0x5dc05280090071 0x245c0f2890f02ce 0x39d2052c02903aa) (w 0x29421a83a90f96 0x75448b81e50482 0x5ac0b140a58052 0x28f2052c0a502ab))) (q (q (w 0xb9433884d31e3e 0x30d40c088591e56 0x20843f18bb5186e 0x16c1cd87ab1096) (w 0x14743e5884e848f 0x321426984210baa 0x1f4304899506ae 0x10c1244265986e)) (q (w 0xc4c0ec85d50bb2 0x15dc1cd824704ca 0x22f2123c05b190a 0x1cc1238265838e) (w 0x245c05282890482 0x99407c40738052 0xa24039805b1612 0x16e0148917014a)))) (q (q (q (w 0xc3c0b5834b04b5 0x123c43a40739112 0x1c8c39487310e6a 0x38e4108834b10a6) (w 0xd5c487831b04b6 0x332c4bc803c814b 0x1f8c1d28eb70182 0x1eac41e877f1042)) (q (w 0xf602d8029014a 0xea473a87670339 0x464014803d086a 0x10c18c8b16814b) (w 0xe6c01183a51fd2 0x1cc021c82b0fb2 0x3ca42e085d91f2e 0x1dd44168817190e))) (q (q (w 0x90408c80a5105e 0x16e0aa805b0052 0x29cc0308ddf0751 0xf602d803d0992) (w 0x1ce12081191f29 0xf43ec8775069a 0x1dfa01ec02900b6 0x191c0f8405b894a)) (q (w 0x181430386710a9e 0x792052c39f0ba6 0xffc392419d9232 0x182402984d3133e) (w 0xd5c0528f7f0b7e 0x14c161805080a7 0x7e00f839f0216 0x6ac00f8cc50fbd)))))) (q (q (q (q (q (w 0x182a00fc3f30352 0x1dec6f180a50b3a 0x19dc0fc890f003e 0xf40a5802100b6) (w 0x2ea00fc0290312 0x222426483d1134a 0x360441040218752 0x245c23c819d00a3)) (q (w 0x7c01080b880a7 0xb0c0218272803f 0x3fa41cf83a51f2e 0x1f644168c870046) (w 0x8640b882b105e 0x163403d81fb0415 0x840ce85610356 0x20bc434882b0296))) (q (q (w 0x245c0628c8e8043 0x67439782a902c2 0x321c1fe40238232 0x5ac0418023105a) (w 0x52c33b8889049e 0x100a011c817104e 0x8c419843d06aa 0x1e6443488170042)) (q (w 0x20bc3ba882b104e 0xa401e814b003e 0x6740ea81e4803f 0x8e01b82528043) (w 0xbe2010c9170041 0x17340f2808304a6 0x84179888907ee 0xf600f80290232)))) (q (q (q (w 0x192418c87b30491 0x166c11186710af2 0xad413a8b671832 0x7c167839f0736) (w 0xcca00fc03d016e 0x1b54085820102e2 0x145c55e814513e6 0x206440e88250736)) (q (w 0xac404e40438f2a 0x100475b8ccb1fd2 0x1ecc422884f10aa 0x29626489a280b7) (w 0xe7c1cd827500b6 0x2943f340438086 0x3de2021c0430fae 0x2dc00f804317b6))) (q (q (w 0x27200fc03d0052 0x9d40ed87cb022a 0x3fa41cf80c1074a 0x205c416839b190e) (w 0x1dd441588270f32 0xf4014801f0fb2 0x1b6c41383a0803f 0x26945a385490346)) (q (w 0x18d405d83d10802 0x10d41d48e751112 0xa401e801f0172 0x67448e8344803f) (w 0x199c014891703ca 0x3604142403d803e 0xdfc7f481588087 0x6c14284010f96))))) (q (q (q (q (w 0x13241c9405b84b2 0x1dea021c04300b6 0x19dc0fc80430d5e 0x368c4ca405b850a) (w 0xa1402d84610086 0x10c04d84348087 0x2a0c3984043850a 0x26e26481c080b7)) (q (w 0x1b943b084750f61 0x332c7f486a50d32 0x10046e98eb7074a 0x16e53080fd00b6) (w 0x6c02d84c90b61 0x10444483050082 0xf400f80290086 0x1e641aa88168037))) (q (q (w 0x6c3ba882b104e 0x6e00f86670052 0x220c17c8e5d0689 0x2494170834e803f) (w 0xc6a014ce5d0376 0x19ac014803d921e 0x6c38881470036 0x6c0a3801b0472)) (q (w 0xa1412c815e8053 0x6c164812f0436 0x39740dd40418052 0x16e1828043824e) (w 0x4cc0a481870425 0x19b4316405b80b6 0x158c23c8a130b16 0xf4440b882d0cce)))) (q (q (q (w 0x16c131809d9056 0x106014801b0082 0x6e455181250119 0x6c0148041016a) (w 0xa601586fc8037 0xae110863d0d4d 0x1fc4144864303e9 0xac17c80330556)) (q (w 0xd1413c82ff0ede 0x9ba015c01b0232 0x8ac008403382f2 0xbfc10a8c611dba) (w 0xcc320816c8083 0x16e335802b0e36 0x16c28480670081 0xcc0e5816d03c2))) (q (q (w 0xce335802b0e36 0x1c5b98641069d 0xce335802b0066 0x1df2020c18b151d) (w 0x207a02dc77b0132 0x19e40e8825077e 0x2d9c60c82311a91 0x19e03388208133)) (q (w 0x1dec3be87cb0ee5 0x2d61128ddc814b 0x332060c0c50485 0x178403d810b9502) (w 0x3042e7801b007a 0xc8201ec1770cd6 0x4963bd88530e6e 0x6c0928a550079))))))))) (q (q (q (q (q (q (q (q (w 0x1ec0fd8d48807b 0x1f9a092ca81194a 0xd2409287d7016a 0x104c01e82410cd6) (w 0x2d60bc81190066 0x1e0c3b98ba31e51 0x295405a41458efa 0x904019803d028a)) (q (w 0x494066403d8232 0x1cdc39040b585a6 0x1dcc5ae8321015e 0x173c05a877b0efa) (w 0x5dc08c80330182 0x2be335801b007a 0x1dec05acbcd168d 0x6c04c807b0216))) (q (q (w 0xb4c693825a8183 0xf405780c1056a 0x19ac019811902ee 0x16c3bf403381f2) (w 0x16e4878160807b 0x2be11a822f0555 0x582060c12b0065 0x5442b5410b82d6)) (q (w 0xcc52a8119024b 0xb4017820a82b3 0x6a42908eae805f 0x170c066415f92ba) (w 0x70661386348347 0x1dec3be87731c9e 0x52c0ac80c10346 0xaa019c01b0066)))) (q (q (q (w 0x84060c66b0256 0x18fc48e81e48043 0x84060834504f2 0x68e1688a5682b3) (w 0x82c0eac1fb1949 0x4540a581af00f6 0x312409f81a283b7 0x3840c18193048a)) (q (w 0x32040ed80b88347 0x3143f8819d0ac2 0xbc2b581a302c2 0x6741298151006e) (w 0x464060802102b2 0x101c42740218066 0x5060a083248183 0xb740b583eb14ad))) (q (q (w 0x165c25f858682b3 0x13644b641db8d1e 0x2e408a81db0e5a 0x1dec05d804683b7) (w 0xc541a585ce808f 0x76c02340bb82ee 0xcc010866b0282 0x19e43bd40218036)) (q (w 0x3da406088488067 0x9040b1404780ce 0x1bf470087008183 0x24a403d8e5d0b56) (w 0xac097807f036e 0x1fe010866b025e 0x6d40db8e5d0251 0x1fc2918c670253))))) (q (q (q (q (w 0x4bc335802b0036 0xdc0dc402b8042 0x7940a481e31cba 0x19ac0108883003e) (w 0x12ec380401f8056 0x1a540db85ab0dfa 0x1912015ccd70a3e 0x5ec073896b0cc6)) (q (w 0x7740da81291bf2 0x17e43f140378dd6 0x8448781dc80ff 0x1bf40e08ab28253) (w 0x6c28f81990e26 0x840a481330296 0x2f9c23886fc82f7 0x1fc1c881c18e8e))) (q (q (w 0x524099801f02f6 0x1a4203fc0210252 0xad404c865901d6 0x1eb400580c5073e) (w 0xe6c1bb81c11cba 0xb3c0a481330e36 0x4a403f817b0e22 0x7e010866b003e)) (q (w 0x8400d87150055 0xdc15180f28057 0x208c14180b10396 0x397458582790056) (w 0x1a540da81b701f6 0x7c05c80210036 0x67200fc021028e 0xba43da4021825e)))) (q (q (q (w 0x370464e8c7d1b36 0xca448b891c8057 0xec1a2827904d2 0xde08c801f0036) (w 0x245c333403b8256 0xdc00f803b033a 0xee17a801a806f 0xc055804102e9)) (q (w 0x1060bb8037003e 0x113c5f983550c9d 0x6840898cf709f2 0x374c0238479034a) (w 0x243c023ca6100ce 0x2a943338241050a 0x199c120806702ce 0x115467b407f803e))) (q (q (w 0x2a9402340c5810a 0x1fc019404780ce 0x7c01d80410cce 0xd2c7de4067806e) (w 0x19c170821f0652 0x1043338033018a 0xa1401b817702f2 0x554020c03b003e)) (q (w 0xb44166821e80cf 0xaac10c832880ff 0x3147de807f05e2 0x19c019816d05c2) (w 0xdc01d804104d2 0x5b201dc01f050a 0x2ca020ca47043e 0x14cc11f86910c26)))))) (q (q (q (q (q (w 0x23143ce87ad005a 0x87c194833b0682 0xd3c05587f10316 0xec33381410a6e) (w 0x5e40bb801f0036 0x440d98346805b 0x74c15182a105a6 0x2dcc44780e702fe)) (q (w 0x5e40bb801f0cce 0x83c1508c188023 0xd5440f406782ee 0x174c64287a71092) (w 0x1ec67b84470c42 0x2ac3f8807d0132 0x44052834f05c2 0x5041208177005a))) (q (q (w 0x7c00d803b0cce 0xad45f44011806e 0x1040b18377073a 0x50401b80110d0a) (w 0x4600f801b0076 0xdc00f84271889 0x6c008819502ee 0x3ec0ac81a8805b)) (q (w 0xa8412a403b8296 0x29401d83510432 0xdc00f81350482 0x6c008819502ee) (w 0xb600f8667005a 0x1ec01dca551a91 0x4ac00840418356 0xc5410c803a80ff)))) (q (q (q (w 0x11c0d5807b02a2 0x9040a5803d00fe 0xdc00f82850022 0xb600f8667005a) (w 0x14944b7893b181d 0x65401b801b0246 0x1a1c40d403d8022 0x231406e832d0cb6)) (q (w 0xa8419e87b7062a 0x1ec01d820f0432 0x14dc01e80a50356 0x5dc120814b006e) (w 0x199c0a08195026a 0x7c008801b005a 0x1fc02080328077 0x504333803b00ce))) (q (q (w 0x7c01b801b005a 0x2a3a016c0110296 0x4408580ab026e 0x7c5238037005a) (w 0xee00f86670036 0xad401981850355 0x440a5805f073a 0xdc01d807f005a)) (q (w 0x15a401f8a568067 0x3840c9802b03ce 0x54401b801f0306 0xcc0b080110272) (w 0xae01d802d00fe 0x2fca019c9091921 0x1440298ec71216 0x52c01582e10256))))) (q (q (q (q (w 0x199c01d80370022 0x50402d402b803e 0x6e00d802d0056 0x2ac0bf87f10ad5) (w 0x7c016802b0036 0x365c18e40118022 0x6e008801f02f2 0xcfc76e402b82da)) (q (w 0xac19488950142 0x4400f80430036 0x61c22f81988037 0x52c09981490042) (w 0x7c33389170036 0x49c01440118022 0x45425e401b81f6 0xd0c6bc88c108f2))) (q (q (w 0x1d04203873a803f 0x70c07080bb16b6 0x223c1a78003028a 0x9e40bc824102ce) (w 0xa6202869e8043 0x1d047ee81ed0e61 0x63c787832a8057 0x3c4001814300c2)) (q (w 0xb613c84351ec6 0xe6425f868f0055 0x1eec0a281c3078e 0xc13c824106ee) (w 0x2e4016807502ce 0x1b22001c021069e 0xc2724021856a 0x1f62001c16d0022)))) (q (q (q (w 0xfec176402b93a2 0xe2016c2270616 0x18c08c818b02ee 0xde08c818b02ee) (w 0xac0c4802d111d 0x2744066402d87de 0xb44478039828a 0x4640bc818b006e)) (q (w 0xee00182e10482 0xec0768b730071 0x9041708037005a 0x464001818b02f2) (w 0xde01b8002805b 0x51201cc13f14ad 0x904447803b93a2 0xea01ec11902f2))) (q (q (w 0xdc01e80ed16e6 0x904170802d0172 0xb600181790232 0xb601684e50021) (w 0xde17782ff0a79 0x5201dc02d01f1 0x58c17f82d50326 0x39401c403d805a)) (q (w 0x2bc18682d101be 0xf40f7851b0af6 0xb400180110076 0x3782001c01109ca) (w 0x46413d402d85a6 0xee37387e68073 0x1e0c412809b1065 0x3da01ec7b3108a))))))) (q (q (q (q (q (q (w 0x330c22e84df00f2 0xf5a01fc6271a32 0x87411680418b52 0x173c05f8043862a) (w 0x5dc001801107b6 0x11e1a781190ae2 0x1c82028c9d10075 0x1443ba8bdb1d2a)) (q (w 0x66c21988f880a3 0x5e40288627007e 0x11fc18f818b05c2 0xe418a821d0082) (w 0x15c401685cf017e 0xd3c0bb80110006 0x173a016c119008e 0x1b241ed83150662))) (q (q (w 0xb40a0888907f2 0x4408c81770ae2 0xdc0b6402d8006 0xbfc098853c806f) (w 0x4400187bd04f2 0xb40b64039805a 0x1fc42808da0807f 0x1ef401b816305fe)) (q (w 0xe401f8011005a 0xe00884e50006 0xe7a016c15f03ed 0xc5401688530042) (w 0xc0a580110246 0x8437f8c6a8043 0x8608c80030296 0x18ac25f8ee9054d)))) (q (q (q (w 0x4ac6358115038e 0x39f47e0402d8296 0x1cc2ac868f0a16 0x18ac0e381c3097e) (w 0xb40958c6b022a 0xc0a580210172 0x4ac00140218232 0x440a88042805b)) (q (w 0x5dc00883db0b9e 0xc08c85710042 0x36c42e1803a8073 0x163a01dc03d0c92) (w 0x33438a8eaf0352 0x52c01680390076 0xb601081190006 0x5441fc86c90629))) (q (q (w 0x8401681411112 0x4427280030022 0x30cc0b5826c8043 0xb60a8813903d6) (w 0x24842f482971891 0x8409280028073 0x68c136403b94aa 0xc5c011802f12b2)) (q (w 0x4e4016819d0ad6 0xc008812b02a2 0x65a011c03b0042 0x52c0a8813908be) (w 0x222411b83f0805b 0x3b7401a80831e6e 0xb4004821d0ad6 0x8400180110046))))) (q (q (q (q (w 0x50444440238076 0xb41fc8124805b 0x84001803b0046 0x44334801109ca) (w 0x5dc1e781e88007 0xc0a481330022 0x8e04f824a8043 0x5dc010819302c5)) (q (w 0x13940018011054a 0x464c280038022 0x56a010c2e102c9 0xa04317402d82d6) (w 0x6f4002864d0da2 0x861208020800b 0x81c20d86991dbd 0xbe14f8d730b82))) (q (q (w 0x19c433983e900ed 0x265c00140358736 0x1a042108bc28077 0x36417d831314f6) (w 0x81c0138bde807b 0x6b40d584cb007a 0x22201ec59f0c5e 0x329201fcdc5037e)) (q (w 0x14ec00e4041840a 0x11e32480348087 0x17a444d81951165 0x2f7a028c4251242) (w 0x21ec0014053823a 0xec02fc77f00b7 0x3abc05b806c80c7 0xec00188eb0e42)))) (q (q (q (w 0xb8414e406780c6 0xe6c1bb8067066a 0x18e0318003027a 0x325c39b80b70fb1) (w 0xc4758729035a 0x1f8a033c0630ed6 0x355c033406d80b6 0x21c4031c00300c6)) (q (w 0xa033c03b00be 0x32c5664073966e 0x82452a8cf31002 0x19c335806300da) (w 0xe7c15c804680c7 0x17c30187770eca 0x160c001803b0f06 0xa7a023c0630cd6))) (q (q (w 0x23ac3944067837a 0x1d655e88a480db 0x1f9c3ed878900e1 0x1c406687d880e3) (w 0x11e03180470006 0x11a025c04b009d 0x1134425404f8cd2 0x21ec41e882f1c2e)) (q (w 0x18e02780030092 0x212c1aa8dc3034d 0x3024067887b107a 0xc0248095166e) (w 0x17e02f804f0b66 0xc39b8d5d0ebd 0xf601e862c80e3 0x20140388bb510b2)))))) (q (q (q (q (q (w 0x214433481811096 0x16c41e87ab1f3a 0xc023832f00c6 0x17e001848900be) (w 0x19a02bc07500ad 0xae455f86c3041a 0x1a7c361814c80c7 0x1bb415c8ac5157e)) (q (w 0xa7c2dc862e80cf 0x9c01281731942 0x9e55f80630d9e 0x94031c16f053d) (w 0x2afc03386c70002 0x9a000c2b7019e 0x242a012c0950dda 0x6b404780d701aa))) (q (q (w 0x34c31840278352 0xad414d406781a2 0x2484028826b0482 0x28a038c4250006) (w 0x57203ac64d0c96 0x30241aa8113021a 0x21143d983d1166e 0x245c04a8071109e)) (q (w 0x90a03cc5b30006 0x1e402f407f843e 0x1c4474079809e 0xe7c03a88d68107) (w 0x1c0eb82e100fa 0x1bb418282611996 0x226604814b012a 0x205c0b580c10f95)))) (q (q (q (w 0x12c044882d1056 0x3bc2044cc090296 0x317c590849d07f6 0x23e29b87e50a4a) (w 0x26647580ad0e71 0x1bb41aa88bb12bd 0x207a04fc003012a 0xd5465181130052)) (q (w 0xe7c04f864d158a 0x33c04a86ed11d6 0x29840018b371812 0xa34044808f0132) (w 0xc604814b012a 0x2f7c1ea80048053 0xae4265802f0522 0x21541cf8563056e))) (q (q (w 0x33c014884f108a 0x25459b8c090dda 0x160018603065e 0xa6149829500a5) (w 0x17c02380790009 0x2af40004005809e 0x63768835073e 0x1bb406783d1034d)) (q (w 0xbe59b8c09012a 0x2afc0ff86c700c5 0x14e376839f056e 0x1f42c583d505f5) (w 0xe9402985750ae6 0x33c0008abd005e 0x25459b8c090dda 0x62d98003065e))))) (q (q (q (q (w 0x18bc25985850cdd 0x1b3c14f81731216 0xe7c0298abf00aa 0x9c0338abd0356) (w 0x2124012839e804f 0x2cdc60480cf106a 0x9c2b1803c804b 0xbea013c6490dda)) (q (w 0x1f460a84cb040e 0x9c2ba85731072 0x33c3248abd004a 0x25459b8c090dda) (w 0xc02780050002 0x2ef2000c047065e 0x9ac59882d900fe 0x11c028842500e2))) (q (q (w 0x245c17380030002 0x1d0a002c05f009e 0x1dd425684691486 0xae439086a90a2e) (w 0x1ddc3b282b7057a 0x143c18abd073e 0x16000800300be 0x142c2928f790ee9)) (q (w 0x2374316846f181e 0x98403a40258ef6 0xabc3a140279996 0x9c3ba87370a4a) (w 0x1ddc3b282bd0e42 0x1402f852d004a 0xe7c0018001009e 0x13c3bd8005016a)))) (q (q (q (w 0xa41cf40258002 0x1ddc3b28783004a 0x1dec00180050efa 0x1af2012c001009e) (w 0x18b406c81730d9e 0x19dc3248abd0066 0x1dec00288dd004a 0x43b28777009e)) (q (w 0x6023832f0006 0x15d42bb8e211079 0x96095802c800b 0x54c26185df0bd5) (w 0x9e3248ecf154a 0x20ea014c44b0bd5 0x2b2426185eb0896 0x2a445528095097a))) (q (q (w 0x209442c87b308f2 0xbd40128f62805b 0xc8c1cc40258002 0x2e4030802f857e) (w 0xce00080030256 0x7f414d82710491 0x329415f8e8b05ca 0x3ba44178ca70056)) (q (w 0x1240e380b90cee 0x9c73a402b800a 0xb4024801f00c2 0x1431584bf0056) (w 0x208200fc0b9022a 0x1102013c003005e 0xf4c32784f31be6 0x11e455284bd07c2)))))))) (q (q (q (q (q (q (w 0x254767814b004e 0x12fc00180050092 0xb400f81150c56 0x18ac00284bf0056) (w 0x405c81150066 0x28d2002c0030b06 0x130c26681fd00ee 0x209c1e384a9194a)) (q (w 0x71c301858314e6 0x1eec05c8115150e 0x13ac01281af0296 0x404a80b9022a) (w 0x13ca00fc003000a 0x17ac511883b083a 0x12f453084c307a6 0x11e4548814f02a6))) (q (q (w 0x2a1c00f8841035e 0x4540018005012a 0x19a433580010172 0x14bc0e782b2800b) (w 0x2d1c1fd85051642 0x245c1d4812b012a 0x9e0958718803f 0x140008025003e)) (q (w 0xd5473a401f8006 0x1d4a015ca610752 0x414089875b038a 0x3e2a016ca610162) (w 0x29842cb896d06aa 0x1240158095005a 0x40028003003e 0x2a40c880c2803f)))) (q (q (q (w 0x178c0048227008a 0xfec2828b2104a2 0x4ac75a8b47088e 0xbd404a83d11ec6) (w 0x292c002803f0006 0xaa016c001003e 0x3ad422386ed0abe 0xf4404a802d1082)) (q (w 0xc002801f007e 0xb6431240058002 0x1dd40128a52803f 0x255c41d4025800a) (w 0x3b2c481810f0ec2 0x11e41e2887f0992 0x405c80250ee6 0xc3bf87770eca))) (q (q (w 0x19a400287751bc6 0x1dd46f18fc6804b 0x9400180050002 0x191c02182f6804b) (w 0xae4bb86730f06 0x400287750992 0x28344fe4025804a 0xe0c26185a50d52)) (q (w 0x1e0c4bb838119aa 0x1214745874305ba 0x943bb87650172 0x40018005057e) (w 0x1b7c5068ab4805b 0x25da017c6b50d62 0xb2017c02f0986 0xb6002877f0cd2))))) (q (q (q (q (w 0x1cdc3c1802f03a1 0x21fc0968b65166a 0x150c3bb81070b3a 0xc3bf82bf004a) (w 0x14016877b0002 0x1c545eb802a805b 0x140008025005a 0x160ef82d48003)) (q (w 0x6dc0da8031014d 0x29c58581ba804b 0x7cc133402b8006 0xb612e82d5061a) (w 0xae001802b04b9 0x22b43808d1f0f35 0xc0c000402f8f2e 0xa6c12082d48067))) (q (q (w 0x385c44e403d857e 0x160c665839f056e 0x21ec4c287ab105e 0x120c417403f8006) (w 0x302021c03f00b6 0x1ec3e9829b06ee 0x49c0dd81b112a2 0xfc00080030086)) (q (w 0x10e3348212807f 0xfe0008147007d 0x18ac5f5811b0079 0x1ec0da80fb0006) (w 0x40a380b9036e 0xf601989f5007e 0xf454c8b690119 0xf601f8001028e)))) (q (q (q (w 0xfe00082c50009 0x416a88f10009 0xddc07682ea808b 0x1534285839b04fa) (w 0x40228cd717d6 0x11c07f8156808f 0x11466b803d17d6 0x9fc7b540478002)) (q (w 0xac223850b1886 0x15442a6815704ba 0x2fac00780470566 0x40228cd7007a) (w 0x11bc13e402b8006 0x19aa023c50b1f46 0x12143aa402b8056 0x11466b802b0fb2))) (q (q (w 0x1354005402b8002 0xf5a005c2d9127e 0xb6c30c846b042e 0x9ac335800b0276) (w 0x102c074803d0006 0xb5459085c50b8e 0x2fac609400b8012 0x940d88c0d01f6)) (q (w 0xac0008003000e 0x164c3b48f7a808b 0x12601e84250bd2 0x92027cbeb02ad) (w 0x146003804f181a 0x1442128049122d 0xf40008003008a 0x1c001802d0056)))))) (q (q (q (w 0x1cca022c02b0012 0x25dc4758beb181a 0x114001800b1066 0x1e02005c0010056) (w 0x29e43998c0d17d6 0xc16a82410016 0x1f6401580090002 0x1c004802d008a)) (q (w 0x10a005c0030056 0x2d1c39c402b9532 0xfec03d86691356 0x49c0d88b210376) (w 0x4206802b0012 0x2da45bd40458016 0x1465ff800a8093 0x124029c56f0849))) (q (q (w 0x11402881270362 0x116005803d0002 0xae000840d0055 0xac09381b11f9d) (w 0x2c00080450006 0x20cc5b481008093 0x4022804900a6 0x1a2022c00b007a)) (w 0x20c159888f121e 0x2c00080030566 0x49808a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13020414067),(1,1589294),(2,58639617559786961476042867),(5,8265015143415482834976),(8,1080990367426723872),(10,98967590600851),(12,2535583481010590713603295122047008),(13,569518311280668410084993351795),(14,9335137991967364071457),(15,8892393620597372166289),(16,103364428193835),(17,95118427299886),(18,716157012812054575),(19,1843419),(20,279804675123404142844536045578),(21,581899526390574851664515219571),(22,70728875755933253222948911),(23,623994323614131746313897820192),(25,16980131955),(26,309520072802643987622044909600),(27,9334872249898978459763),(28,9335137998011389788328),(29,106656319143967),(30,131956429308019),(31,71031550058799867695775859),(32,56628540203039),(33,1008906931643957382),(34,8670978627622983852064),(35,69521315121488015886360664),(36,8265127740003236864032),(37,2072795),(38,481941788668846125),(39,9298167939325127491699),(43,309515236545724486976348094489),(44,396347006932828201),(45,13020045344),(46,94018043199622),(53,4697825302),(54,819734300642893856),(55,1271294940264812597570972770633468392237293602),(57,106654775631894),(59,2535578530763325079249585648762914),(64,76473450479738443814740082),(67,711647909116117022),(77,34760307099634524599091231),(78,8634112177570298912864),(83,648596970684858415),(91,16979337248),(92,12214255649),(94,1382623778508455942),(99,279804675381667572573282582534),(100,5132053817007226586330553232195618),(102,15100985398),(109,557139213525034809871573442587),(113,8892366595144202723375),(116,15772000427),(119,309520072802662002024380063776),(122,58830785044494),(126,1053921484756230176),(129,1139534415011528849),(136,15771984011),(144,873796743262683250),(149,1794203),(151,14698143899),(153,10671579275),(158,139104395567159),(163,1302683),(180,2535581007550024214238960537632802),(181,2072765),(182,11946770586),(184,1378164161628233746),(190,120406120947827),(198,8670956112923382145139),(201,1548461),(216,716157013214765191),(228,1302670),(229,93468824330354),(234,11207630879),(237,569520427306784691945231097887),(239,873792345753075846),(241,124804368777350),(250,15101288658),(276,138554573152451),(281,15503745078),(285,72540936247717696440295471),(286,1035951070201651230),(299,13020659871),(302,1053940179675463727),(303,70729318477786623937232943),(304,53331481591822),(323,100616723710103),(327,8855473083357954695190),(332,16979935391),(334,1053945678844493871),(338,1040426082593824814),(342,139103321333807),(345,128657558495279),(349,62129655111721),(354,8670789457197181001843),(362,819748601005752435),(363,282280554021248159845097685010),(366,139103321997465),(369,16980000927),(371,132506923581613),(379,16980541660),(382,1139534412393635886),(384,15772180526),(386,126456119214177),(387,120408470012063),(388,18777373921610175507295451209581977614),(392,131954481946656),(398,1302678),(401,84666489430047),(403,69521499588894111855665174),(404,873798945037435014),(408,1482899),(454,1139543212648243352),(458,1035951069262037025),(468,1035951070201561121),(481,1925315),(498,1080987614889164912),(506,1008913529519095841),(515,563013182521303071),(518,1058466319626756211),(530,1139543212648317146),(533,9335061407675028258841),(562,1139534415279964305),(580,1080950775141892126),(621,1085491219214647472),(626,1892466),(660,1139540462795399282),(668,8486484158688436879385),(677,8388993069),(683,8301971640721771012122),(687,68009751716821543875256351),(691,194621209362531),(712,123155503128600),(742,1085460978416599086),(743,98967590625448),(749,87421241925678),(757,30226244885682719197118474),(766,255045874817356898918243418118),(778,93469830922286),(794,58830785044560),(799,15235178610),(811,1053936882281472047),(819,1499250),(843,1139543211977146562),(855,63229502775399),(858,3350817),(877,1884195),(880,797231153564221487),(885,87421510361134),(896,1080944184179867760),(902,8486511180288684195887),(906,132506252230809),(923,1139534413803233425),(935,15502893139),(956,3691708067332390294966705320280096),(980,15101198429),(984,58830046847058),(988,2028466290540331967985382945153030),(991,6912933910),(1027,8892393609601316421777),(1041,819742553691848850),(1076,1035951067181686880),(1080,139104396075040),(1085,7583686688),(1088,1085494517749325870),(1095,8634062599486658658419),(1112,2109618216107070640640704792248352),(1118,1080990369439793182),(1120,123157516853302),(1121,14942272545964605792262),(1138,1085497268004847784),(1140,878301985043111950),(1145,120410617757855),(1163,15436898419),(1185,1008889883105959959),(1192,131951059410991),(1193,563012083009585200),(1201,87421510361227),(1210,68726658130005),(1215,56628540203033),(1217,31738103172507353634668578),(1233,563003285842886688),(1242,15101263953),(1243,62129319977034),(1248,15101296721),(1253,3691397145),(1273,15089999657227509891106),(1281,10671538191),(1286,1837530777085706321),(1289,63228831555672),(1294,309519165960696303667630112802),(1323,86871620321313),(1331,1035951069798907993),(1333,120402764980251),(1337,1135030262003892257),(1344,30238717501454),(1347,3691274262),(1356,100615985512595),(1362,6107160595),(1399,1058470171877130378),(1413,873796744135131270),(1423,100065759912075),(1425,8486511180284925698087),(1433,6912868366),(1435,25840670990358),(1442,62128917135374),(1443,6912819214),(1460,100615985512601),(1463,68725987041360),(1472,224308023312483),(1475,58829979648014),(1488,107212987293711),(1489,8855491084563197567006),(1515,86871619870750),(1525,15033630809),(1527,57181517307951),(1533,127004197142558),(1537,1080963972637270070),(1540,25840670990362),(1542,87421443252359),(1560,517972787932651570),(1611,100065758928919),(1616,40686628233247),(1618,3691298847),(1625,1035914785915191329),(1639,139102516641906),(1643,10671562899),(1659,1053968771272278030),(1670,30239925592105),(1686,62129319837744),(1707,819741997224288271),(1719,827480),(1739,7158160953350030549130),(1754,62129319632943),(1794,1053957773471924312),(1804,62129319976974),(1810,139094731194400),(1819,309520374886547457787579154472),(1826,123155504037921),(1837,129207784169611),(1845,1053965468711075873),(1849,463901001343385614),(1850,1008926173902356513),(1861,7583793199),(1878,96768431890447),(1879,100066162573335),(1891,63228026109978),(1893,6510313552),(1895,25840603840534),(1902,93469629595694),(1911,107212048482320),(1923,1548336),(1931,508963386433069070),(1935,58830449418317),(1941,563003285842821152),(1950,277330306866150144393750110242),(1969,123155906756641),(1970,563012083009585199),(1971,76171182126806199794270238),(1980,6510313504),(1981,6510215200),(1984,8892393607402762928297),(1986,1080990365009625118),(1998,1080950779504091151),(2002,14160691222),(2008,481941788668846094),(2020,1080987066475348001),(2029,508965587872243729),(2033,7158160953350030573706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577041 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14633483050139 0x114c39c8c310e61 0x1ec67b809d01fa 0x6c412e81bb05c2) (w 0x19a40288007024e 0x11402480010006 0x1e00081470016 0x119c2d4801f0b9d)) (q (w 0x3a42e2818d0662 0x2c2c073830711e6 0xac206803f004a 0x6dc018803d0006) (w 0x13a005c001036a 0xc4019803f19ae 0x2c00081b5036e 0x7e04b8e448017))) (q (q (w 0x3e02005c6690015 0x23cc0c685c508ce 0x39cc533402b85b2 0xcc42e7802b0a72) (w 0x2e466b80e70b22 0x5b41208d9703be 0xb9c72d80251616 0xf4001800b122e)) (q (w 0x6d40db803100f6 0x223a005c001000e 0xb52015c2b302fa 0x46c002803d80ca) (w 0x6d40188033009e 0x40db800b0056 0x7c02140058006 0xc40028a9916d2)))) (q (q (q (w 0x400381b5036e 0xb2002c001028e 0x3f8c0b64007807a 0x2e00089630652) (w 0xa1a00fc1df02d9 0x3ec18e402b8222 0x47c01f8006805b 0x2da40db8cd7036a)) (q (w 0xa6a019c0030002 0x5201ec3e5057e 0x11a426d82d90662 0x208c12080e9007a) (w 0x1ec001800b02da 0x144b18b0b0066 0x40da81b70062 0xc4b18b0b04ba))) (q (q (w 0x40da81b70062 0x29c01582c4800b 0x6d40db80310006 0x2c7a005c001000a) (w 0xc40538065050e 0x40db8005036a 0x2da400340158006 0xc053800f002a)) (q (w 0x40da81b70062 0x2bba002c00b000a 0x1e09981e303be 0x600081470009) (w 0x199a002c12f000d 0x427240078002 0x3e7454087e28017 0x38943ba400f8efe))))) (q (q (q (q (w 0x3d8c7578beb166e 0x2cdc24440158006 0x5ac66781028057 0x1a5a018c00114ae) (w 0x3abc018802b071a 0x43338003002a 0x1d2c02b87e6802b 0xcda015c7db0fb2)) (q (w 0x1dac3bd8033840a 0x3d8c757800300e6 0x325c59b403d8016 0xadc00c403f8006) (w 0x1e0c1028019873e 0x1ddc3b5877b0087 0x54000803f0eca 0x1ca00ac00b0006))) (q (q (w 0xcc659403f9d5e 0x2c00a80b91d5e 0x5600086670006 0x1c0c2f585671e3d) (w 0x230c5c38153088a 0x1d4c10189750802 0xcd406a80db194a 0x1d8c3ae8fb1035e)) (q (w 0xc454381bf0eae 0x2e452b8eaf012a 0xc00a8001007e 0x3e947024031807a) (w 0x3abc5eb89cb05c2 0x401887430ed6 0x560008667002a 0x258c411800904bd)))) (q (q (q (w 0x40018e45028e 0xc60e685908013 0x4272870d0022 0x6441940118006) (w 0x1e6441387d91646 0x20aa019c0010006 0xf6001875512fe 0x4212863f05c5)) (q (w 0x11c2a6403f802a 0x2c5f5803d0062 0xac1cf4031802a 0x12c01880b90f12) (w 0x260c427402b8006 0x126c33e83190db6 0x19d47bc82b7083a 0xe7c0198f7b0ce6))) (q (q (w 0xc9a018c0030736 0xc42c88943039a 0x440058beb007e 0xc2015c02b0006) (w 0xac05c874b0856 0x2c8a015cbeb0016 0xa741708333016e 0x139409e839b06ee)) (q (w 0xc2019c0030002 0xce000803309ca 0x1f6427280b70061 0x2fac01580090066) (w 0x2600a80010022 0xe447284650dc1 0x17a4040838d027a 0x95a008c0010006)))))) (q (q (q (q (q (w 0xc61cd802b86ee 0x424147802b1d15 0x36d43ad402b8006 0xc00a802b0ebe) (w 0xce03b83988057 0x213c071867507c6 0x814268806b1ade 0xcd40ec833703fa)) (q (w 0x180c00180090212 0xb419b40398056 0x4401c875b040a 0x400184e50056) (w 0x240668009002a 0x208c32b81ca8013 0x51c0e482570326 0x5400080030012))) (q (q (w 0x1d9400c4009800e 0x1dac00080030eee 0x2c01d88bc8023 0xafc6018d2c802b) (w 0x543ec87e30fbe 0x10a00ac00b0006 0x1d943bb877b10e2 0x5400180010076)) (q (w 0x201c394402b8016 0xe7c00182b5057a 0xb600085e90a52 0xf4401687790fcd) (w 0xac3ec88c10fbe 0x5400584eb0002 0xa00ac0010cce 0x3e003805b001e)))) (q (q (q (w 0xae4458402b90e2 0x268c1cf82610cda 0x355c3f38f2b01de 0x1e243ed87d90fae) (w 0x542d980030076 0x3e015800f0c06 0x1dec3c182050021 0xac007876b17f6)) (q (w 0x3e00380010006 0x3c00ac03b0199 0x2439b80868057 0x3e001802b001e) (w 0x81400780190f05 0x1ddc3b58bfb0ef6 0x4001802b0eca 0x1a4a007c0010cce))) (q (q (w 0x2fba00cc5e9003a 0x71c00583a910d2 0x5ac00c8fc90172 0x8f2015c003001e) (w 0x647e4802b17f6 0x66007800102d6 0x71c0058b231949 0x3c015c0b90006)) (q (w 0x3442a582d6805b 0x16843298333066e 0x81426486750ce6 0x1ddc5fd87750ef6) (w 0x64539802d0eca 0x3c00080030172 0xe640a583228033 0x212c04a82bf035e))))) (q (q (q (q (w 0x1c542728003022a 0x1c05c80190012 0xc020800f0002 0xb600780070172) (w 0x2fec3bd82051f09 0x2e400c8715005a 0x4001800f000e 0x355c07a400f8012)) (q (w 0x2d1c5358c088033 0x1f640018d570a9a 0xec460800b0fbe 0x1f5c00c87de805b) (w 0x3c001803b0fc2 0x38da00cc02d0016 0xa4415b80350cf6 0xe6c43d81fd040a))) (q (q (w 0x1d943c18011073e 0x1df43b580030eee 0x1dd405b8011801e 0x3c7a003c0070032) (w 0x6650e89f31702 0x322015c02b000d 0x3f2474585a50632 0x19cc32387770eca)) (q (w 0x132400780030cea 0xb6003802b0eea 0x191c016801d05ed 0xac3ba84c90ce6) (w 0x16940b4401d800e 0x3f245d182bf1eca 0x132433a87770eca 0x162016ce6b0eea)))) (q (q (q (w 0xf9c03b8d0d0042 0xe641bb867d1d96 0xc275812b00de 0x194c32886750002) (w 0x2f2010c4c90ce6 0x3440b8824d022e 0x7f46868059066e 0xca01ac0010006)) (q (w 0x39d45b783e71e7a 0x180c33a87770042 0x19cc3298035005a 0x1dd4264801d14e6) (w 0xc05c802b0eca 0x86003800f1cd6 0xccc19b80d105ad 0xd40108205009a))) (q (q (w 0x7453986730ca6 0x1d943bb87750992 0x39ac00080b90056 0x199c0078003000e) (w 0xec03640078002 0x1c00487370006 0x240018737010e 0x54003401d800e)) (q (w 0x76a008c01d0022 0x1c00080110016 0xaec00c83988023 0xafc4a98f670b3a) (w 0x1df43c1877f1746 0xb7400887650eee 0x2400080030e2a 0x43338007001e))))))) (q (q (q (q (q (q (w 0x51c4b1825e800f 0x258c090801e801f 0x335c6068001000a 0x4001800f0012) (w 0x1c002c009181a 0x460188006801f 0x1940b682e10671 0x6d401281b701f6)) (q (w 0xe5405c8147040a 0xc005800f0022 0x3c1c12b400b800e 0x1c002800312a2) (w 0x199c004800b0e2a 0xe00680018002 0x2002c3ad0001 0x5c00040078026))) (q (q (w 0x2e1d580008013 0x2006c7910001 0x2402e400f9006 0x1422008c0070006) (w 0x4e00580050256 0x1dc200ac2290001 0x3400084510612 0x1c043ff8233001e)) (q (w 0x45d080130ffa 0x5e00180070012 0x2e1c4ba80291941 0x205400a880b0802) (w 0x6bc0a78153055a 0x1ff43b88701022a 0x1c000800f001a 0x5c11980030012)))) (q (q (q (w 0x5600080131742 0x1ee43d884970971 0x113c22583d30bd6 0x6bc5c3844502a6) (w 0x3455281150802 0x75476e4017801e 0x202c3ea801700f6 0x1ff400a83010cd2)) (q (w 0x438087710026 0x2400380110006 0x661e18000802b 0x6440584011689) (w 0xc44000401d8002 0x860088298803f 0x283409686b503a1 0x20540a389751046))) (q (q (w 0x2e1c7ed801f0042 0x67c380832f003a 0x23cc3fe80191016 0xc004800f002a) (w 0x1c00580050002 0x2e1c4e087fe803b 0x11e43d8850b168a 0x1c0400e87d50cce)) (q (w 0x1ff400c880b0802 0xc000801511e6 0x2c0038009000a 0x7e14c802e803b) (w 0x7403d81c90029 0x8603d81c8803b 0x100438087ff168a 0x23cc3fe80191016))))) (q (q (q (q (w 0x240018007002a 0x9600580050002 0x8e01182a509c9 0x205427282fd05bd) (w 0x3ab430a82b512a6 0x3bbc22a8b8700f6 0x202c00e80250046 0x5447987fd0032)) (q (w 0xc00880010e02 0x2400380050016 0x1c0470c87fe802b 0x1c00080151012) (w 0x1ff200ec0090006 0x2ccc22381f50abe 0x1f54333887b07a2 0x1c045d0801d1e2e))) (q (q (w 0x43b880151012 0x240018007000a 0x4c31a87fc803b 0x202438087ff08a2) (w 0x74180880b002a 0x2400180070002 0x18d406384bc8047 0x22c048811507a2)) (q (w 0x1ff4180880b002e 0x340078771004e 0x1abc33340178002 0x202c01180170faa) (w 0x2024380801d0602 0x1c0048001002a 0x23cc00f40178006 0xc0038011002e)))) (q (q (q (w 0x7600580050012 0x24c0dc80fb0bf9 0x1ffc00e8e1900f6 0x1ff400a88090e02) (w 0x3c006801711e6 0x1c00580050002 0x202200ec0090006 0x1c00480150476)) (q (w 0x2cca00fc0010006 0x284c25f8a03136a 0x7c3ea86670036 0x1ff400a8809003a) (w 0x24003801711e6 0x6e0058001000a 0x3ec0a585570f7d 0x1ffc77785db0dd6))) (q (q (w 0x18d44db844708aa 0x6c180880b0802 0x202400b88f30ffa 0x40018701002a) (w 0x1400580070012 0x562e68eee800f 0x1ffc1fa809b09c9 0x43b880130ffa)) (q (w 0x36004800d001e 0x343fe80f51011 0x644058ba10026 0x21400a400d8002) (w 0xc000800700f6 0x19a447440038022 0x10045a3880907ea 0x3400180130ffa)))))) (q (q (q (w 0x43b880191016 0x140fa800d8012 0x3b3c0a582d4801f 0x19a43ea811509ca) (w 0x1ff42008b471012 0x644058ba1001e 0x400880090ee2 0x20540a580368013)) (q (w 0x19a427284071d8e 0x2d1c22388091102 0x9c3fe8401170e 0x1dc400680090006) (w 0x4400380191016 0xa6440a40038002 0xc47987fd1346 0x400887ff0992))) (q (q (w 0x1ec2003c00b000a 0x202400385470e9e 0x1ff42008b87168e 0x64405800311e6) (w 0x2c00080050ffe 0x1ec2003c0030042 0x202427284790f52 0x10045c38447168e)) (q (w 0x202c00188f30ffa 0x1400080070032 0x180210016 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h43 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u107 := (R u43 Z2170 43)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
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
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3432 u206 206)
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
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,Z926,(R u39 Z1866 39),Z2805⟩,⟨Z305,(R u82 Z1109 82),Z2096,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z517,Z1273,(R Z2324 u111 111),Z3769⟩,⟨(R u78 Z702 78),(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3978⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4129,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z340,Z1156,(R u98 Z2151 98),Z3323⟩,⟨Z544,(R u82 Z1323 82),Z2356,Z3897⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),(R u60 Z2656 60),Z4004⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,Z1023,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u123 Z2954 123)⟩,⟨(R Z400 u80 80),Z1192,(R u43 Z2224 43),Z3496⟩,⟨(R Z613 u80 80),(R u123 Z1382 123),Z2376,Z3917⟩,⟨Z784,(R u98 Z1739 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4025⟩⟩,⟨⟨(R u65 Z227 65),Z1065,Z2053,(R Z3015 u124 124)⟩,⟨(R u65 Z441 65),Z1235,Z2262,Z3637⟩,⟨(R u78 Z646 78),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2488,Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2768,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1877,Z2878⟩,⟨Z314,(R u82 Z1120 82),(R Z2111 u107 107),Z3222⟩,⟨(R u43 Z522 43),Z1282,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨(R u78 Z706 78),Z1533,Z2610,Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u98 Z1938 98),Z2920⟩,⟨(R Z352 u103 103),(R Z1176 u95 95),(R u98 Z2158 98),Z3328⟩,⟨(R Z562 u107 107),(R u82 Z1331 82),Z2361,Z3901⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 (R u65 Z1689 65) 98),Z2679,Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4153,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u39 Z2013 39),(R u60 Z2966 60)⟩,⟨(R Z405 u80 80),(R u32 Z1202 32),(R u60 (R u43 Z2229 43) 60),Z3524⟩,⟨(R Z617 u80 80),Z1423,Z2453,Z3922⟩,⟨(R u32 Z794 32),Z1746,(R (R Z2747 u119 119) u125 125),Z4029⟩⟩,⟨⟨(R u65 Z237 65),Z1074,Z2057,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z449 65),Z1245,(R Z2275 u124 124),Z3668⟩,⟨(R u78 Z651 78),Z1490,Z2513,Z3963⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2781,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R Z1901 u103 103),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z318 39),Z1130,(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z529,Z1288,Z2332,Z3817⟩,⟨(R u78 Z717 78),(R u78 Z1545 78),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z363,(R (R Z1180 u95 95) u119 119),(R u43 Z2172 43),Z3471⟩,⟨(R (R Z588 u28 28) u140 140),Z1355,(R u78 Z2365 78),Z3908⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1720 34),(R Z2699 u124 124),Z4012⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4158,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1044,(R u39 Z2019 39),(R u60 Z2977 60)⟩,⟨(R u1 Z420 1),Z1214,(R u60 (R u43 Z2233 43) 60),Z3559⟩,⟨Z632,Z1447,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3927⟩,⟨(R Z799 u14 14),(R u43 (R u39 Z1763 39) 43),(R (R Z2752 u119 119) u125 125),Z4034⟩⟩,⟨⟨Z283,(R u18 Z1081 18),(R u43 Z2065 43),(R (R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨(R u78 Z486 78),Z1254,Z2294,Z3697⟩,⟨Z656,(R (R Z1497 u95 95) u125 125),Z2539,Z3968⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2788,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4125,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z960,(R u34 Z1910 34),Z2904⟩,⟨Z329,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3317⟩,⟨Z533,(R u18 Z1306 18),Z2343,Z3854⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R Z2643 u119 119),Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),(R u39 Z1962 39),(R u123 Z2942 123)⟩,⟨Z389,(R u32 Z1187 32),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3489⟩,⟨Z601,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u78 Z2370 78),Z3912⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1732 98),Z2719,Z4018⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4164,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1057,Z2028,Z2998⟩,⟨(R u1 Z426 1),Z1227,(R u60 Z2240 60),Z3613⟩,⟨Z638,Z1464,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1793 u103 103) u107 107),Z2757,Z4041⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1094 18),(R u43 Z2076 43),Z3194⟩,⟨(R Z509 u66 66),Z1264,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3745⟩,⟨Z660,(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,Z2800,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4089,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u39 Z1867 39),Z2859⟩,⟨(R u39 Z307 39),(R u82 Z1113 82),Z2097,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z518,Z1274,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨(R u78 Z703 78),(R u32 Z1515 32),Z2594,Z3980⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z343,Z1158,(R u98 Z2152 98),Z3324⟩,⟨Z546,(R u82 Z1325 82),Z2357,Z3898⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),(R u60 Z2664 60),Z4005⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1025,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2958⟩,⟨(R Z401 u80 80),(R u32 Z1197 32),(R u60 (R u43 Z2226 43) 60),Z3498⟩,⟨(R Z614 u80 80),(R u123 Z1383 123),Z2435,Z3919⟩,⟨(R u32 Z785 32),(R u98 Z1740 98),Z2732,Z4026⟩⟩,⟨⟨(R u65 Z231 65),Z1069,Z2054,(R Z3017 u124 124)⟩,⟨(R u65 Z443 65),Z1236,Z2267,Z3639⟩,⟨(R u78 Z647 78),Z1478,Z2499,Z3939⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2776,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z1886,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z315 39),(R u82 Z1121 82),(R Z2112 u107 107),Z3223⟩,⟨Z524,Z1283,Z2329,Z3810⟩,⟨(R u78 Z707 78),(R u78 Z1534 78),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3984⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4135,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u82 Z997 82),(R u98 Z1942 98),Z2922⟩,⟨Z353,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3424⟩,⟨(R Z564 u107 107),(R u82 Z1332 82),(R u78 Z2362 78),Z3902⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 (R u65 Z1692 65) 98),Z2680,Z4009⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4154,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1038,(R u39 Z2014 39),(R u60 Z2968 60)⟩,⟨Z406,Z1205,(R u43 Z2230 43),Z3546⟩,⟨Z618,Z1428,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3923⟩,⟨Z795,(R u43 (R u39 Z1751 39) 43),(R (R Z2748 u119 119) u125 125),Z4030⟩⟩,⟨⟨(R u65 Z238 65),Z1075,(R Z2059 u103 103),(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨(R u65 Z450 65),Z1247,Z2276,Z3670⟩,⟨(R u78 Z652 78),(R Z1494 u95 95),Z2525,Z3964⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),Z2782,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,Z950,(R Z1904 u103 103),Z2897⟩,⟨(R u39 Z319 39),Z1132,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u43 Z530 43),(R u18 Z1293 18),Z2335,Z3823⟩,⟨(R (R u78 Z718 78) u80 80),(R u78 Z1546 78),(R u123 Z2622 123),Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),(R u98 Z1950 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z372,(R (R Z1181 u95 95) u119 119),(R u43 Z2174 43),Z3473⟩,⟨(R (R Z590 u28 28) u140 140),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2367,Z3909⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 (R Z1729 u2 2) 34),Z2700,Z4015⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,(R u39 Z2020 39),(R u60 Z2978 60)⟩,⟨(R u1 Z421 1),Z1215,(R u60 Z2235 60),Z3560⟩,⟨Z633,Z1452,Z2472,Z3930⟩,⟨Z830,(R u43 (R u39 Z1764 39) 43),Z2753,Z4036⟩⟩,⟨⟨(R u78 Z287 78),(R u18 Z1083 18),(R u43 Z2067 43),(R (R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨(R u78 Z497 78),Z1256,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3703⟩,⟨Z657,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3971⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2793,Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z961,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128)⟩,⟨Z331,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3318⟩,⟨Z539,(R u82 Z1316 82),(R Z2351 u14 14),Z3866⟩,⟨(R u78 Z722 78),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2647,Z4000⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,(R u82 Z1011 82),(R u39 Z1965 39),Z2948⟩,⟨Z391,Z1189,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3491⟩,⟨Z606,(R u123 Z1371 123),(R u78 Z2371 78),Z3913⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4020⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1058,Z2037,Z3010⟩,⟨(R u65 Z434 65),(R Z1229 u96 96),Z2241,Z3632⟩,⟨(R Z639 u14 14),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1794 u103 103) u107 107),Z2761,Z4042⟩⟩,⟨⟨Z300,(R u82 Z1103 82),(R u43 Z2077 43),Z3195⟩,⟨Z512,Z1267,Z2309,Z3749⟩,⟨Z663,(R u32 Z1502 32),(R u98 (R u82 Z2577 82) 98),Z3975⟩,⟨Z917,Z1852,Z2801,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4090,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,(R u39 Z1868 39),Z2872⟩,⟨(R u39 Z309 39),(R u82 Z1115 82),Z2100,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u43 Z519 43),Z1277,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨(R u78 Z704 78),(R Z1525 u14 14),Z2598,Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨(R Z348 u103 103),Z1161,(R u98 Z2154 98),Z3325⟩,⟨Z550,(R u82 Z1328 82),Z2358,Z3899⟩,⟨Z729,(R u34 (R u1 Z1668 1) 34),(R u60 Z2665 60),Z4006⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,Z1027,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z2963 u125 125)⟩,⟨(R Z403 u80 80),(R u32 Z1199 32),(R u43 Z2227 43),Z3500⟩,⟨Z615,(R u123 Z1387 123),Z2448,Z3920⟩,⟨Z786,(R u98 Z1742 98),Z2736,Z4027⟩⟩,⟨⟨(R u65 Z232 65),Z1070,Z2055,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u65 Z446 65),Z1239,(R (R Z2270 u107 107) u124 124),Z3641⟩,⟨(R u78 Z648 78),Z1479,Z2511,Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2778,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1898,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z316 39),Z1126,(R Z2114 u107 107),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u43 Z525 43),Z1285,Z2330,Z3813⟩,⟨(R u78 Z715 78),Z1535,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3985⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z361,(R Z1178 u119 119),(R u98 Z2163 98),Z3427⟩,⟨Z565,Z1337,Z2363,Z3904⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),Z2692,Z4010⟩⟩,⟨⟨⟨Z194,Z4155,Z194,Z194⟩,Z1039,(R u39 Z2016 39),(R u60 Z2969 60)⟩,⟨(R u1 Z411 1),Z1211,(R u60 (R u43 Z2231 43) 60),Z3550⟩,⟨Z630,(R (R Z1442 u96 96) u124 124),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3924⟩,⟨(R u32 Z796 32),(R u39 Z1752 39),(R Z2749 u119 119),Z4031⟩⟩,⟨⟨(R u65 Z239 65),Z1076,(R Z2060 u103 103),(R u60 Z3085 60)⟩,⟨(R u65 Z452 65),Z1248,Z2281,Z3690⟩,⟨(R u78 Z653 78),(R (R Z1495 u95 95) u125 125),Z2537,Z3965⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2783,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,Z1905,Z2898⟩,⟨(R u39 Z320 39),Z1135,(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨(R u43 Z531 43),(R u18 Z1297 18),Z2337,Z3848⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1548 u96 96),(R u123 Z2629 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),Z1955,(R u123 Z2940 123)⟩,⟨Z383,Z1182,(R u43 Z2179 43),Z3475⟩,⟨Z594,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u78 Z2368 78),Z3910⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1730 98),Z2706,Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u39 Z2021 39),Z2990⟩,⟨(R u1 Z423 1),Z1218,Z2236,Z3561⟩,⟨Z634,Z1453,(R (R Z2482 u111 111) u128 128),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1765 39),Z2755,Z4037⟩⟩,⟨⟨(R u78 Z288 78),(R u18 Z1087 18),Z2070,(R (R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨(R u78 Z498 78),Z1260,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3704⟩,⟨Z658,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3972⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2794,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4127,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨Z332,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3319⟩,⟨Z541,(R u82 Z1319 82),(R Z2354 u14 14),Z3868⟩,⟨(R (R u78 Z723 78) u80 80),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u60 Z2652 60),Z4002⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,(R u82 Z1012 82),(R u39 Z1971 39),(R u123 Z2952 123)⟩,⟨Z392,(R u32 Z1190 32),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3493⟩,⟨Z607,(R u123 Z1376 123),(R u78 Z2374 78),Z3914⟩,⟨Z782,(R u98 Z1736 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4021⟩⟩,⟨⟨(R u65 Z225 65),Z1063,Z2051,(R Z3012 u124 124)⟩,⟨(R u65 Z437 65),(R Z1230 u96 96),(R u60 Z2242 60),Z3633⟩,⟨(R Z643 u14 14),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2762,Z4043⟩⟩,⟨⟨Z302,(R u82 Z1107 82),(R u43 Z2080 43),Z3196⟩,⟨Z513,Z1268,Z2311,Z3756⟩,⟨Z664,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3976⟩,⟨Z922,(R u39 Z1854 39),Z2802,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4091,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z1872,Z2875⟩,⟨(R u39 Z310 39),(R u82 Z1119 82),Z2109,Z3220⟩,⟨(R u43 Z521 43),Z1280,(R Z2327 u125 125),Z3794⟩,⟨(R u78 Z705 78),(R u78 Z1532 78),Z2604,Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u98 Z1937 98),Z2912⟩,⟨(R Z349 u103 103),Z1167,(R u98 Z2157 98),Z3327⟩,⟨Z555,(R u82 Z1329 82),(R u78 Z2359 78),Z3900⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),Z2670,Z4007⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,Z1032,Z2011,Z2965⟩,⟨(R Z404 u80 80),(R u32 Z1200 32),(R u43 Z2228 43),Z3517⟩,⟨(R Z616 u80 80),(R Z1388 u95 95),Z2450,Z3921⟩,⟨(R u32 Z787 32),(R u98 (R Z1745 u66 66) 98),Z2745,Z4028⟩⟩,⟨⟨(R u65 Z233 65),Z1072,Z2056,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u65 Z447 65),Z1242,(R (R Z2273 u107 107) u124 124),Z3665⟩,⟨(R u78 Z650 78),Z1481,Z2512,Z3962⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),Z2779,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R Z1900 u103 103),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z317,Z1129,Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 Z528 43),Z1286,Z2331,Z3816⟩,⟨(R u78 Z716 78),(R u78 Z1536 78),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u98 Z1944 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z362,(R (R Z1179 u95 95) u119 119),Z2166,Z3445⟩,⟨Z572,Z1341,(R u78 Z2364 78),Z3905⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),(R Z2697 u124 124),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,(R u39 Z2017 39),Z2971⟩,⟨(R u1 Z417 1),Z1212,(R u43 Z2232 43),Z3553⟩,⟨Z631,(R (R Z1446 u96 96) u124 124),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3926⟩,⟨(R u32 Z797 32),(R u43 Z1754 43),(R (R Z2750 u119 119) u125 125),Z4033⟩⟩,⟨⟨(R u78 Z275 78),(R u18 Z1077 18),Z2064,(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188)⟩,⟨Z455,Z1251,Z2285,Z3696⟩,⟨(R u78 Z654 78),(R (R Z1496 u95 95) u125 125),Z2538,Z3967⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2787,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,Z953,(R u34 Z1906 34),Z2901⟩,⟨Z328,Z1141,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨(R u43 Z532 43),(R u18 Z1305 18),Z2341,Z3849⟩,⟨(R (R u78 Z720 78) u80 80),(R u32 Z1620 32),(R u123 Z2635 123),Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R u39 Z1959 39),(R u123 Z2941 123)⟩,⟨Z386,(R u32 Z1184 32),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3488⟩,⟨Z595,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2369,Z3911⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1731 98),Z2710,Z4017⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1053,Z2025,Z2997⟩,⟨(R u1 Z424 1),Z1224,(R u60 Z2239 60),Z3602⟩,⟨Z637,Z1455,(R (R Z2483 u80 80) u111 111),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,Z2756,Z4040⟩⟩,⟨⟨(R u78 Z293 78),(R u18 Z1089 18),Z2074,Z3177⟩,⟨(R u78 Z504 78),Z1262,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3706⟩,⟨Z659,Z1500,(R u34 (R u18 Z2560 18) 34),Z3973⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2795,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u34 Z1917 34),(R Z2908 u119 119)⟩,⟨Z334,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3321⟩,⟨Z543,(R u82 Z1322 82),(R Z2355 u14 14),Z3895⟩,⟨Z724,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u60 Z2655 60),Z4003⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,Z1021,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u123 Z2953 123)⟩,⟨Z395,(R u32 Z1191 32),Z2223,Z3495⟩,⟨(R Z612 u80 80),Z1381,(R u78 Z2375 78),Z3915⟩,⟨(R u32 Z783 32),(R u98 Z1737 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4024⟩⟩,⟨⟨(R u65 Z226 65),Z1064,Z2052,(R Z3013 u124 124)⟩,⟨(R u65 Z440 65),(R Z1234 u96 96),(R u60 Z2243 60),Z3635⟩,⟨(R u78 Z645 78),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2487 u80 80) u128 128),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2767,Z4044⟩⟩,⟨⟨(R u39 Z304 39),(R u82 Z1108 82),Z2089,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u43 Z516 43),Z1271,(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z670,Z1507,(R u98 (R u82 Z2586 82) 98),Z3977⟩,⟨Z924,(R u39 Z1855 39),Z2804,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
