import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2399985 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3825655833) (lf 1117020816129196200) (lf 1835104)) (node (lf 1812127763) (lf 14564270279) (lf 1121530463204868280) (lf 1812127763)) (node (lf 6509830173) (lf 7852499029) (lf 3244363) (lf 6509830173)) (node (lf 1433647) (lf 12839352759550854397980) (lf 131951059927056) (lf 1433647))) (node (node (lf 11208417415) (lf 1116994424494424216) (lf 1639370194860736556) (lf 11208417415)) (node (lf 47832447000599) (lf 129206509461643) (lf 3326211) (lf 47832447000599)) (node (lf 10846928735012546469894) (lf 118761685926086) (lf 3490145) (lf 10846928735012546469894)) (node (lf 3288719401) (lf 6376054863) (lf 113260167282716) (lf 3288719401))) (node (node (lf 13624369291) (lf 1441222253529727024) (lf 1666395641519816786) (lf 13624369291)) (node (lf 118209782145159) (lf 12322848423038629232654) (lf 3309861) (lf 118209782145159)) (node (lf 7046832169) (lf 53332287234073) (lf 3285391) (lf 7046832169)) (node (lf 3691421747) (lf 133606435250403) (lf 119858981978166) (lf 3691421747))) (node (node (lf 113811198713999) (lf 56630687883271) (lf 134706416484532) (lf 113811198713999)) (node (lf 14698111115) (lf 50033618231379) (lf 3391803) (lf 14698111115)) (node (lf 10994736874783114616842) (lf 136904298930329) (lf 3383707) (lf 10994736874783114616842)) (node (lf 12416622741) (lf 1044962122311188646) (lf 123159664394326) (lf 12416622741)))) (node (node (node (lf 9799024774) (lf 3825639449) (lf 1630362445917470794) (lf 136354877866086)) (node (lf 5570453523) (lf 1663051) (lf 16242262234) (lf 5570453523)) (node (lf 160532187676712) (lf 14832836821) (lf 3490127) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 121510733455517) (lf 95667712540696) (lf 1360113478899384334))) (node (node (lf 900812294652502150) (lf 172627352502314) (lf 132507057627309) (lf 900812294652502150)) (node (lf 10268893331) (lf 630859) (lf 3514795) (lf 10268893331)) (node (lf 127005338443943) (lf 118211594469526) (lf 3309923) (lf 127005338443943)) (node (lf 3288670225) (lf 6510288929) (lf 128653330300956) (lf 3288670225))) (node (node (lf 1171471) (lf 630857) (lf 16443662563) (lf 1171471)) (node (lf 119309428007049) (lf 113813011087502) (lf 3244331) (lf 119309428007049)) (node (lf 15637749927) (lf 119311441764505) (lf 3391859) (lf 15637749927)) (node (lf 7717937171) (lf 1892455) (lf 136351656640566) (lf 7717937171))) (node (node (lf 11745222791) (lf 127008023060679) (lf 13872528070710125199448) (lf 11745222791)) (node (lf 85837127663781805736280076) (lf 63227757748243) (lf 3375425) (lf 85837127663781805736280076)) (node (lf 95669055742090) (lf 12765570287955625000986) (lf 3506559) (lf 95669055742090)) (node (lf 31339772796951) (lf 66528037642343) (lf 1753174) (lf 31339772796951)))) (node (node (node (lf 4764917767) (lf 8120639513) (lf 15906726115) (lf 1917034)) (node (lf 14161207443) (lf 58829174300683) (lf 8658034785) (lf 14161207443)) (node (lf 12081004712) (lf 14832803989) (lf 3490135) (lf 12081004712)) (node (lf 96218744414351) (lf 1008927827197329564) (lf 119856968712216) (lf 96218744414351))) (node (node (lf 5033287691) (lf 1548349) (lf 7584161841) (lf 5033287691)) (node (lf 14429659287) (lf 630797) (lf 3162391) (lf 14429659287)) (node (lf 127005338427527) (lf 48934106603545) (lf 3211625) (lf 127005338427527)) (node (lf 97318524526737) (lf 1843420) (lf 117659421818926) (lf 97318524526737))) (node (node (lf 9961593089371192508422) (lf 1745097) (lf 2007157) (lf 9961593089371192508422)) (node (lf 1269787) (lf 6510206993) (lf 3211569) (lf 1269787)) (node (lf 15637881001) (lf 136903762043081) (lf 3252619) (lf 15637881001)) (node (lf 133602945163411) (lf 1612345848116297766) (lf 123159127523406) (lf 133602945163411))) (node (node (lf 1187857) (lf 127008023044231) (lf 136905641238745) (lf 1187857)) (node (lf 10335993998) (lf 120410953375891) (lf 3522881) (lf 10335993998)) (node (lf 4094009387) (lf 14832853195) (lf 95667175669776) (lf 4094009387)) (node (lf 1396146124410372118) (lf 13282160193960348811304) (lf 131956025983066) (lf 1396146124410372118)))) (node (node (node (lf 13355786375) (lf 136901614297257) (lf 15772442795) (lf 136355683172466)) (node (lf 46732801122323) (lf 120410416455883) (lf 3162371) (lf 46732801122323)) (node (lf 30239724199943) (lf 12617996333166656798742) (lf 3490139) (lf 30239724199943)) (node (lf 96768768655502) (lf 6510338135) (lf 131951596797976) (lf 96768768655502))) (node (node (lf 10403045515) (lf 4094107697) (lf 16175169712) (lf 10403045515)) (node (lf 118209782145171) (lf 14832738445) (lf 3178789) (lf 118209782145171)) (node (lf 1035927981128999046) (lf 66526426882121) (lf 3457387) (lf 1035927981128999046)) (node (lf 132503030849681) (lf 63229100089443) (lf 136351119769646) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 47834058006599) (lf 1675403390463148084) (lf 96216999387271)) (node (lf 10537361555) (lf 6510157841) (lf 3424567) (lf 10537361555)) (node (lf 7181017131) (lf 123709622493337) (lf 3187075) (lf 7181017131)) (node (lf 3825639445) (lf 128108608413863) (lf 133054732320846) (lf 3825639445))) (node (node (lf 96766755192972) (lf 598087) (lf 136905574121656) (lf 96766755192972)) (node (lf 1228942) (lf 5973385299) (lf 3227973) (lf 1228942)) (node (lf 7315365933) (lf 1810525) (lf 119856431841296) (lf 7315365933)) (node (lf 100617260679318) (lf 132506789404841) (lf 126458870415456) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 8120639543) (lf 1117024664621220008) (lf 128658296356966)) (node (lf 5570224147) (lf 15638012103) (lf 1990891) (lf 5570224147)) (node (lf 2214797329) (lf 14564368595) (lf 3293515) (lf 2214797329)) (node (lf 25841409253391) (lf 123709890978005) (lf 136349106503696) (lf 25841409253391))) (node (node (lf 13355901063) (lf 4094058539) (lf 1639371844329504812) (lf 13355901063)) (node (lf 47832446984211) (lf 981897982156300426) (lf 3350935) (lf 47832446984211)) (node (lf 10847144907794660253702) (lf 972895731106496662) (lf 3514795) (lf 10847144907794660253702)) (node (lf 3288719377) (lf 1843297) (lf 119857237147676) (lf 3288719377))) (node (node (lf 13624500363) (lf 1441222253529727008) (lf 1666395641519816754) (lf 13624500363)) (node (lf 7896026202252887867526) (lf 13893189830) (lf 3326245) (lf 7896026202252887867526)) (node (lf 11879653543) (lf 66526963769369) (lf 3375473) (lf 11879653543)) (node (lf 3557187603) (lf 15705358563) (lf 123157516910646) (lf 3557187603))) (node (node (lf 11745222795) (lf 12027736546106405347334) (lf 136355885252788) (lf 11745222795)) (node (lf 981870491076804746) (lf 63227757764691) (lf 3506491) (lf 981870491076804746)) (node (lf 96218878664843) (lf 136903761928345) (lf 3408255) (lf 96218878664843)) (node (lf 16443187381) (lf 1044962122311188646) (lf 126458199326806) (lf 16443187381)))) (node (node (node (lf 1543626759) (lf 8120639541) (lf 1630362445917470762) (lf 1884262)) (node (lf 10403094675) (lf 50033081294923) (lf 1056863) (lf 10403094675)) (node (lf 1417385) (lf 16443449557) (lf 3359063) (lf 1417385)) (node (lf 1360112928808026126) (lf 123709890928797) (lf 100065759117336) (lf 1360112928808026126))) (node (node (lf 1138699) (lf 172627352502298) (lf 130307833036972) (lf 1138699)) (node (lf 100615582834835) (lf 7315497035) (lf 3547567) (lf 100615582834835)) (node (lf 127005875314855) (lf 1777753) (lf 3342691) (lf 127005875314855)) (node (lf 7583703081) (lf 106390194929471084095537184) (lf 131951865233436) (lf 7583703081))) (node (node (lf 43433863553039) (lf 696393) (lf 16309182643) (lf 43433863553039)) (node (lf 828746454143238280) (lf 6510207053) (lf 3359023) (lf 828746454143238280)) (node (lf 12416589993) (lf 123709622509769) (lf 3424627) (lf 12416589993)) (node (lf 11289920813158069854226) (lf 57731273252903) (lf 1490998) (lf 11289920813158069854226))) (node (node (lf 13892706439) (lf 127008023109831) (lf 13872528070710125199416) (lf 13892706439)) (node (lf 121506572230805) (lf 118211795902611) (lf 3440961) (lf 121506572230805)) (node (lf 128654404575370) (lf 12765570287955624935450) (lf 3539327) (lf 128654404575370)) (node (lf 1396146674501828646) (lf 66527500755017) (lf 123159932829786) (lf 1396146674501828646)))) (node (node (node (lf 4765048839) (lf 101717107974297) (lf 130307900334251) (lf 133057014022256)) (node (lf 12013756563) (lf 58829979607051) (lf 1056889) (lf 12013756563)) (node (lf 1368103) (lf 9003002018649834406036) (lf 3539287) (lf 1368103)) (node (lf 792729753094504590) (lf 1008927827197264028) (lf 123155503644696) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 499765) (lf 13577380161132188991536) (lf 2885902347)) (node (lf 118209782161559) (lf 14832738507) (lf 3522841) (lf 118209782161559)) (node (lf 127005875298439) (lf 53332287348809) (lf 3342697) (lf 127005875298439)) (node (lf 132503030849709) (lf 1843416) (lf 119858445107246) (lf 132503030849709))) (node (node (lf 9731956875) (lf 1745101) (lf 66528306159701) (lf 9731956875)) (node (lf 6107144219) (lf 7583948817) (lf 3162419) (lf 6107144219)) (node (lf 1400875) (lf 119311441666201) (lf 3375481) (lf 1400875)) (node (lf 133052988022930) (lf 1612345848116068390) (lf 126457662455886) (lf 133052988022930))) (node (node (lf 1140973577) (lf 963883583378350214) (lf 136905641107641) (lf 1140973577)) (node (lf 10335993998) (lf 133605092909203) (lf 3547567) (lf 10335993998)) (node (lf 7315234859) (lf 14698569883) (lf 100065222246416) (lf 7315234859)) (node (lf 101167352135846) (lf 13282196226605859799080) (lf 133055537627226) (lf 101167352135846)))) (node (node (node (lf 10134610055) (lf 136901614297241) (lf 1062978719843958954) (lf 1982578)) (node (lf 117108525703317) (lf 129206509478091) (lf 3187075) (lf 117108525703317)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3244381) (lf 56628540203047)) (node (lf 96218677297294) (lf 6510338127) (lf 136349643374616) (lf 96218677297294))) (node (node (lf 11476787339) (lf 4094107681) (lf 16175136944) (lf 11476787339)) (node (lf 12282159239) (lf 1695823) (lf 3195173) (lf 12282159239)) (node (lf 3288670247) (lf 48934106505241) (lf 3178861) (lf 3288670247)) (node (lf 797232803100295312) (lf 194620672491619) (lf 1425454) (lf 797232803100295312))) (node (node (lf 113809185431687) (lf 56630687899719) (lf 1675405039931916340) (lf 113809185431687)) (node (lf 10537361547) (lf 7583899665) (lf 3473719) (lf 10537361547)) (node (lf 3154468875) (lf 136903762026649) (lf 3219847) (lf 3154468875)) (node (lf 93091568025198314593337364) (lf 127008828350631) (lf 136353267253326) (lf 93091568025198314593337364))) (node (node (lf 96766755192968) (lf 7047028807) (lf 136905573990584) (lf 96766755192968)) (node (lf 10335993998) (lf 7852433491) (lf 3293509) (lf 10335993998)) (node (lf 11879686315) (lf 53332555817045) (lf 123154966773776) (lf 11879686315)) (node (lf 1515577) (lf 136904835915945) (lf 128657893703776) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 1925227) (lf 131956831289446)) (node (lf 3422773267) (lf 15638143177) (lf 1990875) (lf 3422773267)) (node (lf 6509830169) (lf 14832804051) (lf 3342667) (lf 6509830169)) (node (lf 1360113478899417126) (lf 123709890977997) (lf 1179664) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 4093992987) (lf 132507057873101) (lf 13356032135)) (node (lf 47832446984199) (lf 1053962173263995018) (lf 3449251) (lf 47832446984199)) (node (lf 10847144912192706764806) (lf 118761685926038) (lf 3539297) (lf 10847144912192706764806)) (node (lf 7583703087) (lf 53332555800609) (lf 123155772080156) (lf 7583703087))) (node (node (lf 112711552868493) (lf 1441222253529661472) (lf 1666395641519685682) (lf 112711552868493)) (node (lf 1253401) (lf 13893189774) (lf 3162407) (lf 1253401)) (node (lf 12416524455) (lf 123709622509781) (lf 3457393) (lf 12416524455)) (node (lf 3691405331) (lf 16242229475) (lf 126456051843126) (lf 3691405331))) (node (node (lf 13892706443) (lf 118211393167559) (lf 2039929) (lf 13892706443)) (node (lf 1286173) (lf 63228026216531) (lf 3522875) (lf 1286173)) (node (lf 129204361732267) (lf 9150562459341049888920) (lf 3441023) (lf 129204361732267)) (node (lf 1499191) (lf 127008761233574) (lf 131955757547606) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 3825541145) (lf 1630362445917274154) (lf 131957099724906)) (node (lf 10403111059) (lf 58829979639883) (lf 25636634718) (lf 10403111059)) (node (lf 1482921) (lf 14564368533) (lf 3408215) (lf 1482921)) (node (lf 97318524510351) (lf 123709890863261) (lf 113259898847256) (lf 97318524510351))) (node (node (lf 1812062219) (lf 172627352436762) (lf 131957301805228) (lf 1812062219)) (node (lf 10268893319) (lf 761933) (lf 3383707) (lf 10268893319)) (node (lf 100617059360903) (lf 53332287348821) (lf 3424615) (lf 100617059360903)) (node (lf 7583703057) (lf 15101296856) (lf 136349911810076) (lf 7583703057))) (node (node (lf 43433863536651) (lf 178126521466952) (lf 133605898215603) (lf 43433863536651)) (node (lf 972861642219094152) (lf 6510207049) (lf 3457327) (lf 972861642219094152)) (node (lf 11879653513) (lf 136904298930391) (lf 3277173) (lf 11879653513)) (node (lf 100617462112403) (lf 56631493189671) (lf 117661569302606) (lf 100617462112403))) (node (node (lf 13892968591) (lf 118211393151111) (lf 13872528070710125068344) (lf 13892968591)) (node (lf 990895282651824268) (lf 133605361361107) (lf 3473729) (lf 990895282651824268)) (node (lf 1417261) (lf 12765570287405265141786) (lf 83572547584016) (lf 1417261)) (node (lf 1396146674501828630) (lf 66527500754985) (lf 126458467762266) (lf 1396146674501828630)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 15906726091) (lf 136355548954736)) (node (lf 14161240211) (lf 12175256455500821782538) (lf 1056881) (lf 14161240211)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3359067) (lf 30239724216359)) (node (lf 96768768688294) (lf 995415378645057692) (lf 126454038577176) (lf 96768768688294))) (node (node (lf 5033385995) (lf 499757) (lf 132507057856689) (lf 5033385995)) (node (lf 12282159251) (lf 15906480331) (lf 3375389) (lf 12282159251)) (node (lf 819750800968704134) (lf 66526963769431) (lf 3359083) (lf 819750800968704134)) (node (lf 97318524493969) (lf 15101296856) (lf 123156980039726) (lf 97318524493969))) (node (node (lf 96216999387275) (lf 14228750536) (lf 66528306159669) (lf 96216999387275)) (node (lf 6107127827) (lf 7584096333) (lf 3391797) (lf 6107127827)) (node (lf 3154485291) (lf 136903762043033) (lf 3424633) (lf 3154485291)) (node (lf 3825639475) (lf 1612345298024710182) (lf 128656685744206) (lf 3825639475))) (node (node (lf 792713258540826760) (lf 1035941177416278150) (lf 136904835801273) (lf 792713258540826760)) (node (lf 1261718) (lf 981902380739747986) (lf 3178821) (lf 1261718)) (node (lf 4094042157) (lf 14698504347) (lf 113259361976336) (lf 4094042157)) (node (lf 101167352135830) (lf 136905372803303) (lf 136354072559706) (lf 101167352135830)))) (node (node (node (lf 11208351879) (lf 136901614280857) (lf 1941613) (lf 2031736)) (node (lf 954862087519248530) (lf 129207314800843) (lf 3195139) (lf 954862087519248530)) (node (lf 56628003266567) (lf 119311441748119) (lf 3318163) (lf 56628003266567)) (node (lf 1450033) (lf 6376087639) (lf 1245208) (lf 1450033))) (node (node (lf 13624270987) (lf 4094042145) (lf 132506990739632) (lf 13624270987)) (node (lf 14429642887) (lf 5302214727) (lf 3227941) (lf 14429642887)) (node (lf 3825541159) (lf 66526426882073) (lf 3244397) (lf 3825541159)) (node (lf 1080961228892078224) (lf 194621209362531) (lf 113261912113206) (lf 1080961228892078224))) (node (node (lf 11745239183) (lf 56630687948871) (lf 136905641320661) (lf 11745239183)) (node (lf 14698127515) (lf 7584096273) (lf 3522871) (lf 14698127515)) (node (lf 7181033515) (lf 136904298930377) (lf 3416479) (lf 7181033515)) (node (lf 12416622771) (lf 127558852821190) (lf 1687630) (lf 12416622771))) (node (node (lf 96766755176584) (lf 729161) (lf 1121530463204868280) (lf 96766755176584)) (node (lf 2214830105) (lf 7852466261) (lf 3342661) (lf 2214830105)) (node (lf 15906218155) (lf 53332555817037) (lf 126453501706256) (lf 15906218155)) (node (lf 3825655861) (lf 136905372803273) (lf 133055940280416) (lf 3825655861))))) (node (node (node (node (lf 1204363) (lf 66524279136281) (lf 58830516477995) (lf 133056342933606)) (node (lf 5570256915) (lf 14564270217) (lf 1925339) (lf 5570256915)) (node (lf 6509830161) (lf 16443416787) (lf 3457359) (lf 6509830161)) (node (lf 1360113478899417102) (lf 123709890977949) (lf 85772107743256) (lf 1360113478899417102))) (node (node (lf 900812294115631238) (lf 3422904347) (lf 132507057873069) (lf 900812294115631238)) (node (lf 10256632912558071889926) (lf 1679437) (lf 3482023) (lf 10256632912558071889926)) (node (lf 100617059377319) (lf 118761685827734) (lf 3162467) (lf 100617059377319)) (node (lf 7583703085) (lf 6510321697) (lf 126454307012636) (lf 7583703085))) (node (node (lf 918828891648401546) (lf 1441222253261226016) (lf 1666395090623021106) (lf 918828891648401546)) (node (lf 84628054252200188107210760) (lf 13893157006) (lf 3211559) (lf 84628054252200188107210760)) (node (lf 11342766217) (lf 136903762043093) (lf 3482023) (lf 11342766217)) (node (lf 7717969971) (lf 16242262243) (lf 131953610063926) (lf 7717969971))) (node (node (lf 113811198697611) (lf 127007486189767) (lf 66528306077753) (lf 113811198697611)) (node (lf 85837127663781805736280084) (lf 50033618214931) (lf 3350935) (lf 85837127663781805736280084)) (node (lf 129204361715851) (lf 12765570287955625001034) (lf 3473791) (lf 129204361715851)) (node (lf 31339772796967) (lf 1908841) (lf 136353804124246) (lf 31339772796967)))) (node (node (node (lf 2617434119) (lf 8120639529) (lf 1630361895557480490) (lf 136355146301546)) (node (lf 12013723795) (lf 50033081278475) (lf 8658034801) (lf 12013723795)) (node (lf 1482925) (lf 16443482325) (lf 3473751) (lf 1482925)) (node (lf 97318524477583) (lf 1008927827197329612) (lf 117657945423896) (lf 97318524477583))) (node (node (lf 2885804043) (lf 172626681348122) (lf 1974385) (lf 2885804043)) (node (lf 12282175639) (lf 893005) (lf 3211535) (lf 12282175639)) (node (lf 127005875364007) (lf 66526426882133) (lf 3457383) (lf 127005875364007)) (node (lf 91882494582086001678942224) (lf 15101296856) (lf 1277980) (lf 91882494582086001678942224))) (node (node (lf 43433863536647) (lf 1679561) (lf 1099011914909499570) (lf 43433863536647)) (node (lf 972878684850667656) (lf 7584096335) (lf 3522863) (lf 972878684850667656)) (node (lf 15637815465) (lf 123709622509721) (lf 3342709) (lf 15637815465)) (node (lf 133602945179827) (lf 1612345848116297798) (lf 119860592590926) (lf 133602945179827))) (node (node (lf 7600842263877932630150) (lf 127007486173319) (lf 13872528070709319761976) (lf 7600842263877932630150)) (node (lf 10403111055) (lf 133605361377491) (lf 3506497) (lf 10403111055)) (node (lf 3288703019) (lf 121510733439131) (lf 85771570872336) (lf 3288703019)) (node (lf 1396146674501730326) (lf 66528037642313) (lf 128657491050586) (lf 1396146674501730326)))) (node (node (node (lf 11208302727) (lf 101717107875993) (lf 15906726059) (lf 1966192)) (node (lf 14161436819) (lf 12175328513094859710474) (lf 1056865) (lf 14161436819)) (node (lf 56628540153895) (lf 12617996333166656897046) (lf 3391835) (lf 56628540153895)) (node (lf 96768768688270) (lf 6510338139) (lf 128653061865496) (lf 96768768688270))) (node (node (lf 10403029131) (lf 499741) (lf 16175169768) (lf 10403029131)) (node (lf 14429642899) (lf 15906611405) (lf 3490077) (lf 14429642899)) (node (lf 1035923583082487942) (lf 53332287348761) (lf 3391851) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 1859683) (lf 131953073193006) (lf 132503030849705))) (node (node (lf 9731956871) (lf 1630279) (lf 66528305913909) (lf 9731956871)) (node (lf 6107127819) (lf 7584096329) (lf 3359031) (lf 6107127819)) (node (lf 58827026571307) (lf 136904298930389) (lf 3449251) (lf 58827026571307)) (node (lf 4094107701) (lf 128108608643271) (lf 131955220676686) (lf 4094107701))) (node (node (lf 79724123619464) (lf 1035945575462789254) (lf 136905574121688) (lf 79724123619464)) (node (lf 1261710) (lf 1089990970819895442) (lf 3195205) (lf 1261710)) (node (lf 3288702989) (lf 990912328639266970) (lf 117657408552976) (lf 3288702989)) (node (lf 101167352037526) (lf 132506789404873) (lf 1785946) (lf 101167352037526)))) (node (node (node (lf 13355835527) (lf 136901614182553) (lf 62129722712141) (lf 13355835527)) (node (lf 1237015) (lf 120410416439435) (lf 3293443) (lf 1237015)) (node (lf 56628540137479) (lf 119311441649815) (lf 3375457) (lf 56628540137479)) (node (lf 3288719405) (lf 6376087631) (lf 100066027552796) (lf 3288719405))) (node (node (lf 11476885643) (lf 3825606689) (lf 1990771) (lf 11476885643)) (node (lf 14429905047) (lf 5302214671) (lf 3260709) (lf 14429905047)) (node (lf 3825606697) (lf 53332287332377) (lf 3342701) (lf 3825606697)) (node (lf 1466419) (lf 194621209395299) (lf 117659958689846) (lf 1466419))) (node (node (lf 13892722831) (lf 47834057990151) (lf 136905641320629) (lf 13892722831)) (node (lf 14698111123) (lf 1728595) (lf 3359035) (lf 14698111123)) (node (lf 7181000715) (lf 123709622395033) (lf 3359103) (lf 7181000715)) (node (lf 16443154611) (lf 127558852821158) (lf 119861129461846) (lf 16443154611))) (node (node (lf 1204243) (lf 860233) (lf 136904768684216) (lf 1204243)) (node (lf 2214830097) (lf 5973385237) (lf 3342663) (lf 2214830097)) (node (lf 15906250925) (lf 53332555816989) (lf 128652524994576) (lf 15906250925)) (node (lf 3825655849) (lf 136905372803241) (lf 136354475212896) (lf 3825655849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15c60d681a50ae1 0x13c230fc56109d1 0x155c2aa44f18956 0xb1a310c4eb0aab) (w 0xd4c12a46238036 0x132e2b084ca86a7 0x1232312c3e908d1 0x157a256c4ad0abe)) (q (w 0x123428f86278ac2 0x137e2b084de8c53 0x42427d851d0981 0x14ba316c24d0c57) (w 0x18c61ea862f894e 0x154a319c14503e9 0x18d624686278c4e 0x95c16146258c4a))) (q (q (w 0x18e60fd81f48c6f 0x100a31dc26b0585 0xe4162463d8292 0x12f42a8853c8c7f) (w 0x46c0c2453d8842 0x190e0d282468c83 0x16aa322c5690919 0x2b407c4647846e)) (q (w 0xe5c1cc85de8c93 0x17841ce85ea8c97 0x5740c3464b8c96 0x12e42ac84d28c9b) (w 0x3ea0e5c1090396 0x80c0f544d3817e 0xa0c1ec84008c9f 0x118e0f184628ca3)))) (q (q (q (w 0xf7a329c0170051 0xd5423f4655825e 0x19661af83b28caf 0x3d232dc3610765) (w 0x1b407b465d8162 0x148629185208cbf 0x151c28344ef89de 0x19861b084808a0f)) (q (w 0x1362284c5230a11 0x158428a44a5894a 0x12a625484e289b3 0x1462270c55d09c1) (w 0x197432544a98952 0x15962b2848c89c7 0x173a1a4c34906a5 0x177a1a9c5b300da))) (q (q (w 0x173a2efc39f0742 0x1332331c00900ca 0x13b40c48665894e 0x2403285d089db) (w 0x19a603280088ccf 0x17861cd83a10bc1 0x19ae2e8806d0b69 0xe642e6806d0b61)) (q (w 0x158426b45b18cd6 0x19ae0f784d789d2 0x159a285c5610a15 0x133624684cd0a8e) (w 0x12ac267466d8312 0x19be09781f8899f 0x170c2df83350b91 0x19c603680fa8b7f))))) (q (q (q (q (w 0x932339c06501ed 0x128c261467589ea 0x76431544a38212 0x18c07b41d9849a) (w 0x18ae05480f48987 0xc92277c4ef0489 0x18c07d467785e2 0x14f629e81088cf3)) (q (w 0x2233dc0df01e9 0x157428b467d81be 0x14361b4850d0a2f 0xec416182b304a9) (w 0x1a0617285ec8cff 0x8dc2d746838c0e 0x91430f855e8d0b 0x8dc2d3455f891a))) (q (q (w 0x1a261f483d28d0f 0x22c18880eb0139 0x3ae1758324813b 0x10ea175c5230ad1) (w 0x129c2a24311850a 0x14d62b085348a8b 0x10ea137c26f058d 0x68c123456187ce)) (q (w 0x68c27682468ad3 0x155c2a544ed8916 0x1a2e0a581ba8a97 0x17c08d84ed0af1) (w 0xe6c1cb85cf06a6 0x1ac00443538092 0x1a3e08d84ec8d1b 0x11ba348c0d901e9)))) (q (q (q (w 0x8c16346938aa6 0x17441cf85ea8d2b 0x1a662ac84988d2f 0x1a6e08480010972) (w 0x199a34ec34308d9 0x15742a4469f80d6 0x1a860ce84388a93 0x2351c15d0315)) (q (w 0x3da24cc49b0932 0x5ec0b5449b81ba 0x804101859a8d4b 0x1aa60ae85b88d4f) (w 0x17f62fe839b0bb1 0x1aae2e1839b0b79 0x1a5c1cb839b0b9d 0x12ae25584e48d2f))) (q (q (w 0x3ea272c2070d39 0x1b4162469d813e 0x1abe03582c48d5b 0x3e2358c11b07a9) (w 0x129c26d46b380d6 0x17441cc85cc894f 0x1784325829d09b7 0x1ade10182468d6b)) (q (w 0x11ba349c3e90d25 0xec07b46b987d2 0x178426d46bb807e 0x90c26b81ec89b7) (w 0x14e62a385388d7b 0x14ba2a3c143032d 0x71c11544a7894e 0x1afe0ae840c8a5f)))))) (q (q (q (q (q (w 0x103a29bc55d0a6d 0x12ac11446c18772 0x1a36032868c8d87 0x1ac33383970cc5) (w 0x10ea331c6970576 0xe5c2f646c5833a 0x1ac32446c78bf2 0xa1e143807c8c93)) (q (w 0x16062db81a30b01 0x16022dbc181034a 0x122c35c45818ae2 0x1b2601080f88d73) (w 0xc9a365c0b501e9 0x14b2366c34b04ca 0x18cc09b452d8aae 0x18ce1c282548aaf))) (q (q (w 0x1b3e01080250651 0x3ea368c30904a9 0x53c20046d381be 0x9520a7c4370872) (w 0x95236ac3450696 0x42c11046d786ba 0x1b6618282548443 0x11dc23f81e308c1)) (q (w 0x1b761c186328db7 0x3d236fc09501e9 0x1b8e0fc86e18126 0x7ba372c6d50765) (w 0x66a253c3d3094e 0x1b416446e782ce 0x155e2ab81f88dd3 0x2d407a86eb8126)))) (q (q (q (w 0x1bbe1a683b28ddb 0x934000869909e9 0x7040e2869a89eb 0x1bc602980f68d33) (w 0x1bce2bc82d30be1 0x177c2e7839d0b99 0x1bd604680f88bbf 0x15d237bc35d0765)) (q (w 0x175a37cc5770742 0xeaa37dc5e50742 0x94c1c944ef89de 0xa7416143918722) (w 0x7b426b82468727 0x1bf61ed83c489af 0x11b237fc1cd03e9 0xeaa313c48d0c4e))) (q (q (w 0x145c2b146298c52 0xa2c14784f48e03 0x1c1615b842a8e07 0x1c1e2078227088d) (w 0x13d2384c3f50875 0x952385c2e705c2 0x15821acc35f06b2 0x844123846f033a)) (q (w 0xd5e1ab86d686bf 0x10ec21b817f0e09 0x1e400a80288daf 0x9ac194470580fa) (w 0x151e2a3819a8e1b 0x141231fc0410c7d 0x414b84a109ce 0x141602f80f8852f))))) (q (q (q (q (w 0xf7a078c05301e1 0x932387c12b07f2 0x4da388c4fd059a 0xbac28847138286) (w 0x158c24642eb891a 0x13f627e824c8ac7 0x144238ac06501f5 0x12ac2b545118a46)) (q (w 0x8be246822f0e2f 0x15ac26ec4f309b9 0x81c38cc48d03da 0x8c192471b8142) (w 0xcac1d6471d8642 0x1c7413a83208e3f 0xb0c35782768e3b 0x7d401081368d5f))) (q (q (w 0xfa41e7472183e6 0x1c9604881f48e47 0xb1227cc4f90499 0x94139472780be) (w 0xf92394c3dd07be 0x11da31ec3dd0c7a 0xa6c357472b87ea 0x1cbe19583b28e5b)) (q (w 0x123227dc4fb0499 0x148c28c45678ace 0x1c5e38b848c8a33 0xc4a28ac61f0a29) (w 0x1c5c115409b8136 0x123438083688627 0xec418483b28c3f 0x1c5e13583208e03)))) (q (q (q (w 0x91a398c3f5086d 0x51c32947338402 0x124624884e48ca7 0x13ba272c0630dcd) (w 0x127c00044ef892e 0x12862508000893f 0x422000c49d0001 0x12ec084449d8972)) (q (w 0x12ee25e81088973 0x42225ec4bf0211 0x13540ed41098982 0x93627b824c83b7) (w 0x76a246c56b0919 0x148c25b41db8aba 0x12ce27984b2896f 0x12c225fc5590a4d))) (q (q (w 0x156426244b18ab2 0x62ad80008983 0x93225cc55b0971 0x154425d424d8ab6) (w 0x13162a884f88977 0x140a25ec5410979 0x147424f44d58a3a 0x13ce28e84fa893f)) (q (w 0x1942250c4e70941 0x17842d844e78292 0xce419784f289ef 0x42c200843a89f3) (w 0x53c27dc42b02fe 0x5e00b81368a07 0x90a28ec38d0761 0xfb43164523846e))))))) (q (q (q (q (q (q (w 0x2ec38943eb87d6 0x155a293c1f503e6 0x13a22a0c0050122 0xa643574551895a) (w 0x156e01e82a48ab3 0x10aa2aec2c70586 0x15ae21b843b02fe 0x91a17ac09105e9)) (q (w 0x188423745518aa2 0x6741f385b1848e 0x38a2f0c439086e 0x2d40fa4621800a) (w 0xfd436b462d83a2 0x1b9e0df86388ca3 0xb1a39ac4f10485 0xf4001873784ee))) (q (q (w 0x28418b4739854a 0x1cf600e80088e77 0x14c625c853107e1 0x1cde00180650e6d) (w 0x3e239fc05701f1 0x1a5407c47418176 0x1d1604f80f48e87 0xb7c192474781a2)) (q (w 0x150604b85408e93 0xc923a5c01f0651 0x128c29f474d8162 0x1d4608282428e9f) (w 0xc9c190809105ed 0x2c160426984d2 0xe023a9c25f0632 0x11ba1c0c4c50a36)))) (q (q (q (w 0xa0c1ef44c5841e 0x9c4193451b87ca 0x1d5e27482468eab 0xc523acc09303e9) (w 0xd2c1d9475b84ba 0x9a612882688ebb 0xfde12783f70ad5 0x58625d84c902c1)) (q (w 0xf7c1ee80250269 0x7dc0ee81d28993 0x2ec099875f83f2 0x1d8e21284368ec3) (w 0x9523b2c3fd04a9 0x1ca21a3c351068e 0x9523b3c3dd0502 0x1b6a1b1c36306b6))) (q (q (w 0xfd43958769861e 0x9441fe86da8ed7 0x15942a584408db7 0x1db610a847a8883) (w 0x6ea3b7c21908fd 0xb943ad41bb82f6 0x117c3b642eb85d6 0x1db614d82c28eb7)) (q (w 0xf723b8c05f01ed 0x3743b8477384d6 0xb0c14086ae8eeb 0x13fc12482628eef) (w 0xd404084a1052e 0xc541b383690022 0x2dc3484011862e 0x6bc25c84d0806b))))) (q (q (q (q (w 0x9b43118326835f 0xa5e21882468493 0x10c61ff83f5026d 0x128a250c3370e75) (w 0x114424044d18356 0x4617280108903 0x72a268c1a709a1 0xacc368462383aa)) (q (w 0xa8615082c48da3 0x1cee17980b90649 0x18ec3bcc2b5086d 0xbcc192477b87ea) (w 0x1cb6127872c8efb 0x9ac31d855b058d 0x1dfe02080f68ab7 0xad427d42c98592))) (q (q (w 0x1e0631f80f689f7 0x53a3bcc7790ad5 0x2bc0fa44fb89f6 0x1574141856a8f07) (w 0x1e1612784850906 0x11ba36cc2b30db1 0x136400846358c6a 0x461d5851f0a16)) (q (w 0xb1a0afc15f081d 0xc0c17b478780be 0xc9c04887168f13 0x234386478b84d6) (w 0xa1431e478d812a 0x87c23f478f87ba 0x50c09a421f87f6 0x13a414b846e8f23)))) (q (q (q (w 0xa5e2b284ad0aaa 0x3ca3c9c2e5062d 0xb9418a479581b2 0x1a4e25686928f2f) (w 0x9523ccc4a90459 0x12ac116430f861e 0x95415b84368f37 0x7dc05a81d28f3b)) (q (w 0x2bc07c479f83e6 0x1e8e06983688f43 0x24601080910011 0x5dc15882ff03b1) (w 0x39e07480e7027e 0x170a074c0d90011 0xb442b9417785a2 0xac610885c883b3))) (q (q (w 0x3a217fc03f0011 0x68424e47a581b6 0xe2c12a47a7833e 0xabc21147a9871a) (w 0x8cc10482428f57 0x67c0d081088413 0x740c787908f5b 0x16602c8198831f)) (q (w 0x66a3c8c1b3032d 0x14322a3c5470272 0x72a286c79705ca 0xc2431940898112) (w 0x664352819a8397 0x1a963b183568c67 0x15ca3d7c06d058d 0xc0c17a417782ee)))))) (q (q (q (q (q (w 0x6941f485b085eb 0x16c60a481388ae7 0x1ec607c801f064d 0x9523d9c2b7029d) (w 0x44c0cd426784ce 0x1da63b484768f6b 0x10e225dc4bb0a01 0x2dc33d45018366)) (q (w 0x1a5c03180090cf7 0x1a40c084f700da 0x1b4e05b86d289ef 0x1b3c3dbc4870c65) (w 0x1a5c36980e10012 0x1a5c1b984f709b6 0x122c10086bc8f73 0x1ee407b46bd846e))) (q (q (w 0xa7c35647b989ee 0x80426b47bb8012 0x1ef63c4832689af 0x1ee2047c08f0011) (w 0x1ad431947bb8f76 0x2f401180210dd2 0x23407b46b58006 0x13dc3dc86b50f76)) (q (w 0x941ba86e88f77 0x38406f80090f6e 0x1ee427b87bb01f6 0x66c01f863286eb) (w 0x1eee27b80f88f6f 0x8dc100866b0485 0x9ac2a3466b8916 0x3dc020803f0dd2)))) (q (q (q (w 0x2fc05b80090dd3 0xdd432587bb0d6a 0x221bac4f70f72 0x3dc05e84f781c2) (w 0x1a5c36986b581f2 0xa0413a46d389b6 0x1eee19483250f73 0x5c434d47bf85e2)) (q (w 0x135e24584d682e3 0x1a5c33ec0e10cf9 0x1f0e09781f68f83 0x22164c0650591) (w 0x198a3e2c0bd016e 0x1f1407c80f50f1a 0x192c34b826b0592 0xf940a481348593))) (q (q (w 0x36c004413587ba 0x2c43a680f3012a 0x15e42c885a300be 0xf7608381050202) (w 0xc943e3c0950cc5 0x2c4271835501f2 0x80410185910bea 0x19ac2d144e38c96)) (q (w 0x2c43e2859101b6 0xd4c07c80f7013e 0x15e418f850486a7 0x9b41a9810707ba) (w 0xc7e082859084db 0xca21a9c0b106a6 0xd4c07c80f50f8e 0x1a5c08d84e304da))))) (q (q (q (q (w 0xdd42d985eb0c96 0x1baa136c2c90d8e 0x3e407a866300d6 0x192c34b8375017e) (w 0x9b42e043538592 0x5742fd426d86a6 0xf7605e80f886a7 0x46c2d280fd0cd5)) (q (w 0x242c985c301b6 0x27c05e80b1017e 0x192c33180f901ee 0xdd413683970b6a) (w 0x170a271c2c90d8e 0x624089811b03f2 0x8dc12284e90996 0x15ec2d281a301fe))) (q (q (w 0x12402f80d90126 0x138c05b80f901ea 0x1a5c24582c90d8e 0x9b41cb85b50c96) (w 0x3fc122426d86ea 0x1a7c07b42c9846e 0x1d02271c2bb0d96 0x138c33e850580d6)) (q (w 0x121c1a944e384da 0x91c27484cb030e 0x2a42c982010206 0x170c136848b01ea) (w 0x1ac333804909c6 0x17c2bd81a30576 0x103a1a9c3750b6a 0xd4c07b44cb876e)))) (q (q (q (w 0x138e035826e86a7 0x9b433e806b0e85 0x7e4355406b86a6 0x137c11581bf038e) (w 0xbbc16485fd09d2 0x8dc2bd83290346 0x169402b801d003e 0x34406e87c101de)) (q (w 0x136c1ba85b50916 0x17f40e384d681df 0x15ec24281a30206 0x1aac2c9800900a6) (w 0x2fc05e80b1016e 0x1b4c07780f5013e 0x16d4136806b09b6 0x9ac1f2406b86ea))) (q (q (w 0xb2607080f681df 0xd4e03583990bd1 0x9b41a9867b0d19 0x1ad4035839b0bba) (w 0x1ae13683530cf6 0x4340a281d303e9 0x11120a2c75f026e 0x133c0c2426d8a92)) (q (w 0xdd60e381ea86a7 0x1ee21cdc1a50e65 0x135e1948325003e 0x136e0a2801d0ebd) (w 0x137e00e801f07c9 0x16ce05d80b50011 0x30e00180070185 0x7dc0f980bb011d)))))))) (q (q (q (q (q (q (q (w 0x15ac14182c68b6b 0x192e1fa83de8bfb 0x198e05480ad0011 0x3e2333c3b300d5) (w 0xe742fb466b8092 0x2d437081f48d1b 0x1a7e1d8806a8d2f 0x9da355c1c70d79)) (q (w 0xa0413b46b58506 0x177c032877e8d7b 0x3da363c065058a 0xee422146d381b6) (w 0xff61fe84368dc3 0x19b20c5c4cd0315 0x5dc2de44cd8236 0x19b624a861682ef))) (q (q (w 0x3e2361c6c30919 0x1d06056873380d2 0x1cf23a1c0df0c55 0x1cf60cb81950072) (w 0xc161b7830505ed 0x3d21b7c01d01f1 0x146c13947b9815e 0x1f061e083e484e7)) (q (w 0x16ba3e2c06901f5 0xbbc07147c786fe 0x1f2605f80f885df 0x135e26b812f00dd) (w 0x1f2e2d683430b0d 0x1f362fa83430b21 0x22372c51d0dc9 0x1f123e7c06900c6)))) (q (q (q (w 0x15c00447d1817a 0xb442bc47d380a6 0x1f1c2fb47d58b9e 0x11541f5860a8faf) (w 0xa3c145870a8fb3 0x93c12883948fb7 0x1f7e3eb86008fbb 0x1c7a3f0c7dd0761)) (q (w 0x4c40cc471f86f2 0x840cc47e389be 0x120c1e247e58036 0xfa421943c58836) (w 0x1fa61ff843a8fcf 0xdaa3f5c1b70875 0xa1420147ed851a 0x102a0a8c47502a2))) (q (q (w 0xfec1ef47ef82ba 0x1fc62a7845887f7 0x1abc13b82b30ab9 0x1fd624b86008fe7) (w 0x41424b82010aa1 0xee431885668fef 0x1b8e05a86e28c63 0x1fe62c683370b99)) (q (w 0x1c723fdc1df03e5 0x652141c3210506 0x19c374403b8076 0xee01d81988dd3) (w 0x17f238ec3590765 0xa9416245fd849e 0xe1c1d842a5849e 0x1ffe1a581ca8ffb))))) (q (q (q (q (w 0xc1217ac31d05e9 0xe743c94305812a 0x1e4e056873e863b 0x1d42400c35104d1) (w 0x143b04751892e 0xbae1cf82ea8ec3 0x1aaa374c0030dd1 0x123c31246ab81fa)) (q (w 0x1d4e1d087528c4b 0x1f622acc24f0ab1 0x7426b445388a6 0x178624985e089af) (w 0x421afc49306bd 0xe642504011872e 0x12861ce87968733 0x14321cdc4950735))) (q (q (w 0x12542b9439d873a 0x15ce11b855e8a1b 0x1d7a3a5c01b0e95 0xee41e84797825a) (w 0x188600186208fb3 0x16c601283d90b61 0x1774401c2d10b09 0x15bc16885a0900b)) (q (w 0x10ae127842a900f 0xf4a404c3570765 0x1409b480b84ba 0x97430541d383a6) (w 0x9d4193480d8bba 0x203e00d81f684eb 0x1b2a200c42b0801 0x7440fc442b81b2)))) (q (q (q (w 0xfc39e4811816a 0xf7c28d84028e7b 0x176c16985828807 0x204e36883b08a37) (w 0x205630583e90c39 0x11e240bc05d01f1 0x96c385481987ea 0x4b4004425b84c2)) (q (w 0x2ec004481b8b6a 0x11e40ef81f4903b 0x9ce13983e4903f 0x3ea3acc0b50eb1) (w 0x18c07c4821816a 0x5960b281949047 0x1772412c38d0da9 0xc1c230482785a6))) (q (q (w 0x20a61dc872288c3 0x65a0c6c18d0589 0x134427e482b8372 0x203e00e880e905b) (w 0x7d2200c4010875 0x4bc0f9482f8172 0x20ce0e381ec9063 0x20d632285090581)) (q (w 0x129a264c3f50991 0x27c19244a78236 0xd4e1a9848c906f 0x5c227ac2ad09e9) (w 0xbe0c48185005e 0x118a0b8c0690335 0x6c07a430b8616 0x20ee0d282449073)))))) (q (q (q (q (q (w 0x154241ec1c503e1 0xec2da45518406 0x210602e882a907f 0xdaa087c10f0441) (w 0x8443a842218f32 0x61c00681248ea3 0x3c0914125830a 0x18ae06c862a8f33)) (q (w 0x49624e84c10249 0x3da02dc05b04dd 0x137c139426f80ba 0x210e06d86f089bf) (w 0xfea048c29f0121 0x1e6c24641298252 0xfee1b083b4853f 0x1c7220ec41d0e61))) (q (q (w 0x943d7479b8a3a 0x1e52422c19b0a8e 0xdfc3d147958152 0xbee17d845a8f47) (w 0x3b222dc4c10939 0x71c18940ed861a 0xf5413d83f2861b 0xadc12a427b87a2)) (q (w 0x9521e8c4390622 0x45434c43f387ee 0x211e0aa815b0232 0x2022361c15d0d85) (w 0x212e1d88849870a 0x21361d8838d1011 0xbee22182fb088d 0x128c25f854f0776)))) (q (q (q (w 0x5540c2484f893a 0xf4618483d090a3 0x10e421d84290ec9 0x1d960ae82288853) (w 0x8b411480850c45 0xec3f2808e810b 0x23e09787c303e6 0x102a311c3b9088d)) (q (w 0x652205c2230f56 0x11623f2c03b02d6 0xbf6235846f05fa 0x157a235c74f0845) (w 0x14fc211474f834a 0x19ae335864c8847 0x19aa429c0390011 0xa3435f466b899e))) (q (q (w 0x2156093879e8d7f 0x91a35bc1a30d6d 0x97435841a98352 0x12b4274856890af) (w 0x216616785dc8ad3 0xac42c5485b8c2e 0xffc21b42b18d4e 0xd9c043849890bb)) (q (w 0x13c02682bf06d6 0x173c06985a0810f 0x44c0fd81f6857f 0x11fa42fc189048e) (w 0xaa41b5447f87ea 0x145e1be85630a2e 0x183a03ec19d00f9 0x6942a846a98d52))))) (q (q (q (q (w 0x12543a748618926 0x218e0aa81868e9f 0x219608081070add 0x219e10e845f08f5) (w 0x125c101833508dd 0x21ae06d80f090d3 0x16822b9c1010ae5 0xb94223486d8202)) (q (w 0x125c2b9486f838e 0x5e0a380168ae7 0x20620a3c03700f1 0x35c24f487188be) (w 0x21d612b813490e7 0x442439c0d510e5 0xcd4313487782f6 0x21ee0ae860e90f3))) (q (q (w 0x1e0a43ec64d0ba9 0xb4c2c24783837e 0x22062ee861710ff 0x220e2ce83430c39) (w 0x22161d187df0c51 0xc9a443c2dd0b09 0x1842444c26b0f1e 0x24431d488b82ba)) (q (w 0x1e3c31e871704d2 0x1bfa048c40304d6 0x74c3cf40ab8156 0x36c33941d38e42) (w 0x5a635d816884d3 0x36c201c80f0011 0x18b440e80f501f2 0xb2602982c88c7b)))) (q (q (q (w 0x1bfe00481330b69 0x1cfa38bc0530efd 0x1f4c3e4478f8176 0xf8e22683e28f3f) (w 0xe4037878d0011 0x1e3606f86ca889b 0x3e23e4c0db01e9 0x113605f80f5089a)) (q (w 0x1f4e2c1804b0bb5 0x207a1cbc3970f45 0x125432147a3842a 0x1f9e24787e68c87) (w 0x21a407c39f1069 0xe7c3f64087873e 0x1ade24986b68fdb 0x1ef22a8c4930aa1))) (q (q (w 0x16a23dec74b003e 0x1a5c201481d81a6 0x2fc07a80f90072 0x1b161fa86c48807) (w 0x2240fc6970dfd 0x1c041b248359086 0x34c2d7488d8766 0x224640a8634911f)) (q (w 0x3b61c580ed075d 0xe2e1d883850e39 0xc6418e825d0bd9 0xecc14387048e3b) (w 0x169c06985ec850f 0x178c19e85948e0b 0x100620084388bc7 0x185a449c0670541))))))) (q (q (q (q (q (q (w 0xcd42f448919122 0x5243f248958c02 0x15f23f2c43b0802 0xb4c2bf489785a6) (w 0x169244dc5d51133 0x54c11647cb8f96 0x6341e2489d832e 0x4360868854831b)) (q (w 0x3bc44481490121 0x37c24440918ee6 0x2fc07a844d0f3e 0xbbc3a540ef8ec2) (w 0x113a0a4c039000a 0xca41ed82ef8616 0xbcc371873b03a2 0x3e401c81490012))) (q (q (w 0x100c0a4c0bf01ea 0x5441f181f88617 0x1d2c3aa813304e2 0x3d406d80f90012) (w 0x52405f84030856 0xcac3a441518806 0xe0c1c283f284e3 0x5741174383890e)) (q (w 0xee093803a87b7 0x22421f1c1d1105d 0x2e433b43f39106 0x1436108850c889b) (w 0xfcc33bc2110b39 0x2bc3e780f887e7 0x3d442980f88e93 0x16bc057842b0e97)))) (q (q (q (w 0xfcc30b81a50ae6 0x8d42af47558b76 0x13cc27e810909a2 0xb5c30586250602) (w 0x18a4107820b05aa 0x10ac3a444d19122 0x1d5426881010b5e 0x1d7a268c61707e6)) (q (w 0x182a312c1f9012e 0x95c2b2852d0d12 0xc943128113064e 0xcd42f480b30656) (w 0x189630b84d107e6 0x7e23a4c05f0f41 0x14b434481130896 0xc9c12b860b0aca))) (q (q (w 0xcd42f480b3064a 0xfcc31284d10656 0x1b2c00443f38c2e 0xcd419285e889a3) (w 0x23400446258656 0x36c05785868eab 0x41408080f90ee7 0x215621588348f3f)) (q (w 0xfaa444c4ab1139 0x1d441048635046a 0x1d4625684e90422 0x185416e86f10b05) (w 0x20b216ec4d107e6 0xc4c16b82f903aa 0xe5c12186290a2e 0x8dc1bf857301a6))))) (q (q (q (q (w 0x191428c84ad09d2 0xb5e03184d283ab 0x1464314827106d1 0x36c2d642718c8a) (w 0xb7407085f503aa 0x16b217cc3f30c2a 0x18542fa81d501b2 0xfcc16e82f90012)) (q (w 0xb7417c800901be 0x16b442a858283ab 0xfcc0ea8101020e 0xb7612e85d883ab) (w 0xbdc128830304e9 0x15602a882a84a3 0x90a13ac2e50c45 0x186c229824702ea))) (q (q (w 0x18d431384e906fa 0x181a17cc4ad0c52 0xb7618e831905ba 0xc0e00380bf0289) (w 0x96e18c825b062d 0x181a1b4c0070289 0xda212dc31d04b6 0x14441be825b013e)) (q (w 0xcd401586450c52 0x9443dd43698bd2 0xda6181836884a3 0xdf412d809f0cf1) (w 0xac32286290a22 0x6a212dc5e9066a 0xb5c12d41a9841e 0x68c326425b86d2)))) (q (q (q (w 0x1d443dc859c86d3 0xdf41bd833507e7 0x182c2f483350c52 0xdf41bd83f28a2f) (w 0x112c2ab43f38c52 0x96c28b80bf0c4a 0xfce1f9860a84b7 0xcd41f9425b84b6)) (q (w 0xfcc16b85e887e7 0x6dc01d425b84b6 0x165c1b4856c8077 0x96e12d84d086d3) (w 0x7442a082ef0e75 0x218a1f9c00907c6 0x13cc3d684a30092 0x82c10782c709fa))) (q (q (w 0xbe412b8279101a 0xdec1be861b0942 0x12343148511099e 0x53a13cc3350c8a) (w 0x1574161824f056a 0x114c26284a285f3 0x49c0ca445388aa 0x109c28044c5836e)) (q (w 0x96e12d85f6884f 0x22279c3170bd1 0x184216bc44d05ae 0x182c30d888b0d82) (w 0x27c05f84f28a03 0xddc16f8541028a 0x18a41bc86450a22 0x13cc144850089e7)))))) (q (q (q (q (q (w 0x96c24385630a6e 0x2cc44144f38b76 0xcd42f4844d028a 0x2ce12d84f30656) (w 0x17a204bc0970e49 0x95c004831505e2 0xb7c16282c300ce 0x1f940b6845280cf)) (q (w 0x201416681b909fa 0x110418080670bba 0x18441dc837705be 0x144425685530c16) (w 0x19e15683790c8a 0x5cc23484530845 0x1de4204840f07ce 0x14dc15680670512))) (q (q (w 0x158c31483b90aa6 0x182c30d8611095a 0x96c059842f090e 0xb5c2f4406783aa) (w 0x2cc033832b066a 0x19e12d848504b6 0x2212059c0bf04a1 0x20120b6c00901b2)) (q (w 0x19f4244425b8c7e 0x15440242d780ce 0x17dc15082790b76 0x75401f80390bd2) (w 0xc0c13cc06705ae 0xbc444980b285e3 0x2ce16b800704f2 0x220b6c06702da)))) (q (q (q (w 0x5b43aa8625012a 0xb5c24380670166 0x2406d87d68167 0x36c1ed85a882db) (w 0x5b43144279837e 0x21e20b6c5e9066a 0x25422784510c72 0xf0c0b68093011a)) (q (w 0x5b605980670bd2 0x2fc1f982790aad 0xdfc2dd83c301a2 0x19c06880bf04e2) (w 0x9c605985f702da 0x2401f805504b5 0x1560ea827100ce 0x1cec0eac2ef105d))) (q (q (w 0x5b402a8093012a 0x12141e180b300ce 0x15605984830166 0x19e08381050ad9) (w 0x3d400480af0de2 0x1e7a059c0550d96 0x1bac004416d8072 0x2cc02a816d0b66)) (q (w 0x3e402e886484b7 0x5b4004808d01b2 0x187412d80550166 0x2ce28285de80ab) (w 0x1d7a0b6c29906ad 0x2ec002848506de 0x1b3c1b984d284b7 0x2ce12d80b284e3))))) (q (q (q (q (w 0x2ce05980c10d65 0x9e62fb839f0bb9 0x1ef2059c0b304b6 0x1a143b2425b800a) (w 0xbbe070867285af 0x17a2178c0e10985 0x121405f83038d1a 0xd341a2846286df)) (q (w 0xbcc39d83e3089e 0x134a1a2c06b03a2 0xdce00480650c7e 0x2cc24183c3068a) (w 0x1d2a1bbc4850606 0xdbc18187bb05e6 0xdbe24283770166 0x2cc3c682ef0011))) (q (q (w 0xe7e33e80f486ef 0x209c37d43db817e 0x2407086f10df2 0xfce1bb80b30f1a) (w 0x1b1c1edc0b307b6 0x3e403686ec8847 0x110605980090166 0x1102211c4230b66)) (q (w 0x512220c423017e 0x19426980410d5a 0x108c05f8441000e 0x1b2a020c36f0166) (w 0x2fc3dd8251012a 0xdbc1ed80410bbe 0xadc28140418166 0x99617c8265029e)))) (q (q (q (w 0xa7427d82850ef1 0xeb41ab829d8eee 0x15ac35a82c306e2 0x1ac0598559090e) (w 0xe7a161c3030082 0xdbe16180bf0166 0x19400483450911 0x109415a83c3058a)) (q (w 0x2cc1a686d5029e 0x1ac05f86cd06de 0x19a21a2c0410586 0x1b6435682c50a82) (w 0x1b341a283ad064a 0x1ac05982c3017e 0x1b5c14285028587 0x177c03583b1070a))) (q (q (w 0xdbe0e5869e868b 0x104243834506ba 0xecc16185df00d6 0x2e43df42c380d6) (w 0xd2c3d986d4868b 0x10434f8667069a 0xa82020c2c300d6 0xddc18142a180ca)) (q (w 0xb0c1f985de8587 0xdc41c183b086e3 0x10403582c30bbe 0xdc63c580088587) (w 0xf41b8834b1025 0x1ac31d826b058e 0xdde16180410166 0xa1c20d817b02d1))))))))) (q (q (q (q (q (q (q (q (w 0x4bc37e84d701de 0xca400486e30256 0xe436882b70572 0xd3c1a586d5060a) (w 0x1ac1d980f501f2 0xb0c1bb80bf0166 0x542059c69f0082 0x1ac05983b3069a)) (q (w 0x7e2077c0410586 0xc94193844b07b2 0x100c1c6814882a3 0x1b5c32881510daa) (w 0x2fc34f80b30906 0x3bc020806b0586 0x2ce14d86d48083 0xa041c983f70539))) (q (q (w 0x18ec159855a81df 0x18ec0a7414984ca 0x15b20a8c2b3056e 0x2f439f416981fe) (w 0x9e40e5806a82f7 0x1772132c6670d3e 0xcf42c642798742 0x3f4081856e850f)) (q (w 0x182c28685ba853b 0x167431d86ad01fa 0xecc195834f0da2 0x5243d486170b5e) (w 0xec430e826500d6 0x2dc3be414980d6 0x5a60b485868573 0x18242dc81030d1d)))) (q (q (q (w 0x185a161c59b0b06 0xa7430585bb0a1a 0x1ac2ce87a902a2 0x1b5419583b104ca) (w 0xb1402f86ad0c76 0x1ac1a782650166 0x54416185c882a3 0x18ec1a780410562)) (q (w 0xb1402f80490d5a 0x199c132806b0166 0xdbc33341498292 0xc0c0a4815180d6) (w 0x1d74035414982a2 0x1a342f481518292 0x9e613c85e884cb 0x9e2161c48504c9))) (q (q (w 0x1ae4305427982a2 0x1ac07783b286df 0x54413c82650292 0xf841b7861681df) (w 0x13b427581130aaa 0x16042c285bb048e 0x12402f83c7053a 0xa0416383930f5e)) (q (w 0x524245832b050a 0xb0c077827904ca 0x99403583870766 0x16b405086aa81df) (w 0x3bc2f385c90c32 0xb0c0a880410562 0x1674132806b070e 0x52432c806b0762))))) (q (q (q (q (w 0xfd43b3404180d6 0xf7c0a187e881df 0x1020a1c4c907ea 0xc0a0a4c06b1096) (w 0x1ac02083b3069a 0x2f43d840418292 0x52614e816880d7 0x185a0a8c0410959)) (q (w 0x1fb42fb4169891e 0x17da132c6110bba 0x20143004279911e 0x1ac15c8008853b) (w 0xecc1c8829d1086 0xb0e083857880d7 0x1802181c1070afd 0x154430e436f90b6))) (q (q (w 0x10d40a7830b0b96 0x1b5c1e887a9033a 0x1ac241834d0696 0x1fb20a7c6010082) (w 0x84413c82430a2a 0x16743d484950d0a 0xd341bc86170c3a 0x18442fb834b069e)) (q (w 0x1774300848300d6 0x3f42d1414f829e 0x3f42d7430b8b22 0xd3c2ce87a906ef) (w 0x1ac0a786010696 0xd2e0828596829f 0x83430e83550b39 0x894206846b041e)))) (q (q (q (w 0x136429a824704ca 0x147c11a823309e2 0xcac1d584ef0a4a 0x221c1c0410c22) (w 0x1e4c05883858d22 0x4142c2859d1086 0x17dc1468383020e 0xf440ce85dd0c22)) (q (w 0xe442418379085e 0xc241d1838f054e 0x216c0a7849700d6 0xc0c2fd406b829e) (w 0x164c081857a829f 0x46c0c5406780ce 0xffc3b7418b8082 0xc0e1678600854f))) (q (q (w 0x6621a5c34b0bf5 0x3fc2bc43838372 0xe3e08085a2871b 0x157a1c8c1a50481) (w 0x124c30e43938082 0xe861a783b2873f 0x177202cc13100b1 0x1042b243038606)) (q (w 0xf6e020855087b3 0x17421efc1010b51 0x10430f43e190da 0xbd617a81f487e7) (w 0xeaa18ac0410629 0x1041b543ab8082 0xd9e020836686d7 0xc6a18cc0410631)))))) (q (q (q (q (q (w 0x10418b431b8082 0xdb6020836c862f 0x18a2160c0410581 0x10427744038082) (w 0x108e0208718881b 0x123221ac0410e35 0x1042b144418082 0x113602086448897)) (q (w 0x8ba229c0410acd 0x104318422f8082 0x11a602087f688c7 0x882189c0410625) (w 0x10436142218082 0xd4e020835288d7 0xa7a245c0410999 0x1042b9429f8082))) (q (q (w 0x12b60208860891b 0xc32264c0410e9d 0x104448430d8082 0x135e0208692899b) (w 0x18d226cc0410e39 0x1042b444eb8082 0xb7602082dc89db 0x15214bc041052d)) (q (w 0xad439c40418082 0x1aba02ac4390d5e 0x16ea15ac2b70e62 0x144418c44ef832e) (w 0xd340b6877689e7 0xbd617a844e82db 0x161406380730581 0x143c0dc84b30a0e)))) (q (q (q (w 0x129c18c85bb0a26 0x1ce14680a10402 0x172a063c1cf05e9 0xf0c30880c700e6) (w 0x17dc0d981110906 0x177412e859d0656 0x882039c5e90c16 0x222c146868501a6)) (q (w 0x16ec2d784830c22 0x17742d780fd00e6 0xf9c1ff847108ea 0x1cc41e884370eee) (w 0xd5c3d4859d056e 0xecc1ae83610da2 0x17dc1d883790c36 0x1ce1d888490dde))) (q (q (w 0x4e2063c6dd0759 0x5b40634221803a 0x96e00d825a818f 0x1cac23f81e308c1) (w 0xcfc1a084fc886f 0x67404785ba867f 0x91441d824303f6 0x118601c881e8683)) (q (w 0x20ba1e8c3d10765 0x2e407541cd839a 0x8543fd881888e3 0x4f609e8184894f) (w 0x5fe398817f0e11 0x12ce00285410f75 0x492210c15d0841 0x133c42f413d827a))))) (q (q (q (q (w 0x8cc120450189e2 0x56c24f810903fa 0x61c08a811902aa 0x140e27884cf0312) (w 0x1e42286c2570631 0x274066450f80c6 0x1c39e409d875e 0x145e1e883b08a2b)) (q (w 0xfca29ac15d045d 0xb941b6454185ca 0xfd4352872a8aa3 0x1fd4426839e8aab) (w 0xec415982b48ab3 0xe7c1ab835d069a 0xe72159c7f50cda 0x17dc398880d04f2))) (q (q (w 0x1cc1bc81cb056e 0xd342f4835d0656 0x1fd4336839f06ae 0x1fd41d882b30ab2) (w 0x1cc1d987f480e7 0x72e0c485ba80e7 0xff412a87310e59 0xad601e877e8567)) (q (w 0x8ac2f787651039 0xfd4394439d8eca 0xff60a88756873f 0xc6a2acc63f0e29) (w 0x148c2d2455b85ca 0x2ec3af455d80e6 0x144418d455f800a 0x15960d283fc8ac7)))) (q (q (q (w 0xe4a136c26d0895 0x1cd4220456780e6 0x15ae29c84528ad3 0x8860cb82210329) (w 0x99a245c0730915 0x99e16282c70532 0x5422b2c4950ac9 0x504298415180e6)) (q (w 0x9ee0f3827a8a63 0xa522b9c0730881 0xccc27e45b98552 0x154c1af432d865a) (w 0x8dc14f433389d2 0x8dc2b3435f81a6 0x11322efc0ff09fb 0x179e12e84f389e6))) (q (q (w 0xc521eec06907b9 0xa0436843158e16 0xf52140c2c5058e 0xeca08ec3bf023a) (w 0x15ac20742818502 0x15ae0e3822e87ab 0xaca0c2c1a50309 0x8040f742b3884a)) (q (w 0x18660d981108c0f 0x17542e982750b99 0x15b22e6c5cf0bb2 0x9742ad456d866e) (w 0x17cc37085ee8ab7 0x15f42f385768bb3 0x17be039844c8aef 0x111622282e50bb1))))))) (q (q (q (q (q (q (w 0xbda2ecc4d90b9d 0x69430b42f7860e 0x1e2417b847a860f 0x17ce10a887085ef) (w 0x73c22f82f50eb5 0x28418c42f5842a 0x1b437a865e8c3f 0x16c62d8843a8c47)) (q (w 0x1d7a313c8930b65 0xc441d646298906 0xbcc05c83288623 0xffc3f5463184d6) (w 0xc46188825487ff 0x2aa31ac3350755 0x1dcc2d940ab8426 0xd1600283448c73))) (q (q (w 0x143a322c4951075 0x124c0d4416382c6 0x124e00286ec8353 0xd02127c24f0f65) (w 0x125c14b4341892a 0x5ce0b98420852f 0x9120b4c1690999 0x123c26b424580e6)) (q (w 0x2e605c84b28843 0x1f120b4c46502d1 0x27c18b448f815a 0x12ce0cf8530892b) (w 0x1692131c3cb04c5 0x68c2bd44cd81a6 0x1524222868289af 0x12442e5444584da)))) (q (q (q (w 0x1246300861d0b3a 0xeca287c1b70c31 0x18663f087271026 0x1a9437b830f0759) (w 0xc3e1fa87630aaa 0x15ea184c3090f39 0x155643285a501fe 0xe4a333c42510b9)) (q (w 0x5bc0b045818b02 0x58611582290066 0x113a073c27d01cd 0x1cec0e883e308e6) (w 0xbcc31883c303aa 0x14ba0b7c73b03a2 0x1cc1fe41d58952 0xbce12e882884fb))) (q (q (w 0x33606781e10199 0x1752067c2370b41 0x68c2ef41e182ba 0x113e19e833287c7) (w 0x1642239c15d053d 0x141c22944a98402 0x183413a86048c63 0x17962f286130be2)) (q (w 0x18ec163803d06e1 0x41c2c1403d8492 0xdfc3ea43718bfe 0x161a309c403100e) (w 0x10fc36d46698422 0x1e9c428849c8cdb 0x62a339c1fd03fe 0x20f2341c15b009a))))) (q (q (q (q (w 0xabc204468d8146 0x94c15942a98552 0x161c080859284a7 0x41407e85a48567) (w 0x1b442244098566 0x1a460ae86408d1f 0xbfa349c7a90761 0x9bc42087410152)) (q (w 0x14b442b42ff902e 0xb040c583d9080e 0xa7a203c25d0c62 0x126a318c313108e) (w 0xa5234fc0dd1072 0xa5615581790976 0x112a155c4fb0589 0x9d42bf4445888a))) (q (q (w 0x6c34a44bb8afa 0x13ee00287968037 0x9ca34ac1ad0bbd 0x7c2355c12f0ec2) (w 0x3440ca81130e8a 0x110426e85c9033a 0x34413785828d73 0x2a42cd46c18d52)) (q (w 0x241c980f50206 0x1a607b806900c6 0x18c2684393833a 0x6540cb86b9003a) (w 0x1cc360839300d2 0x89c06886a902a6 0x4c091401d844a 0x48e098817080d3)))) (q (q (q (w 0x15ca098c0dd0cb9 0xdec388417189e2 0x656165833f0806 0x65e0d0820d07f9) (w 0x14f2106c6630709 0x18c3694225855e 0x81e10381ee867f 0xe160cc85b1058d)) (q (w 0x19ba1c9c33d0c3d 0x10c15241dd83ba 0x14c2021c277058a 0x73c287427784fe) (w 0x1932047c831011e 0x120c30d41cf8b6e 0xff6242861a854b 0x112a01ec26b0079))) (q (q (w 0x1f0430d444b80e6 0x14f61d485e689a3 0x16c614f823d06a5 0xdee1bd837d0ce9) (w 0xb04146811d0fb5 0xe9c33a84bf010e 0x146431782cd0596 0xb8417285ef08a6)) (q (w 0x27c29e408784ba 0x164c24b805d01f2 0x1424043411d80ce 0x125c08e85890bde) (w 0xd400440878b26 0x4760bd8843006b 0x19c15980870b1e 0x19c08e82b2810f)))))) (q (q (q (q (q (w 0xdf6061886a85c3 0x35c281823d053d 0x14f624b804d02b6 0x2401087c10c65) (w 0x9bc02e80d901f2 0xb2c385853d0b12 0xb9c12b825904be 0xdaa12cc2e50c36)) (q (w 0xa3c16083a7005a 0xea43a98314851f 0x165a165c2cd0596 0xa3c165828d0906) (w 0x144428c837d04b2 0x162c220844d0a12 0x19c2c982b3092e 0xb9430d80870b2a))) (q (q (w 0x2152043c2e10b1e 0xea418b42598f1e 0x163c04f844d0a22 0xa3e24b811d01ea) (w 0x47407c84950b1d 0x11341f98511074a 0x3640048057092e 0x21c14780d101b6)) (q (w 0x19c2c982b304b2 0x36400d8008810f 0x17c421877101f2 0x19c15980870b1a) (w 0x6c3ba85908037 0x21d2043c0670566 0x12142798595078e 0x162c2c48597080e)))) (q (q (q (w 0xea4243809f0b1a 0x21c13784970b1e 0x96434f849b0092 0x164c06e80f500ce) (w 0x47400d85910566 0x17d200dc0670566 0xc6c1728591067a 0x152c42740878632)) (q (w 0xace0dc8708851f 0x582165c0730721 0x58609f81c703fa 0x186a0b2c1b302c9) (w 0xf0430d42e188be 0xc6e21f83c685cf 0x91a1b5c4490c35 0x1cc120424780e6))) (q (q (w 0xdf603983aa8483 0x11ba1c8c07308d9 0xbb430d43a580e6 0xe9e039843285db) (w 0x186a1d4c43f0911 0x74430d43ab88ba 0x90e039824283a3 0x108a1e0c0730805)) (q (w 0x1cc21a43c780e6 0xf6603983d887e7 0x186a201c07308a5 0x1cc11744078c5a) (w 0x108e21f876a845f 0x2002219c43f0ec1 0x1cc1754435887e 0x826039820885d7))))) (q (q (q (q (w 0x42220c7850c35 0x10fc0a2401180e6 0x112621f875e828b 0x1da2226c43f09b5) (w 0x10fc1824453887e 0x11760398462860b 0x203a189c0730625 0x1cc235445f80e6)) (q (w 0xbf603982fc88c7 0xa7a1a9c07306a5 0x1cc186429f80e6 0x24621f8090861b) (w 0x186a0e9c43f03a5 0x1cc275446b8c7a 0x43621f810c88db 0xb72237c07309d9))) (q (q (w 0x10fc12d42dd887e 0x94621f825084b7 0x186a020c0730081 0x1cc0c5406b80d6) (w 0xae615c861a8317 0x157a21bc43f086d 0x1cc2a04483887e 0x12260398500890b)) (q (w 0x15aa24ac0730a05 0x1cc291449780e6 0x136e03985e68937 0x18d21eac07307a9) (w 0x1cc2bb44eb80e6 0x13ce2f9861a89db 0x173217bc43f05ed 0x10fc3c44501887e)))) (q (q (q (w 0x9b6039826c8a07 0x179217ac2f50c35 0x1cc3094523887e 0x150603985808a7b) (w 0x15a21afc07306bd 0x1cc29a455f80e6 0x5be0b7861a8a6b 0x65a2b4c0730d05)) (q (w 0x1cc239419780e6 0x15ae039863088e7 0x111621f80730889 0x13ea0cac0730329) (w 0x10fc35544fb887e 0x15de408861a887f 0x16c2047c08f0c35 0x219c30d407380e6))) (q (q (w 0x72e2b881ca8b03 0x15522b8c2370abd 0x3d402f80d981b2 0x8042af458981f2) (w 0x6d40d881108b1f 0x18c0b385468363 0x222429241678006 0x6d6206837d033a)) (q (w 0x10363e886790011 0x149605882010b39 0x14942d8c1c7078d 0x1aec0b54525813e) (w 0x179626785728b9b 0x5f60be84170b99 0xbd627983c305e9 0xf0e2d4845d0b4d)))))))) (q (q (q (q (q (q (q (w 0x193a1f4c3e90fb1 0x14442f74417838e 0x17360e3853489e7 0x179e42187930419) (w 0x160218ec4f30639 0x74114436186c2 0x13ce3a085ba803b 0x1534299827b05f5)) (q (w 0x7f40ff84bd0946 0x12f626685ea84f7 0x13360f6879903d5 0x125a210c3350841) (w 0x1ed40f540d781ae 0x14bc24b823b02a6 0x112c27083d9094a 0x28441944e1838e))) (q (q (w 0x8d4427452f8b86 0x7560ea83968a9b 0x15ea1cbc7f90ba1 0x78c088456d8ada) (w 0x6dc0d9847f0e56 0xe66172839883c7 0x17ba121c2030485 0x188c00445638ac6)) (q (w 0x5c60b882408b03 0x9062e586070b39 0xe7e1cf80ef0cd9 0xa5a283c5070805) (w 0x13ea2f9c203066a 0x225430e40c18182 0x181e032878089f7 0xe922a3c5470b75)))) (q (q (q (w 0x284103461389f6 0x186e0688472840f 0x1dec30fc3470079 0x141e28382c08c5b) (w 0x18ea0b7c2a502dd 0x115429840b38166 0x126a1d2c3a50722 0x1e3c41a445581fa)) (q (w 0x13c02684988a63 0x6540cb84a2809b 0xed622983b4809f 0xd9c1b6802d09e9) (w 0xce4197870308be 0xd54048432f85ca 0x191c2af4091807a 0xd9e0c085568673))) (q (q (w 0xc4a229c5e50c99 0x824027445f8dce 0xa0614083b0809f 0x13d601e85030e19) (w 0x16b22abc1330891 0x42c09c45e58cd2 0x4e631985ba8217 0x18c60d1804b030d)) (q (w 0x100a253c12f094d 0x157a31ac7d90c5e 0x36c342463d83f6 0x240b884c30cbb) (w 0x167407e85668987 0x36c2d78823015e 0x19a628a819d0cba 0x79c12083610c39))))) (q (q (q (q (w 0x1294300820303d2 0xf6424684c30626 0xc342ef85850362 0x34400380030cba) (w 0x19a42e580db0b5e 0x1c22001c515033a 0x14314400783c6 0x57a0d8c0bb025a)) (q (w 0x70c0ed415f8522 0x8cc10584570132 0x131c000824d0972 0xcc11540998242) (w 0x1b2400440338452 0x9a432485808243 0x2a605488168387 0x12ac419823b0451))) (q (q (w 0x71c1ec8573094a 0x78e34e81f083b7 0x42e0b5810b0c65 0x171a0b5c25d0a0d) (w 0x109c2dd41e9838e 0x7760ee87c28483 0x8cc11a813b035d 0x93612183db0c9e)) (q (w 0x1a62148c06b0761 0x8ac14f815502b6 0x7c2115c5730956 0x114c2fd43618226) (w 0x2761a7809c884f 0x114e2c281070c01 0x5404e845780ae 0x115a04ec0bd01ea)))) (q (q (q (w 0x2f404e80cd069e 0x15842364015802a 0xc9c2818328813b 0x2f400a80f8819b) (w 0x115e3ff83b0802b 0x5ec359829100cd 0x3d20bdc015017a 0x2f419183af060a)) (q (w 0x15c033801f08ae 0x2f407c825b002a 0x541fe817b002b 0x66c0a58876802b) (w 0x115c1d940578332 0x19ec00a8008817b 0x4c416480668297 0x22098c0bd0296))) (q (q (w 0x155405880f300a6 0x19ec00a81310812 0x2f600a867d017a 0x344098c6850619) (w 0x133c03e81888297 0x32408880450ae6 0x1a5c24981130256 0x52c2e580ab0dc6)) (q (w 0x12405888170b76 0x38c04a874d0692 0x1162048555017a 0x1424160828d07bd) (w 0xa9419482570bde 0x12402f83e1008a 0x25420480b10aaa 0x3e405e838f01c6)))))) (q (q (q (q (q (w 0x3d430084090162 0x3e2022c4090162 0x1554058804500a6 0xcac01e40458812) (w 0x2f608e804480fb 0xa200ac0150069 0xa603b8079029a 0x19c05887c90029)) (q (w 0xdda00ac045017a 0x16741d983b1104a 0x2dc07540458742 0x56022801480ef) (w 0x116186823b0b61 0x106a03cc1930b75 0x6e42dd40b787ae 0x544274804e817b))) (q (q (w 0x15ac11d81ec809f 0x542f4868d038a 0x16a2064c57309ba 0xd2c0a781010bce) (w 0x5f421c40eb8746 0x53626e81ec8297 0x17e20a7c1b30b75 0xbac2e2417b85d6)) (q (w 0x4f20bec5bd0b82 0x44c0f7413d846a 0x64e18e85d88313 0x5820cdc3ff0b75) (w 0x153412241618472 0x5ee0bd85ea8367 0x112c2a481e90a45 0x15e02b87c28373)))) (q (q (q (w 0x159a0e2c27904c9 0x116c26641e9833a 0x4bc0ee805683db 0x96e108845480af) (w 0x7ec132c6850abd 0x71c126408f811e 0x2ce059803c849b 0x1a8a03ec07d0bd1)) (q (w 0xf9416381130092 0x9fe13f83a48523 0xcac19a803d0bd1 0xb061ed85ca807b) (w 0x8d411981ab03d9 0x93612685ca860b 0x8a2182c3050485 0x80c30e432382b2))) (q (q (w 0x80c25683048653 0x18142e281c707b6 0xf64252815109d2 0x153c20582fa860b) (w 0x8cc11a84a30a7e 0x18d217dc3d90a96 0x9f417d81410276 0x16521a4c3b90abe)) (q (w 0x11b21a5c5a70f36 0x8921bbc3ed0e5e 0x83c11c87e702f2 0x13242b282258416) (w 0x128c2a782fc8743 0x166410883388747 0xaae2fe82aa874b 0xebe304855b0be9))))) (q (q (q (q (w 0x5ae024828d02d5 0x11fa1efc79b0b39 0x3bc38480070d16 0x6ac123400782fe) (w 0x8540e640ef83fe 0x8560bf8110839b 0x432123c3510cd9 0xa0c23b410d8432)) (q (w 0xa1e14385da8507 0xd4632680eb084d 0xe12075c0eb0bf5 0xa1436b406180c2) (w 0x14400084ae850b 0xf04275807c8003 0x1eda028c5ef0a42 0x197c03686230242))) (q (q (w 0x486208873080fb 0xe1632f863f00f9 0x197c347803f00f9 0x188c0b3800880fb) (w 0xf9643785f687c3 0x17da1ffc6ad0b75 0x11b21ccc59d0732 0xf2e1c982070796)) (q (w 0x145a205c61b01ed 0x94c4044411833a 0x49e09385ba88af 0x1ba096c12d0b75) (w 0x6642dd406f8302 0x6de0db85ba8333 0x16ea097c12f0b75 0x1742dd406380c6)))) (q (q (q (w 0x6460c885ba80bb 0x4da036c06d0b75 0x60434541378302 0x11de27285ba88b7) (w 0x16ea0a2c1810289 0x1ebc2dd44a58dd2 0x4d60c08134895f 0x16ea226c1810899)) (q (w 0x19c42dd44b98f9e 0x131e40d85ba8987 0x16ea218c1810861 0x19542dd44cd902e) (w 0x140e41f85ba89cb 0x74a283c1810e41 0x6342dd41d38302 0x14260c08526831b))) (q (q (w 0x16ea249c1810925 0xec2dd44c5898a 0x14560c087128077 0x50a00bc181002d) (w 0x4a42dd41438302 0x16602c85ba8253 0x16ea0ddc1810375 0x60405c426f84de)) (q (w 0x58e0b185ba8173 0x16ea291c65f0b75 0x123c2dd42218442 0x149e31385ba891f) (w 0x16ea2a0c1810a81 0x1f8c2dd450f8a1e 0x158634785ba8a93 0x16ea21fc43f0b75))))))) (q (q (q (q (q (q (w 0xe0c2dd42ff85fe 0xcfe19f85ba8707 0x72a0b2c1650b75 0x10342dd41818302) (w 0x103627085ba8397 0x16ea0dac1b50b75 0x59c2dd42b38566 0x48e09185ba82cf)) (q (w 0x16ea270c7b70b75 0x129c2dd40038006 0x42e08585ba894f 0x16ea2b5c7330b75) (w 0x6c42dd41dd83ba 0x70e0e185ba8363 0x16ea054c0a90b75 0x1842dd43dd87ba))) (q (q (w 0x23e04785ba80c3 0x16ea086c10d0b75 0x15c2dd4385870a 0xf861f085ba80af) (w 0x16ea03ec07d0b75 0xbc42dd40c18182 0x160600a85e885e3 0x6603d80190d69)) (q (w 0x1ee1db886f05cd 0x1b4433f8425016d 0xecc32c83590612 0x66205bc7010762) (w 0xdd413e8113033a 0x1a9a173c57309ba 0x166603682e70386 0x17a415c82490011)))) (q (q (q (w 0x80c14b85f30656 0x8cc1d142498c2e 0x157c2a981ab034e 0x6ae101815107b6) (w 0xa5e1f0864900cd 0xbfc279820d10c9 0x92215cc1050036 0x59c036820305ce)) (q (w 0x185a124c60103ca 0xdbc12483a3895a 0x160419a81688493 0x187430082490406) (w 0x1e9401284ae8493 0x44c0f7809f0986 0x67426e86850332 0x80c1ed85730abe))) (q (q (w 0xefc358419980da 0x128c1ba82570a56 0x13742968233058e 0x157c02f819f0342) (w 0x16141ed857307b2 0x80c305846f0236 0x9320ccc4050332 0x54427481e505a2)) (q (w 0x2012126c57309ba 0xfb40d743bf823a 0xefc2f482d110d2 0x5d42a986850466) (w 0x182c1ed81510abe 0x80c124842f0bba 0x29434c43bf8332 0x4740f7864f0bd2))))) (q (q (q (q (w 0x182c2c285690236 0x68426e86850bba 0xf6c2b9855f033e 0x66410183bf08de) (w 0x1240c541998c02 0x89e068822701e6 0x8aa1dfc1670571 0x29411380730446)) (q (w 0xfb432781ef013e 0x46c2b9846d09ba 0xf8610185810c16 0xf82113c2270455) (w 0x6641df8581066a 0x15520ccc1e50492 0xbfc004822b8c56 0x664300424989e6))) (q (q (w 0x2940d082268333 0x7bc0b881eb013e 0x18720f5c57309ba 0x10440b841998332) (w 0x6ac02e82e683df 0xf6c0d688150b0a 0x3b2113c6170406 0xf441888071008e)) (q (w 0x8cc3058377035e 0x8c434281750a3a 0x80c1ed855f033a 0x59c113842f0482) (w 0x11e256819903ca 0x185c038c41107b5 0xa02023c199008e 0x121c1ca40ed80da)))) (q (q (q (w 0x5d61d88701049e 0x6be068809f0089 0x89e036852301f2 0xcbc2fb4231808e) (w 0xf3405180a50bba 0x13741f2883306ea 0x152c2f785190ae6 0x8c40b4860b07b2)) (q (w 0x80c0238581090e 0x1a140f74169854a 0xa1c1e541ef8f36 0x14442b984dd0b1a) (w 0xe4c2ce42318bde 0x14440f7823104ba 0x80c07685810bde 0xec405e83d081db))) (q (q (w 0xd2c07f857c83df 0x15f2062c0c505fe 0x3142ca810303de 0x664023816901da) (w 0x137408d8416808f 0x182c15280470ae6 0x29401740478c3a 0x213c08d81f10d1a)) (q (w 0x15940eb81c7046a 0x13a40d284c901de 0x15cc26e84cf02a2 0xdd2017c3d90a96) (w 0x45442740ed8236 0x71c11a83750466 0x1262076c2cb01da 0x122c34681f10016)))))) (q (q (q (q (q (w 0x554427849d0236 0x7fc0fe80330452 0x16040d280ed0476 0xf9c240400b838e) (w 0x95c16f83d304da 0x7c404f8327064a 0xf64296857309ba 0x159c0e1868481db)) (q (w 0xb9c0b082010b3a 0x12ac202816980da 0x1742c241998ae6 0x8c613e82e7035a) (w 0x3b2120c19906dd 0x46c2f480ed86aa 0x7ec305802f0b3a 0x13a423285650736))) (q (q (w 0xbe30b81c702a2 0xbc120424f880a 0x1032017c047080a 0x1743ca424181a2) (w 0x13cc22985af0012 0x180408081050036 0x9b601781e502ce 0x544274800b0c2d)) (q (w 0x152c2b984ab09ba 0xbc136800b87b2 0xbe0238465080a 0x9b6100865b0b39) (w 0xbc02386170462 0x3d433181488463 0x1a1418680d104de 0x7941188167109a)))) (q (q (q (w 0x93c017c02f008e 0x1014017800b008e 0x2e152804708ca 0xbe2b984ab02d1) (w 0x29424c815b01ad 0x167407685e90d1a 0x7c433981fb0402 0x182c2fb811b06ea)) (q (w 0x71c2b984dd099e 0x101401780a5890e 0x10e2017c2a5008e 0x35e212829b031a) (w 0x144c10080a10299 0x752050c3990b3a 0x70c34285af04f2 0x18042fb82e50142))) (q (q (w 0x2f403040ed838e 0x11c01780a5052e 0xbe15281e50016 0xbc02380d71011) (w 0x5422b402f8016 0x11c052802e80c3 0x45c251402f854a 0x163c1048375046a)) (q (w 0x54427481950402 0x200a06bc57309ba 0x17dc06b859d05fe 0x35e2ee86010c16) (w 0x35a08bc4f30419 0xbe005802f090e 0x92400d82010a5d 0x7942b984dd0572))))) (q (q (q (q (w 0x7940b3802f0b02 0x1672005c2a50016 0x294023402f88d2 0x163a005c2a50016) (w 0x9e418640a58d0a 0x11c425884d0d0a 0x11bc2c2400b8016 0x2e00582a4808f)) (q (w 0xd61ee833f0069 0x8d4119813b03d9 0x13742af827d06ea 0x6ca06bc1c70ae6) (w 0x80c0ff81fd02c2 0x13a4255854b01ae 0x71c0a8857307b2 0x4ee00583c9080a))) (q (q (w 0x11dc26680d90011 0x44c04f874509e6 0xfcc32783c70036 0x15cc26e85810406) (w 0x90413740d9838e 0x4ec06c837100ba 0x1d142b580e881b3 0x71c10183c7013e)) (q (w 0x15ac3d240e9867e 0x21ca0a6c09f0e8a 0x1140f885630026 0x21bc1dd8529029a) (w 0x1ff407485f505ca 0x13742c083c9080a 0x71c1ec854b0ae6 0x34434283128027)))) (q (q (q (w 0x71c10183c70e8a 0x4ec00580130c3a 0x234071401381b2 0x524266826f0186) (w 0xcfc08b4045802a 0x16bc07f8584811b 0x3661c685a28187 0xa3a074c3a30025)) (q (w 0xf640ff81fd046a 0x3a430a85650992 0x4c00583c9080a 0x60c24a40e9838e) (w 0x3441898497047a 0x27c051837501ea 0x16042b983c709ba 0x45e10180a3838e))) (q (q (w 0xeec24f82e9088d 0x12740f884bf0232 0x3440aa87450212 0x152c18982290066) (w 0x7fc0fe84dd0956 0x28c2b983d90476 0x3a4019c581038e 0x4c00583c9080a)) (q (w 0x13ec13f861281d3 0x67c3428585023a 0x80c1ed82430d6e 0x13a421780130792) (w 0x187400581510aa6 0x1c430e413b81d2 0x3a6074813b00e3 0x3a400981170c39)))))))))) (q (q (q (q (q (q (w 0xc6412b81348027 0xa92056c09f015a 0x6941d340138026 0x11f41eb832081d3) (w 0x111c0fd845105be 0xedc0e388330886 0xf642a5857309ba 0x4d61138198822f)) (q (w 0x45a050c0a10c01 0x111c16f8347106e 0xf642a581c7076e 0x17a417285f6822f) (w 0x2c1db8447022e 0x4c0e383d90a96 0x7ec03b82f6822f 0x149406b8255064a))) (q (q (w 0x1de1e48347086a 0x78a09dc2b50545 0x152413981130322 0x125c068826f037a) (w 0x1dc09d841b02a6 0x15cc26e81170252 0x71c216800b0026 0x137a03bc135090e)) (q (w 0x125c06880f70322 0x45e09d841b02a6 0x2a402e86d30011 0xb0c18f838f0246) (w 0x45c03d84190bd6 0x121c00583d90a96 0x1dc2c08015085a 0xa6c1ff4077826a)))) (q (q (q (w 0x70c2aa407780ee 0x1dc1b740a980ce 0x3bc0fe854c80ef 0x71c30b85650992) (w 0x5441ec84e90a96 0x11941e48405022f 0x101401980130016 0x1dc091c00b0792)) (q (w 0xacc054819880ef 0x2a600980770016 0x2c03b82b30539 0x442054c0130152) (w 0xd8c23f821f043a 0x94c2f481c70142 0x4c03b84870c5a 0x10dc19240a18016))) (q (q (w 0x13a058c3550162 0x13e2ce802f033e 0x2c42f4807b073d 0x17dc1ec854b009e) (w 0x4c00586010bba 0x2840548077090e 0xf242028032809f 0x13e00580a9009e)) (q (w 0x2c135876d0c3d 0x3b42f440778026 0x5fc091848700ee 0xdbc027800b0026) (w 0x13c005801302fe 0x1de4268684809f 0x101408b826d01ad 0x13c00584650792))))) (q (q (q (q (w 0x1a941da407b8026 0x1ec009800b07ea 0x196c022407b809e 0x121c03d81e5109a) (w 0x10140198013009e 0xa9403d800b0792 0x10c252810a8017 0x125c06884c30046)) (q (w 0x4e2b08153058e 0x1a6a011c3050c11 0x47c04181a70466 0xdd4419827d0abe) (w 0x13a4077857309ba 0x10e0af803382a2 0x11606880dd0261 0x130c09c809f06c1))) (q (q (w 0x13e005806d05de 0x1142b984dd10b6 0x4a03dc601038e 0x1ec00581e500da) (w 0x3da009c60110b6 0x13a03dc0f9035e 0x71c2b984dd008a 0x17741948042809f)) (q (w 0xee4223844b0a6e 0x10e0e383d90a96 0xbc4041c7430011 0x80401940a1891e) (w 0x14dc2ee859d02be 0x152c1dc84470896 0x182c05081c707b2 0x2c02780450c22)))) (q (q (q (w 0x79403e40a18c2e 0x6b42b3407d8016 0x2c61a682828153 0x13a4121801d0619) (w 0x2c2b984ab02a2 0xf9c330401d838e 0xcc1e781fb0952 0x140413a815f04ba)) (q (w 0xb7c22880b10bd2 0x14b41dc84470886 0x112c29b83d90a96 0x10c0114033838e) (w 0xcc305402383ca 0x1f430880130046 0x4e30b800b0142 0x17437982d30975))) (q (q (w 0x1d12011c50100f6 0x9bc4404033808a 0x6e2021c07d008a 0x71c03e80430046) (w 0x79400980150b02 0x4e00583d90a96 0x46c348823906e9 0x76a011c1c708c6)) (q (w 0x10e0ae85cd0e8e 0x1844011c0230c15 0x133c26e8013008b 0x16b2009c00b0ae6) (w 0x743538237011a 0x1f61e480d70406 0x17425c822b00cd 0x2c02783a88143)))))) (q (q (q (q (w 0x1f2027c6170606 0xf2402780d704da 0x28403d404f8026 0xea401981f080fb) (w 0x89c03d84df0226 0xc6c2b984dd038e 0x13c00a80130016 0x17a419680ac8067)) (q (w 0xbc2ee809101e6 0x79430082cf05aa 0x17bc28880130636 0x3bc25185cd01a2) (w 0x8cc0a884e90c2e 0x19340248463046a 0x133c30881c7060e 0x4e019800b0ae6))) (q (q (w 0xca42ce838707f5 0x46443985f70026 0x190c1cd81850212 0x8cc11a861701de) (w 0x5742e6846305ae 0x54427481c70c22 0xcc2b984ab099e 0x2c30840138016)) (q (w 0x4e01980130086 0x1382017c0770991 0x174019c09f0312 0xfaa021c4cd04de) (w 0xa52027c2ad0602 0x107c01884f9062a 0x1fbc20783ef04c6 0x13fc2a783bd05fa)))) (q (w 0x154c25181090a56 0x112c29b85ef0a22 0x46408a81a50c9a 0x15cc267815d030a) (w 0x80c16582350466 0x3bc15109d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2877773149089082458118),(1,10403012654),(3,75264524642109967228846224),(5,1925175),(8,19109802627395240610011181250073182240),(9,16107069495),(10,1761313),(11,126455045496879),(12,70428415458705789296976014),(13,123155503128600),(14,1116955933533462560),(17,93702893889445425003814959),(20,7379382256351304581254),(23,1121520009857064992),(25,767593552236554010706955395118),(26,14429691950),(29,1085468126852767790),(30,1040445321497026649),(32,1117019163707097185),(33,11438035247731078258734),(34,93702893907523045968764975),(35,79168595681312),(38,1751943688910684175),(39,36574323054390372534222892),(40,8523328073703642333216),(42,596757829582484924594896044208),(43,1040432129304018990),(44,1040428280677720110),(45,127007485730951),(46,9731956782),(48,9187564045425270448161),(49,9597706286),(51,123155504037921),(52,10847144921538958262311),(53,995415378846400626),(54,13892706350),(55,7600707155339020124207),(56,1117025213838975008),(57,211692274781003802),(59,2454453846526911654760338417967151),(60,792727004046802990),(61,78073043542049),(62,1008869542140952609),(65,120406792028294),(66,777460801270943853281802534952),(67,846825948315481241548315213846),(68,34457448261756137867935784),(70,10537345070),(71,72846303851787962955448352),(75,116010826260627),(76,567611094139203013474866425690204280012806),(77,73752592536779443454320793),(78,1085464275340427320),(80,123154899255329),(81,517944747164557345),(82,85765598216217),(84,62126433763345),(85,100617461899411),(89,1058472921126330575),(91,72846451641951274138943641),(92,8486470661088258187311),(94,132503030603822),(96,968374534259236910),(97,10470162465),(98,72846267147449349813157921),(99,9187514500331408580808),(100,2029353535434223960083),(102,8043748798918967836787),(103,113260167282749),(107,4243210534905205604384),(108,981870490338148385),(115,5760432135305116262818064030212122),(116,1657386792527921199),(117,128657893703713),(119,1441214006856851488),(120,84672462856331),(132,222104838832168),(134,1121496923871535150),(135,136351858401432),(142,14429692049),(144,1121528814138876131),(146,6125540256393235927987932551790632),(147,100616656707630),(150,100616522227758),(151,127005875298350),(155,1035920284480225327),(158,6125540258509040606778617514811434),(161,9187564043226314096687),(162,69519986811792372689428527),(163,792718756300308619),(164,85772108693537),(165,16174678187),(167,132503030833198),(168,413),(177,132502762119214),(178,1085496714423746606),(181,5276250746872016855119),(182,9187514500331408662735),(183,968387731620257906),(184,4026990640),(185,1639370192847233067),(186,9150670557278187036828),(187,1008919578443644982),(189,569520125960471728564357226575),(190,569518312129322200471960215606),(192,11142482000992471924750),(194,1360149213027319846),(197,463901001343385614),(199,100067437764751),(201,846820508149536170096974290966),(203,25841274978329),(205,136905372278830),(212,1441218403963764753),(213,4464625538324618469408),(216,129204898291758),(218,351604291002770912147040108570),(219,132503030800430),(221,797231153564221487),(226,12766200861180407545948),(229,968358592347521070),(230,1121514516997644435),(231,11142914363603156328462),(232,100617327632498),(233,69520023853918001791131695),(236,819734303528837174),(238,1040432131384459310),(240,1053955567737233451),(244,11878760480),(245,31133049858792294369845286),(247,132506251829294),(259,11437526309087280939033),(260,175925417476121),(266,1121528813870022824),(272,8486322025807008301102),(274,111225640025576760706310201),(279,3355787290),(289,1441218405239021600),(290,175925887369248),(291,1121528812796452979),(292,8892339533966435794977),(294,299616250256883512223556026400),(296,569518312461471699435135221875),(297,9187564045424532250829),(300,12282208401),(301,175929980854297),(306,10469441568),(307,1040451924674601102),(308,13892821131),(310,136904297619511),(311,10335952942),(312,8080642278821190549639),(315,4132543606550396543020),(316,14631010331),(317,61484056204830836598152633370943086636),(318,3758489632),(320,15101190286),(322,1085496167889576137),(323,9150512885652033036366),(328,91282422794593885030801455),(334,15034073232),(335,4026875930),(336,15772278923),(338,1925234),(339,1121528812863414441),(340,199018786078797),(341,9150670556728431075470),(344,136351656902713),(345,1121528813869735982),(351,981897978934050843),(352,100063678693408),(356,14698029195),(357,1441214007192518703),(366,846820507706404471567714803734),(368,136905640812658),(373,4243215057748501389391),(374,120410819158130),(375,14698537099),(376,14697979950),(377,886401642377635721902182555727),(378,75264524655616365983866994),(380,74962293200719308108980422),(381,896304860460459356844118745128),(382,113652751966364216383176756),(383,132501419991086),(387,16106528815),(388,1085495068377948360),(389,981870490875019297),(391,1121528814138876129),(393,4026941466),(395,1540279456911474710),(397,15705333875),(398,517963990832963606),(401,1414189110893363245),(404,16643465271),(407,57491565274013368737156950738342133766),(409,15201202550773226143769),(412,1080949679992537120),(415,10537230382),(416,11806956639300933353504),(418,8486488680436113793171),(419,136903762043084),(420,896304860460459356844454248480),(424,91282533465963706724917262),(425,26391433527334),(427,136904298930380),(428,123709622419609),(431,6107250717),(433,136903761952921),(435,8486326530504804843567),(436,91282533141757310112301070),(437,16443531378),(438,1558295504352788506),(440,1117015862554853409),(441,968387731620249734),(445,1747449987975569480),(446,1585320401323098144),(448,3431499767861029175324),(449,1085458779393343534),(450,15705169966),(453,15101288601),(455,981870487184031777),(456,1693419988130136120),(457,12618117929805699014681),(459,8265105228602035347534),(462,94909310897845370985267247),(463,75264524642109967228846195),(464,111225640025576760706195488),(466,8855139800493459374112),(468,15705260147),(469,136905641074802),(471,6937198172229634782358807857717270),(480,53332488683552),(481,70730646652354481600380956),(482,1062978720112394410),(483,30790016974870),(490,58830449360938),(492,420),(494,14429511726),(495,15100780568),(497,3154354193),(500,108203325485551235583762470),(505,544983387359035417),(507,132506856513737),(510,1794162),(512,74962293200719305290121384),(513,424),(515,101167351881842),(516,123155772538913),(517,78072506712111),(520,16175079473),(526,136905372786797),(528,4464621029226963460152),(529,9187564043225978830963),(531,8634085085592380891150),(532,1121528812594921645),(533,12282208403),(536,9187564044321865908271),(537,127005875036275),(543,69823804974949733793423406),(544,132505044328562),(546,70730646931578211273465906),(548,824250001341431923),(549,416),(550,69519986811792373293408303),(551,15201202550773159034905),(553,15033565217),(554,175925618778137),(557,833263249386504239),(558,517972787932479526),(559,824241199207882778),(560,1040432681274531983),(561,58827899027503),(565,828762947287335026),(566,66527433523256),(567,30789479956497),(568,972895731307700371),(569,58827899002906),(571,129203757473838),(575,1121528813870317752),(577,100616455118963),(578,517964540790104090),(580,130872972157180921396854798),(582,6509953053),(584,13873068559294688067700),(585,126456119320623),(588,213856219643910),(589,175925618802717),(590,213308745809960),(592,12618090910408166268998),(593,224853617901608),(595,9187564043223428407342),(597,3547451),(600,3186967),(601,33853797224871843798065199),(603,3514653),(604,9799065646),(606,1008926173768187931),(607,3187043),(608,3186983),(610,1085468126920122414),(611,828762946549137454),(612,62126433886240),(613,1630427866859126826),(614,10067517486),(615,3547439),(616,1058472919313989746),(617,118209782169742),(618,3318091),(619,1008885487811043375),(620,846820508149126327687409426454),(621,463919145969901590),(622,3547447),(624,1053933582672838702),(625,15503843463),(626,1044962122311065646),(627,136355079839911),(629,12987052816778924843040),(630,69521130482871455388450832),(631,96768432914478),(632,3547457),(633,10268762158),(634,69823509831548701609443443),(635,120406926311558),(637,136354475982937),(638,3221487645),(641,828762948562632750),(642,13893034119),(643,8486331036855090610223),(644,8486331036855090683951),(645,3383639),(646,1540340479873966102),(647,132503232192558),(648,3514711),(650,1035925232282550319),(651,16175079600),(652,3514715),(653,1117005966950203505),(656,3514721),(659,1058459724167700526),(662,3449191),(664,100615851229329),(666,58827227914266),(667,3416427),(668,3481963),(670,65894057930196371574030368),(672,1080943079433035808),(674,3481969),(675,8486322022506594091054),(677,3449203),(680,12765664862997775466522),(682,123155772473377),(683,8523220003258792730739),(684,13892763787),(685,103367400792108542871592982),(686,11806925099258993901600),(687,4026990624),(690,62126165450784),(691,4026925088),(693,10067435566),(694,8264825971336050040848),(696,3758358557),(697,432),(699,100616455217266),(704,704545),(708,1008920126051999777),(716,74961038475281891693281312),(729,12282159242),(730,101167352037514),(731,131951059410991),(732,1486237360290619402),(735,9150593984536427307062),(742,517972784711065626),(752,8892393559566422835232),(753,8486466127797655748697),(754,1116978479695863836),(759,428),(761,4464621025927757226016),(771,1695883),(780,1013429776818602129),(784,119857237680263),(786,945838393240854617),(790,1121528813870309583),(791,3481959),(792,1360130521329647633),(795,13893189703),(796,824243954093621272),(797,127008023109834),(798,12415631392),(800,11142297321521979711530),(802,1441214007192444960),(803,131951865233469),(805,1121528813870399654),(806,1360145914559586318),(808,1121528814071767261),(809,109962371203209),(811,1121523864993988761),(812,15101141145),(813,16711950489),(814,10403012669),(818,3481903),(819,1121528814138663081),(821,1950141109204549679),(822,1121528812863561843),(827,10201538617),(830,14698111110),(831,1013426478284079302),(832,8486484121853924925523),(834,1278013),(835,126454307012669),(836,13208413754460270542886),(838,1396163716931960851),(840,11142315362309238030383),(841,15101132957),(842,7583539217),(843,12349530259),(844,2029371555880986820614),(847,14698127495),(848,16175169585),(851,136349642858551),(855,1035945575932575944),(862,1035947225669755014),(863,13355929156955451023407),(866,136905372786737),(872,121510599155912),(873,10537255051),(875,132506856521949),(878,123709890977992),(879,14161199251),(881,12282282131),(882,15101255837),(883,100615380738099),(887,16711950551),(888,10335953035),(895,1040432681274458250),(896,1843413),(898,1035947771532460059),(899,916185041101089603360561643547),(900,136905372786864),(902,1040449725517127830),(903,1085494518957400233),(907,13624287371),(911,15100256345),(913,13208413754460270772294),(915,13893189777),(918,1058472370632253645),(919,1843289),(923,1035945575932559499),(930,1261591),(932,113811735650449),(940,101167351947411),(955,1035947225669820618),(956,132506856521931),(961,101167351930931),(963,13893157009),(966,14698340499),(967,12282110087),(969,10268844167),(970,86321931640974),(973,15100780697),(976,12282175630),(977,1121523862846480534),(978,10537361542),(981,200118633340972),(988,12282183833),(989,8486470663288824971398),(995,85768417288283),(997,9150593952648576835612),(998,9150566928848098377817),(1001,9150512881256066572303),(1006,121510666248348),(1007,123159933321309),(1008,123709689503900),(1011,13577348635934797389872),(1015,1630362445917470767),(1016,1837532977048485940),(1017,579425459774628592790361669766),(1022,15101288605),(1026,13825605729),(1029,13208337187767973437478),(1030,126457662332999),(1034,136354877808745),(1036,1121530463808970936),(1039,127005942538378),(1040,100615649910926),(1046,4169342504813331906609),(1049,1396179110161997846),(1057,10537279627),(1061,16711950555),(1062,16711950493),(1063,7504788693721075031186426613301288),(1065,85221950218374),(1066,100615851221126),(1068,13825351777),(1076,13872496536165609562167),(1077,86321730297995),(1081,222657211752454),(1083,98967926169768),(1085,1117021358501781547),(1086,91282533384915406173888526),(1087,9664602191),(1088,16107815056),(1089,136349643186265),(1091,9664602209),(1093,15703859243),(1094,1117016417008943256),(1099,1035907086716551247),(1100,1053921485226065999),(1101,1053955572166959210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399985,get4 s2399985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4c30e88150355 0x17cc2f440918c2e 0x157c3428601006a 0x2b630b83290c3a) (w 0x2c630b83290ac9 0xcc07b40ad815a 0xca4019c0a101f2 0x2c056857309ba)) (q (w 0xce005803281db 0x185c30e84210c15 0x2b42c086010652 0x1874167807681e7) (w 0x3b407983c90b02 0x2b4009800b01d6 0x26a03bc6010c2e 0xeac1c4835b05da))) (q (q (w 0x216400583848137 0x182a056c6010c2e 0x185c0d286110d22 0x2c0568573099e) (w 0xb443985b881db 0x79c1de822f081e 0x61426a84bf0232 0x222c3268109093a)) (q (w 0x8cc11a81ff0c22 0x15942678537059e 0x4c2b9844b0992 0x69407683c90016) (w 0xb63008617015a 0x40400d808d0b5d 0x99a056c601020a 0x354064409b8136)))) (q (q (q (w 0xac4358001013e 0x26c2fb805b0012 0x216402487950576 0xd4434881190c16) (w 0xc1c22985af030a 0x133c075815d0c2e 0x4c03b80ad0ae6 0x6c08081070016)) (q (w 0xb6300802d020a 0x81c1c984c100d1 0x3bc2ce85e9093a 0x185c046861d006a) (w 0x144411982350d0a 0x17bc2af84e909ba 0x2441e481510ae6 0x213405240358652))) (q (q (w 0xb402dc65b0b3a 0x1a60588035806a 0xd4034802f0059 0x3fc2d440358c2e) (w 0x137402140698afe 0x30a021c00b0ae6 0xca40218077811a 0x40c2ce4091806a)) (q (w 0x244021809b8b0a 0x10a048c0350652 0x10e048802d04da 0x10c03b884d0291) (w 0xd601a8091005a 0x12641e38081045d 0xef41ea80310d32 0x454251849d0a56))))) (q (q (q (q (w 0x1a443268185001a 0x184411982351116 0x13a400981a50596 0x2c2b984cf02a2) (w 0xca430b8013806a 0xb413680128063 0x1e1a009c6170062 0x6602f843b0032)) (q (w 0xb60ab819f0c81 0x9ea018c6c504f9 0x12ac1dc82fb0646 0x112c29b852d0ae6) (w 0x7fc1ec854b038e 0x9342cc85dc806b 0x7434286010c3a 0x18440118013085e))) (q (q (w 0x2c2b984dd099e 0xd601a860a8087 0x112c29b834901ad 0x10bc3088035806a) (w 0x10c232800b0026 0x15cc26784dd008a 0x8c03e80438016 0x3ac2b984cf09ba)) (q (w 0xd2011c00b0086 0xfcc2f4403588ca 0x1a1430e83df0dca 0x184401a81c7003a) (w 0x4c011800b085e 0x8e03b809a803b 0x7600e807b00ba 0x15cc26e84cf0089)))) (q (q (q (w 0x10a200ec01d0016 0x52c1104035829e 0x13c1e040438336 0x234441849108da) (w 0x90c11a86850466 0x1804305861d0406 0x5442a984e903ca 0x9f40ce8042808b)) (q (w 0x10e009804503ca 0x9e42b380e70781 0x23434285af0f8e 0x17dc02182010b3a) (w 0xff40a884b50c02 0x4c0388043803a 0xff2021c04300b6 0x14ec3d5401d803a))) (q (q (w 0x177434686bf009a 0x16bc08e80190bd2 0x161400e85f706be 0xb40c5819d0346) (w 0x222c30586910236 0x1374267842f0c22 0x2c22585370ae6 0xdc200cc0130086)) (q (w 0xcc10186a705fe 0x8b40a98546803b 0x8ec06884e10042 0x28401980f701f2) (w 0x15cc25584dd03ca 0x7aa010c0190016 0x1a4408d823d047e 0x84016c5810c16)))))) (q (q (q (q (q (w 0x2c2b984cf01d6 0x7bc01140218032 0x4c00c80210067 0x133c01686108043) (w 0x8400c800b0ae6 0x220c13b846c8033 0x8d43428233011a 0x187410182430582)) (q (w 0xf2421781e50c02 0x4c0a884e90032 0xb634986848043 0x544274861d0486) (w 0x4c010800b07ee 0x1d1441940218032 0x1734068861d0406 0x2c308857309ba))) (q (q (w 0x9dc17e40438042 0x8cc0d084a30a9e 0x80c12182c1046a 0xf24009842f03ca) (w 0x5442a984e90032 0x8601080430c3a 0x1374019801d0025 0x7600980210ae6)) (q (w 0x454236814106a5 0x92c3f84033840a 0x7040cf84b30946 0x1162021c46302e2) (w 0x14cc2a783f10496 0x10c11a82330946 0x13ec43483910066 0x80c0a885530c02)))) (q (q (q (w 0x10bc10180a302ba 0x5400980190792 0x2c075801d0b02 0x5c200ec61d0042) (w 0x741fb8411005a 0x4c00c82030016 0x10743f7401d8c3a 0x6401880128043)) (q (w 0xa64162402d803a 0x195c1b1839f0752 0x11fc384859d031e 0x79406b81fb0402) (w 0xc6c32583f50792 0x7400c80130016 0x143c384403180fa 0xb40fd881905c2))) (q (q (w 0xc400c8013003a 0x155419f82488063 0x6401882b300ce 0x2062018c01d0026) (w 0xc6c01681fb06d6 0x6400980310286 0xb6005801d03ca 0x3ac22585370041)) (q (w 0xc40a183b7005a 0x64005801303ca 0x19441d84021803a 0x2c00e8021005b) (w 0x165a005c0130032 0x172a009c57f0206 0x1b407c40198016 0x154200ec0190a4e))))) (q (q (q (q (w 0x152c2f785190e0e 0xb94225853707b2 0x7600e83848043 0x91c1a3847104a9) (w 0xd9c04981448063 0xd9a019c0bf09a6 0x1132021c0b503a2 0x742d980f90926)) (q (w 0x11615282a10032 0x150c30683a10c05 0x19dc2b2404d82a2 0x16e0898482809f) (w 0xd9c06881bf0a69 0x17c0e7406d81f6 0x13430740718092 0x2bc0278616809b))) (q (q (w 0x74022804d00da 0x133c038861d0032 0x74022804d0ae6 0x1c9a026c0190a0a) (w 0x4c004804f8e2e 0x4e07c87a1016a 0x1a4036c42b0011 0x4e009805f00ca)) (q (w 0x19c00488430b49 0x1ee3d280f680ef 0x1ec0a4804f0b65 0x6402680f90f42) (w 0x15cc267801300e2 0x740228019009a 0xdf2022c0190a0a 0x126c1bf80d301ce)))) (q (q (q (w 0x148425b8237091a 0x1360a884e90bde 0x104300404f8b5a 0x6203dc2810032) (w 0x2d4244407d8082 0x2462bd80090346 0x1f4048806d02e9 0x1ec024805f00ca)) (q (w 0x7400c80450ae6 0x1ec155804480f7 0x24626b842680fb 0x84412d846f0add) (w 0x61a049c15109d2 0x28643d85830346 0xecc17c834f0d79 0x1b404983690716))) (q (q (w 0x17c03280910142 0x133c020807d0092 0x1ec00c80450ae6 0x5bc1b9407b803a) (w 0x64282807a80fb 0x2405a858880f7 0xd6404d40938a0a 0xa041d9872d00be)) (q (w 0x172c00a82a10126 0x1b42051c00b00f6 0xecc1d88777050a 0x172c05186070126) (w 0x2c022807b002a 0x3a41578172808b 0x14fc1dd844308ce 0x49425182230a56))))))) (q (q (q (q (q (q (w 0x83c2a184cf0a96 0x15cc1ec8233046a 0x694264856502a2 0x133c119813c80f7) (w 0x6942b984c90aca 0xa4414484ca8127 0x28e0ae826b0c76 0x13d2052c1970b35)) (q (w 0x11405f870d0dbe 0xa8403640b1890e 0xaec2fb80110fbe 0x121c21984050792) (w 0x11401e80b10bd2 0xa9430e86010032 0x2c60d185848023 0x2084024805f0912))) (q (q (w 0x24061c0b501be 0x114219801d0ae6 0xea2064c2ef0032 0x3261fe80c90022) (w 0x1564163809f0a19 0x28c2f4806d00ca 0x133c29b87df09c6 0x15cc22580510a22)) (q (w 0x7401e86110bde 0x32400c80450022 0x13f2008c6010c3a 0x1ec30b403d8822) (w 0x10141e4801d0016 0x85c43b4051808a 0x2ac40f8517016e 0x18dc250406d8542)))) (q (q (q (w 0x178428584150bee 0x1674108833d089e 0xa842f4800900da 0x10cc02884870166) (w 0xa9402280190022 0x18440ae809280a3 0xf2400e800b0c2e 0x159a051c04500a2)) (q (w 0x1a4c055c6850822 0x11402880a307ee 0x22008c61d0022 0x1414028c42b04d2) (w 0x15543a484088147 0x1d62028c50500a2 0x5c401c80e303f6 0x16740d287b90f42))) (q (q (w 0x16bc00e80fd0c2e 0x172c0518685090e 0x116a059c00b0022 0x2440f806d021e) (w 0xa0428b82a100be 0x144282801d0166 0x114008800b0b96 0x4c038840a80db)) (q (w 0x14142b984cf0d0a 0x172c051806d003a 0x15da051c0110016 0x1b7400484e70752) (w 0x1c04032867f0612 0xecc14083f70762 0x1414028806d0146 0x2c02280110b96))))) (q (q (q (q (w 0x1163bc82c48023 0x1b60b6866d018d 0x19143428855110d 0x54427485050c2e) (w 0x28e00c8601003a 0x199c21c81bb0789 0x17c018829b084a 0x18b405f8033028a)) (q (w 0x441528505003a 0x13421585ae8063 0xa8428285f70012 0xce3008019090e) (w 0xea417785050011 0x15cc06180190066 0xcc00c83a9003a 0x1f6282807c80bf))) (q (q (w 0x110403e87370011 0x28c00c850500be 0x64282801d0086 0x194022404380be) (w 0x6401985050012 0x44051804307ea 0x101c10c8214808b 0xff417a8043008a)) (q (w 0x4400c80a300be 0xbc30b40338066 0x10e0088033003a 0xa9c09b863d0b69) (w 0xc4342825306ae 0x1414426801d0542 0xcc02180110032 0x10c008806d0752)))) (q (q (q (w 0xf42cf40318066 0xcc008884d0016 0x11d42da403d8086 0x1543bc83ad0a2a) (w 0x1f435787370fe6 0x141415283fd0882 0x740218031007a 0xb2018c0110066)) (q (w 0x440188033061e 0x196c0a4402d8086 0x121c018c84d0c32 0xac004403380a2) (w 0x18e400681030002 0x8f411b81c90c9a 0x344239853500e6 0x1c407c80f7016a))) (q (q (w 0x15cc267801302ba 0x172c01985050576 0x74008802d0016 0x41fe80308003) (w 0x4400585cb00a2 0x19443f94001805a 0x212c1d983b106ba 0x1414028800100c2)) (q (w 0x4401680150b96 0x2ec22440018016 0x1612002c005025a 0x3616880af099a) (w 0x72a008c00110b1 0x4e05f83450cfa 0x94200ec0af0999 0x2fc224812f0026)))))) (q (q (q (q (q (w 0x185a009c0010182 0x782008c6010022 0x42ee402b8002 0xc622680f8805b) (w 0x3c2019c4b900ad 0x89413e403d81c2 0xd1400940438ace 0xbcc2ee40458002)) (q (w 0x184430e84030c5e 0x17a400084870c16 0x15ba022c019008a 0x167413e8455035a) (w 0x25421581fb0f72 0x1eec2668251012e 0x13c400c80c1017e 0x14600080450ae6))) (q (q (w 0x10e20185450085 0xcbc23b807f0011 0xbac344800f0226 0x15d42bc825d0ab6) (w 0x10140d88043035a 0x18bc2f785190a22 0x98404c400f8806 0xaa40bc82db0526)) (q (w 0x1f9c2b380210e46 0x6b40d483b907d2 0x2c2ba85d50b9e 0x14e42a2844b0002) (w 0x100c317857309e2 0x8417988988043 0x100c3178001001e 0x3e26680010a36)))) (q (q (q (w 0x844343808d0b29 0x15f40d6827d0ace 0x3e266800f0c12 0x862e7828705b9) (w 0x9741d785e309b1 0x27c05780870042 0x144402885e9001e 0x6400080450bde)) (q (w 0x2d427b400f8c2e 0x10e266826f0176 0x1a142b381ad0b09 0x6402187fd008b) (w 0x1a1c2b340438022 0xc0044051835a 0x133413780bb016a 0x10ac19f80088007))) (q (q (w 0x15d406780a880ab 0x117c24d40578002 0x15e42b7823701a6 0x54427482d300bf) (w 0x1a542bc406180ae 0x18404f855b0b46 0x17a4002805500ae 0x144400c80030dde)) (q (w 0x10c008800f0bde 0x1334028805e80c3 0x171400980bf0856 0x1462b984f10016) (w 0xcec2b3828b1059 0xc5c1b682090662 0x27c06885950d0e 0x1334137801d109a))))) (q (q (q (q (w 0x42e9800b0b8a 0x1464288857309e2 0x17a434088970bde 0x17b400085d300a2) (w 0x3c008804300c2 0x10e1fe800f8c2e 0x24028c0bb0ad5 0x13ba030c42b067e)) (q (w 0xfc3428245033a 0x9bc02e80b501c6 0x1842b984f1099a 0x640218061008a) (w 0xc4c0ac808880cb 0x34c1af820b06da 0x1834122813f051a 0xce42eb85f10c2a))) (q (q (w 0x18403286470b56 0x14642b984f10016 0x6400082a50bde 0x42032c00f0086) (w 0x194c03c406d909a 0xdc01f87e100ea 0x76031826f003a 0x131c00e80450c2d)) (q (w 0x157c0ce81fb080e 0x4403686850ace 0x19400c8043001e 0xb243c78008801f) (w 0x8dc2f2401d8f1a 0x185201fc4c90aca 0x210c3d0803f074a 0x1e3c249800900a6)))) (q (q (q (w 0x1122021c00f0032 0x2e40668251004a 0x2202012c001017e 0xb4c02b40458002) (w 0x10c02240578ade 0x14c0ce81468087 0x191c00485670de2 0x21343c78493005e)) (q (w 0x10c00c800f0022 0x8dc4268056808b 0x10c02285410022 0xd02007c617001e) (w 0x184342815109d2 0x10e30b8019001e 0x1163dc84610f41 0x75c03d80a5109d))) (q (q (w 0x8d41ec854b0aca 0x1324049822302ba 0xa9443f887c80af 0x1bfc36988430092) (w 0x11401f842b00ae 0x159420181fb0cca 0x3c00083c90016 0x185c02181a50032)) (q (w 0x3c0178010801f 0x172a007c6170086 0x1d2001c00b0006 0x6fc28481f3002e) (w 0x1974165831303f6 0xdc068815109d2 0x124c00480530de2 0xc00585cb0f1e)))))))) (q (q (q (q (q (q (q (w 0x5e00780230023 0xe40c0805b00dd 0x43dc87a10092 0x199404d800b0b96) (w 0x5c008800f0806 0x19ac44d4023854a 0x172c2b9809b015e 0x16dc00780010016)) (q (w 0x4600880170046 0x1742d9847709c1 0x5e266826f025e 0xb2c2ce81fb0089) (w 0x13a42d7868501fa 0x5c3c7885502a2 0x2c00785cb0022 0x7ec3428170802f))) (q (q (w 0x2bc0194023808a 0x4bc03086e30292 0x6fc29a8610805f 0x4cc00f81f909a2) (w 0x34401c806f0866 0x405787b90f42 0x2c2e58011005e 0x3a008c017001e)) (q (w 0x185c00880170136 0x1e8434b8852801f 0x1da008c21b0f72 0x3942158017820a) (w 0x1e3c008801b0812 0x11ac40f844c803f 0x86c05787a1098e 0x19c21587b901b6)))) (q (q (q (w 0x2c2e5801f0aaa 0xc7438f8484803f 0x3e4068809f0616 0xce00480530de2) (w 0x1bc401b87e10051 0x212c34b800900a6 0xa63c78011109a 0x43418d81650221)) (q (w 0x6427284a7025e 0x9ba01bc00f07ea 0x58c200403f8f4a 0x400581768087) (w 0x15e000829c808b 0x15a02dc0011009 0xf404140038006 0x16a2032c0af0f26))) (q (q (w 0x1682036c57f07c6 0x8a2038c57507c6 0x15bc11b849b0dce 0x1b40ae80710c62) (w 0x12ac267815109d2 0x282039c0010ae6 0x10203ac0010fa6 0x1de00c80418f1e)) (q (w 0x2bc215844d0f41 0x180403b805680f3 0x167c158857080ef 0x1641c1803f025e) (w 0x2c02e82ff017a 0x1b8c009407b801e 0x121c03ec31b087e 0x403d8045025e))))) (q (q (q (q (w 0x34c0da407b80ee 0x167c1a1823706fe 0x170c2e485c10b16 0x16401f8383025e) (w 0x2c02e82ff017a 0x104c21e403f801e 0x143c26283f90e1e 0x2405a81dd0222)) (q (w 0x10cc007816508ee 0x114097807d025e 0x1dc000807b007e 0x2bc01e881e807f) (w 0x157c0fd82110b3a 0x1663c68008808b 0x187201ec0af007a 0x10cc42a8685008a))) (q (q (w 0x180402d80770032 0x154404080a6808b 0x97c15e83330962 0x13ac250831d06f6) (w 0x144400785e90b7e 0x147c16685ef0a32 0x42de85c302a2 0x76202dc00b0b92)) (q (w 0x1342cf805b023a 0x2c2e185bd0b82 0xa7a02dc0450002 0x401582bf019e) (w 0x7ec312809c8057 0x38c40f819d012a 0x3d402480530912 0x15cc00780af01f2)))) (q (q (q (w 0x1f3402687ca8093 0x1644026858680bb 0x3c024805d0666 0x10cc42a803f02a2) (w 0xfe022805b00ee 0x215401f804f0be9 0x1dc022805b0866 0x17a01fc0570c02)) (q (w 0x13a402e80af05a2 0x429e807102a2 0xadc3508566808b 0x96438083950d0a) (w 0x3c2e583b1003a 0x2aa024c03f0016 0x3c01f801900c2 0x11c10883de809f))) (q (q (w 0x13c01f8049008f 0x1a140588566807f 0xfe0278049007e 0x18c42bc835f0add) (w 0x1872024c573099e 0x1842e5403f807e 0xbc402c404f8016 0x84c065405980a2)) (q (w 0x38c08880270116 0x145c031814f036e 0x2bc3dc86590f42 0x16405681ef0292) (w 0x172c0078051009e 0x6a013c00b007e 0x1a7c06e87b9002e 0x1e42e5401781ca)))))) (q (q (q (q (q (w 0x14c4033401b8016 0x172c2ab8008809f 0x1ee406d801b0016 0x9c215804f015e) (w 0x6e005803f0b96 0x21c26c825d0bc5 0x27c01840218042 0x16042f785110042)) (q (w 0x1e6c000842b002a 0xfc2e5801b0ffa 0x26a010c0270016 0x1e6c010843310aa) (w 0x2c01f85cb0036 0x40c29885828043 0x6c3cd80210b36 0x2c01f85cb0856))) (q (q (w 0x1804242838e8037 0x1e3c2c0803d0fbe 0x10243dc80d10aaa 0x6c01f800b0b96) (w 0xde424285f68043 0xe2c3dc80d10762 0x2c01f85cb0b02 0xb2400440278042)) (q (w 0x5444687e10f1a 0x9c0a4800b0b96 0x9e010801b007e 0x188401ec38b0291) (w 0x172c05d878f01ea 0x84013804f8016 0x76200dc03f0036 0x42de87a504de)))) (q (q (q (w 0xcdc0be40218016 0x41ee869f0bd2 0x8400584f30b16 0x8601b800b0b86) (w 0x2134010800500a9 0xd408840058036 0x17bc28881928043 0x4ac3d18214804f)) (q (w 0x2fc0a2844907ea 0xe0201ac42b001e 0xc5c16c82ad05c6 0xe5c2ba83c105ba) (w 0x17a400085ef0a22 0xb442b684ec807f 0x3940048843007e 0x121c048403f8bd2))) (q (q (w 0x210c2b685eb0096 0x17e400484db0ab6 0x27c288803f0ba2 0x421581450bde) (w 0xc6a01fc0350bd2 0x2442180070242 0x7c0088035007e 0x10ac00d800f109a)) (q (w 0x1e00280010032 0x1c21980bb0061 0x1600280190856 0x180400c800d0059) (w 0x82003c01b0cb6 0x4c1a681cd08e2 0x6c00c810d001e 0x46425801a801b))))) (q (q (q (q (w 0x202c38240138006 0x44c1f381bf0626 0x7ec281843b03ea 0x1a142b3855f033a) (w 0x17a400780050032 0xc00684030c5e 0x16a2010c013005a 0x1cbc26c40318692)) (q (w 0xb40098021013e 0x342f485ef0a22 0x7bc0a4400d8006 0x3c001800d0027) (w 0x6c01b8007000a 0x168402685ce8007 0x74a003c0010ba2 0xa9c23d850703be))) (q (q (w 0xf040bd400d801e 0x7ec003800d0656 0x1a1401285e90abe 0x1122010c4870fbe) (w 0x2e4226814504e2 0x40018019017e 0x126c01885a6805b 0x100c29c815109d2)) (q (w 0x27c26d860a8063 0x117201ac1fb03ee 0xde3058611101a 0xfe2d3825d0785) (w 0x177401a8113006d 0x157c0fd800d0656 0x401685e90d0a 0x1400180190042)))) (q (q (q (w 0x27c013402d8036 0x400681f70656 0x10bc0fd8030806b 0xe72018c465001e) (w 0x27c11b81f5037e 0xcac0898027007e 0x15cc255800d006a 0x17a400380310002)) (q (w 0x14010802d004a 0x1e00c801b0006 0x109421c40118022 0x10c43c780728043) (w 0x84222845108f2 0x9c04f81f5037e 0x3401a832b06ae 0x159c2af819d03f6))) (q (q (w 0x4401285e90d0a 0x40018005001e 0x1e00380190036 0x124c02780330291) (w 0x160400f865b1096 0x1400d8019000e 0x7a438440038006 0x14001800f0d0a)) (q (w 0x1f7418440078036 0x7c1d8884b0846 0x1400183f5000e 0xff4001c00f0036) (w 0x640208804800b 0x96402b40078002 0x1e0c2c9400d8032 0x8dc12d81fb0626))))))) (q (q (q (q (q (w 0x342d2855d097a 0x54427480070bfe 0x1d2003c0050032 0x133c0308259008e) (w 0x1c008c2a50ae6 0x10a00dc0190006 0x140c20384c7024e 0x159c2af819d03f6)) (q (w 0x6c00782a50d0a 0x12200fc0030032 0x86015806d02ba 0x1f7402987a106c9) (w 0x124c1d987010012 0x843c783b100d6 0x4002801b003e 0xc00c8007054a))) (q (q (w 0x1c001808e800f 0x6e0068019001e 0xf0402987a100b9 0x101c37f8601008a) (w 0x1f7c342855f03f6 0x640038003001a 0x62003c01b000a 0x2ac00180070022)) (q (w 0x5a003c00f000e 0x1c00585cb0f1a 0x155403284088023 0x2c00385cb0022) (w 0x1ff400e803c8023 0x2c00385cb0022 0x1a1423980ea8023 0x10243dc80d1054a)))) (q (q (q (w 0x172c00180ad001a 0x26a00bc00b000e 0x172c00b879b04b2 0x3e200dc00b000e) (w 0x177405780c502d6 0xbc0a480d900d2 0x442c0800103de 0x1c2e58017054a)) (q (w 0x6c00780030016 0x6740118492803b 0xadc01c84390012 0xe5405787b901f2) (w 0x541d88701111a 0x2c2e5801d009e 0x44003801b0fc2 0x1ba003c00f002e))) (q (q (w 0x2bc3dc80f90072 0x14640e240098292 0x1f7c15280010bde 0x160018005001a) (w 0x360b1803b0221 0x992008c407098d 0x3400881fb109a 0xff400282a505ea)) (q (w 0x3c00380030032 0x86c002884d0026 0xff417a800d0022 0x64001800f054a) (w 0x574042400d800e 0x1b409f819f0956 0x462af85670ae6 0x157c00881fb0051))))) (q (w 0xecc23a86d68023 0x13c1d880090052 0xa94000800b0022 0x1a14001800d0032) (w 0x3c0038005109a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h32 h40 h55 h59 h61 h62 h79 h80 h95 h96 h111 h119 h123 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have good : Claims4 f s2399985 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1400 32),(R Z2697 u114 114),(R (R Z4140 u62 62) u126 126)⟩,⟨(R u1 Z417 1),(R u98 Z1827 98),(R Z3123 u128 128),(R u1 Z417 1)⟩,⟨(R u32 Z793 32),(R u34 Z2134 34),Z3665,(R u32 Z793 32)⟩,⟨Z1129,(R Z2354 u62 62),Z3914,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R Z1446 u96 96),(R (R Z2778 u50 50) u62 62),(R u65 Z128 65)⟩,⟨Z522,Z1894,Z3327,Z522⟩,⟨(R Z938 u17 17),(R (R Z2217 u111 111) u123 123),Z3762,(R Z938 u17 17)⟩,⟨(R u32 Z1187 32),(R u63 Z2399 63),Z3949,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R Z1628 u31 31) 32),(R (R Z2933 u59 59) u61 61),(R u65 Z238 65)⟩,⟨Z558,(R Z1984 u55 55),Z3495,Z558⟩,⟨(R u18 Z983 18),Z2241,Z3823,(R u18 Z983 18)⟩,⟨(R u29 Z1236 29),Z2525,Z4040,(R u29 Z1236 29)⟩⟩,⟨⟨Z336,Z1766,(R (R Z3016 u114 114) u126 126),Z336⟩,⟨(R u79 Z659 79),Z2065,Z3591,(R u79 Z659 79)⟩,⟨(R Z1046 u17 17),Z2268,Z3881,(R Z1046 u17 17)⟩,⟨(R u82 Z1328 82),(R Z2643 u119 119),Z4115,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1406 32),(R (R Z2721 u55 55) u61 61),Z4156⟩,⟨(R u1 Z426 1),Z1852,(R (R u125 (R Z3175 u93 93) 125) u126 126),(R u1 Z426 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z3686,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2362,Z3922,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2795,(R Z191 u66 66)⟩,⟨(R u79 Z539 79),(R u40 (R u34 Z1906 34) 40),Z3337,(R u79 Z539 79)⟩,⟨Z950,(R (R Z2222 u111 111) u123 123),Z3773,Z950⟩,⟨(R u32 Z1199 32),(R u40 Z2453 40),Z3956,(R u32 Z1199 32)⟩⟩,⟨⟨Z300,(R u34 Z1719 34),(R u125 Z2943 125),Z300⟩,⟨Z611,(R (R Z2010 u111 111) u119 119),Z3521,Z611⟩,⟨(R u82 Z1000 82),Z2253,Z3835,(R u82 Z1000 82)⟩,⟨(R u29 Z1254 29),Z2594,Z4048,(R u29 Z1254 29)⟩⟩,⟨⟨(R u79 Z343 79),Z1780,(R Z3092 u59 59),(R u79 Z343 79)⟩,⟨Z695,Z2080,Z3614,Z695⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2299 u61 61),Z3885,(R (R Z1070 u81 81) u93 93)⟩,⟨Z1344,Z2652,(R (R Z4123 u62 62) u126 126),Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1413 32),(R u125 Z2731 125),(R (R Z4161 u62 62) u126 126)⟩,⟨(R u65 Z447 65),Z1868,(R u63 Z3270 63),(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2161 98),Z3722,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,(R Z2378 u126 126),Z3930,Z1167⟩⟩,⟨⟨(R u1 Z207 1),Z1500,(R u40 Z2878 40),(R u1 Z207 1)⟩,⟨(R u79 Z545 79),(R u40 (R u34 Z1918 34) 40),Z3422,(R u79 Z545 79)⟩,⟨Z962,Z2227,Z3794,Z962⟩,⟨Z1211,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z4023,Z1211⟩⟩,⟨⟨(R Z322 u15 15),(R u98 Z1736 98),Z2965,(R Z322 u15 15)⟩,⟨Z618,(R u40 Z2020 40),Z3546,Z618⟩,⟨(R u82 Z1011 82),Z2257,Z3854,(R u82 Z1011 82)⟩,⟨Z1277,(R (R Z2616 u55 55) u59 59),Z4105,Z1277⟩⟩,⟨⟨Z353,Z1792,Z3111,Z353⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2103,Z3619,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u18 Z1081 18),(R u125 Z2310 125),Z3900,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2670 u50 50),Z4129,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1429,(R u125 Z2744 125),Z4165⟩,⟨Z469,Z1880,Z3317,Z469⟩,⟨Z934,(R Z2195 u59 59),Z3739,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2388 63),Z3936,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1617 32),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u65 Z231 65)⟩,⟨Z554,(R u98 Z1949 98),Z3488,Z554⟩,⟨(R Z967 u81 81),Z2231,Z3806,(R Z967 u81 81)⟩,⟨Z1218,Z2499,Z4032,Z1218⟩⟩,⟨⟨Z332,Z1751,(R (R Z2990 u50 50) u62 62),Z332⟩,⟨(R u79 Z645 79),(R u40 Z2029 40),Z3575,(R u79 Z645 79)⟩,⟨(R u29 Z1032 29),Z2262,Z3866,(R u29 Z1032 29)⟩,⟨(R u18 Z1302 18),Z2630,Z4111,(R u18 Z1302 18)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u40 (R u34 Z1800 34) 40),(R (R Z3119 u123 123) u128 128),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z2119 34),Z3635,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2329,Z3908,(R u18 Z1094 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2680,Z4135,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1401 32),(R Z2699 u114 114),Z4153⟩,⟨(R u1 Z421 1),(R u98 Z1828 98),(R u127 (R u125 Z3161 125) 127),(R u1 Z421 1)⟩,⟨(R u32 Z794 32),(R u98 Z2145 98),Z3668,(R u32 Z794 32)⟩,⟨Z1141,Z2356,Z3916,Z1141⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1452 29),(R (R Z2779 u50 50) u62 62),(R u65 Z129 65)⟩,⟨Z528,(R Z1900 u97 97),Z3328,Z528⟩,⟨(R Z940 u17 17),(R Z2218 u111 111),Z3763,(R Z940 u17 17)⟩,⟨(R u32 Z1190 32),Z2435,Z3951,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R Z1629 u31 31) 32),(R (R Z2934 u59 59) u61 61),(R u65 Z239 65)⟩,⟨Z562,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3496,Z562⟩,⟨(R u82 Z997 82),Z2242,Z3826,(R u82 Z997 82)⟩,⟨(R u29 Z1241 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4041,(R u29 Z1241 29)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1769 u33 33),(R (R Z3017 u114 114) u126 126),(R u79 Z340 79)⟩,⟨(R Z669 u93 93),Z2067,Z3595,(R Z669 u93 93)⟩,⟨Z1052,Z2269,Z3882,Z1052⟩,⟨(R u82 Z1329 82),(R Z2644 u123 123),Z4118,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1407 32),(R (R Z2722 u55 55) u61 61),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u65 Z437 65),Z1854,(R u63 Z3235 63),(R u65 Z437 65)⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z3716,(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2368,Z3923,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2804 u114 114) u126 126),Z194⟩,⟨Z541,(R u34 Z1911 34),Z3339,Z541⟩,⟨Z952,Z2223,Z3774,Z952⟩,⟨(R u32 Z1200 32),Z2458,Z3957,(R u32 Z1200 32)⟩⟩,⟨⟨Z310,(R u34 Z1720 34),(R u125 Z2957 125),Z310⟩,⟨(R Z612 u80 80),(R u40 Z2013 40),Z3536,(R Z612 u80 80)⟩,⟨(R u82 Z1007 82),Z2254,Z3837,(R u82 Z1007 82)⟩,⟨(R Z1259 u17 17),Z2604,(R (R Z4049 u62 62) u126 126),(R Z1259 u17 17)⟩⟩,⟨⟨(R u79 Z344 79),Z1789,(R Z3093 u59 59),(R u79 Z344 79)⟩,⟨Z704,Z2094,Z3616,Z704⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z2300 u61 61),Z3886,(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2655,Z4124,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1423,Z2733,Z4162⟩,⟨(R u65 Z449 65),Z1872,(R u63 (R u32 Z3271 32) 63),(R u65 Z449 65)⟩,⟨Z917,Z2166,Z3724,Z917⟩,⟨(R Z1176 u95 95),(R Z2379 u126 126),Z3931,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 (R u29 Z1501 29) 32),(R Z2881 u55 55),(R u1 Z211 1)⟩,⟨Z548,(R u98 Z1936 98),Z3439,Z548⟩,⟨Z963,Z2228,Z3800,Z963⟩,⟨Z1212,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4024,Z1212⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1739 98),Z2968,(R u79 Z328 79)⟩,⟨(R u29 Z628 29),(R u40 Z2021 40),Z3553,(R u29 Z628 29)⟩,⟨Z1023,Z2258,Z3858,Z1023⟩,⟨(R (R Z1286 u81 81) u93 93),(R (R Z2619 u55 55) u59 59),Z4108,(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨(R u40 Z360 40),(R Z1794 u97 97),Z3113,(R u40 Z360 40)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2106,Z3620,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u18 Z1083 18),(R u125 Z2321 125),Z3901,(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2673 u50 50),Z4130,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1430,(R Z2749 u119 119),(R (R Z4166 u62 62) u126 126)⟩,⟨Z498,Z1881,Z3318,Z498⟩,⟨Z935,(R Z2196 u59 59),Z3745,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2390 63),Z3938,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1618 32),(R (R (R Z2910 u104 104) u119 119) u128 128),(R u65 Z232 65)⟩,⟨(R u79 Z555 79),Z1958,Z3489,(R u79 Z555 79)⟩,⟨(R u18 Z971 18),Z2232,Z3810,(R u18 Z971 18)⟩,⟨(R Z1229 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4033 u62 62) u126 126),(R Z1229 u96 96)⟩⟩,⟨⟨Z333,Z1754,(R (R Z2991 u50 50) u62 62),Z333⟩,⟨(R u79 Z646 79),(R u40 Z2030 40),Z3577,(R u79 Z646 79)⟩,⟨(R u29 Z1037 29),Z2265,Z3868,(R u29 Z1037 29)⟩,⟨Z1311,Z2636,Z4112,Z1311⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),(R (R Z404 u80 80) u104 104)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z2125 34),Z3639,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2330,Z3909,(R u82 Z1103 82)⟩,⟨Z1394,Z2682,Z4136,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2700,Z4154⟩,⟨(R u1 Z423 1),(R u98 Z1839 98),(R u127 (R u125 Z3162 125) 127),(R u1 Z423 1)⟩,⟨(R u32 Z796 32),(R u98 Z2148 98),Z3670,(R u32 Z796 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2357,(R (R Z3917 u62 62) u126 126),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1455 29),Z2782,(R u65 Z130 65)⟩,⟨Z532,(R Z1903 u97 97),Z3333,Z532⟩,⟨(R Z941 u17 17),(R (R Z2219 u111 111) u123 123),Z3764,(R Z941 u17 17)⟩,⟨(R u32 Z1191 32),Z2448,Z3952,(R u32 Z1191 32)⟩⟩,⟨⟨Z289,(R u32 (R Z1630 u31 31) 32),(R (R Z2935 u59 59) u61 61),Z289⟩,⟨Z565,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3498,Z565⟩,⟨(R u82 Z998 82),Z2250,Z3829,(R u82 Z998 82)⟩,⟨(R u29 Z1247 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4044,(R u29 Z1247 29)⟩⟩,⟨⟨(R u79 Z341 79),Z1777,Z3071,(R u79 Z341 79)⟩,⟨Z671,Z2076,Z3596,Z671⟩,⟨Z1053,Z2273,Z3883,Z1053⟩,⟨Z1341,(R (R Z2646 u119 119) u123 123),Z4120,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1411 32),(R (R Z2724 u55 55) u61 61),Z4158⟩,⟨(R u65 Z443 65),Z1866,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),Z3718,(R u82 Z907 82)⟩,⟨Z1158,Z2370,Z3928,Z1158⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2805 u114 114) u126 126),(R u1 Z205 1)⟩,⟨(R u79 Z543 79),(R u40 (R u34 Z1916 34) 40),Z3341,(R u79 Z543 79)⟩,⟨Z960,Z2224,Z3787,Z960⟩,⟨(R u32 Z1202 32),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3959,(R u32 Z1202 32)⟩⟩,⟨⟨Z316,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2958,Z316⟩,⟨(R Z613 u80 80),(R u40 Z2016 40),Z3540,(R Z613 u80 80)⟩,⟨(R u82 Z1008 82),Z2255,Z3847,(R u82 Z1008 82)⟩,⟨Z1264,Z2610,Z4103,Z1264⟩⟩,⟨⟨(R u79 Z346 79),Z1790,(R Z3094 u59 59),(R u79 Z346 79)⟩,⟨(R Z723 u80 80),Z2096,Z3617,(R Z723 u80 80)⟩,⟨Z1076,(R Z2302 u61 61),Z3895,Z1076⟩,⟨(R (R Z1364 u31 31) u59 59),Z2656,Z4127,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,(R u125 Z2734 125),Z4163⟩,⟨(R u65 Z450 65),(R Z1874 u33 33),(R u63 (R u32 Z3273 32) 63),(R u65 Z450 65)⟩,⟨Z922,(R Z2191 u59 59),Z3733,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2380 u126 126),Z3934,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 (R u29 Z1502 29) 32),Z2898,(R u1 Z212 1)⟩,⟨(R u79 Z550 79),(R u98 Z1937 98),Z3451,(R u79 Z550 79)⟩,⟨(R Z964 u81 81),Z2229,Z3801,(R Z964 u81 81)⟩,⟨Z1214,(R (R (R Z2487 u80 80) u104 104) u128 128),Z4025,Z1214⟩⟩,⟨⟨Z329,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2969,Z329⟩,⟨(R u29 Z637 29),(R u40 Z2025 40),Z3564,(R u29 Z637 29)⟩,⟨(R u29 Z1025 29),Z2259,Z3860,(R u29 Z1025 29)⟩,⟨(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z4109,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1795 u97 97),Z3117,(R Z400 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z2112 u97 97),Z3632,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u125 Z2322 125),Z3906,(R u18 Z1087 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2678,Z4131,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1436,Z2753,(R (R Z4167 u62 62) u126 126)⟩,⟨(R Z510 u66 66),Z1892,Z3319,(R Z510 u66 66)⟩,⟨Z936,Z2200,Z3756,Z936⟩,⟨Z1182,(R u63 Z2394 63),(R (R Z3939 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1620 32),(R (R Z2911 u104 104) u128 128),(R u65 Z233 65)⟩,⟨(R u79 Z556 79),(R u40 Z1959 40),Z3491,(R u79 Z556 79)⟩,⟨(R u18 Z972 18),Z2233,Z3813,(R u18 Z972 18)⟩,⟨(R Z1234 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4038,(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1763,Z2994,(R u79 Z334 79)⟩,⟨(R u79 Z648 79),(R u40 Z2031 40),Z3579,(R u79 Z648 79)⟩,⟨(R u29 Z1038 29),Z2266,Z3875,(R u29 Z1038 29)⟩,⟨(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),(R (R Z4113 u62 62) u126 126),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u40 (R u34 Z1810 34) 40),(R Z3121 u123 123),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z789 32),(R u34 Z2131 34),Z3641,(R u32 Z789 32)⟩,⟨(R u82 Z1109 82),Z2331,Z3912,(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),Z2690,Z4138,(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1404,Z2719,Z4155⟩,⟨(R u1 Z424 1),(R u98 Z1840 98),(R u127 (R u125 Z3164 125) 127),(R u1 Z424 1)⟩,⟨(R u32 Z797 32),(R u98 Z2151 98),Z3684,(R u32 Z797 32)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2359,Z3918,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1464 29),Z2783,(R Z190 u66 66)⟩,⟨(R Z533 u15 15),Z1905,Z3335,(R Z533 u15 15)⟩,⟨Z948,(R (R Z2221 u111 111) u123 123),Z3765,Z948⟩,⟨(R u32 Z1197 32),(R u40 Z2450 40),Z3955,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 (R Z1631 u31 31) 32),(R (R Z2938 u59 59) u61 61),(R Z296 u66 66)⟩,⟨Z590,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3500,Z590⟩,⟨(R u82 Z999 82),Z2252,Z3830,(R u82 Z999 82)⟩,⟨(R u29 Z1248 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4046,(R u29 Z1248 29)⟩⟩,⟨⟨Z342,Z1778,Z3086,Z342⟩,⟨Z694,Z2077,Z3613,Z694⟩,⟨Z1065,(R Z2297 u61 61),Z3884,Z1065⟩,⟨Z1343,Z2647,Z4122,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1412 32),(R (R Z2726 u55 55) u61 61),Z4160⟩,⟨(R u65 Z446 65),Z1867,(R u63 Z3269 63),(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3721,(R u82 Z910 82)⟩,⟨Z1161,(R Z2376 u126 126),Z3929,Z1161⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2859,(R u1 Z206 1)⟩,⟨(R u79 Z544 79),(R u40 (R u34 Z1917 34) 40),Z3384,(R u79 Z544 79)⟩,⟨Z961,Z2226,Z3789,Z961⟩,⟨Z1205,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z3960 u62 62) u126 126),Z1205⟩⟩,⟨⟨Z319,(R u98 Z1735 98),(R Z2962 u123 123),Z319⟩,⟨(R Z616 u80 80),(R u40 Z2019 40),Z3543,(R Z616 u80 80)⟩,⟨(R u82 Z1009 82),Z2256,Z3849,(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2615 u55 55) u59 59),Z4104,Z1265⟩⟩,⟨⟨Z349,Z1791,(R Z3096 u59 59),Z349⟩,⟨(R u79 Z761 79),Z2102,Z3618,(R u79 Z761 79)⟩,⟨(R u18 Z1077 18),Z2309,Z3896,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2664,Z4128,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1428,(R u125 Z2735 125),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u65 Z452 65),(R Z1875 u33 33),(R u63 (R u32 Z3274 32) 63),(R u65 Z452 65)⟩,⟨Z926,(R Z2193 u59 59),Z3735,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2385 63),Z3935,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R u29 Z1503 29) 32),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u65 Z225 65)⟩,⟨(R u79 Z551 79),(R u98 Z1948 98),Z3456,(R u79 Z551 79)⟩,⟨(R Z966 u81 81),Z2230,Z3803,(R Z966 u81 81)⟩,⟨Z1215,Z2488,Z4030,Z1215⟩⟩,⟨⟨(R u79 Z331 79),Z1746,Z2981,(R u79 Z331 79)⟩,⟨(R u29 Z638 29),(R u40 Z2028 40),Z3572,(R u29 Z638 29)⟩,⟨Z1027,Z2261,Z3861,Z1027⟩,⟨(R u18 Z1299 18),Z2623,Z4110,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z1796 u97 97),(R (R Z3118 u123 123) u128 128),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2115 u97 97),Z3633,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1088 18),(R Z2324 u111 111),Z3907,(R u18 Z1088 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2679,(R (R Z4132 u62 62) u126 126),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1440,Z2756,(R u65 Z127 65)⟩,⟨Z512,Z1893,Z3325,Z512⟩,⟨Z937,Z2205,Z3758,Z937⟩,⟨(R u32 Z1184 32),(R u63 Z2396 63),Z3944,(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1623 32),Z2912,(R u65 Z237 65)⟩,⟨(R u79 Z557 79),(R u40 Z1962 40),Z3493,(R u79 Z557 79)⟩,⟨(R u18 Z981 18),Z2236,Z3817,(R u18 Z981 18)⟩,⟨Z1235,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4039,Z1235⟩⟩,⟨⟨(R u79 Z335 79),Z1764,Z2995,(R u79 Z335 79)⟩,⟨(R u79 Z657 79),Z2064,Z3589,(R u79 Z657 79)⟩,⟨(R u29 Z1043 29),Z2267,Z3880,(R u29 Z1043 29)⟩,⟨(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z4114,(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R u40 (R u34 Z1811 34) 40),(R (R Z3122 u123 123) u128 128),Z406⟩,⟨(R u32 Z791 32),(R u34 Z2132 34),Z3651,(R u32 Z791 32)⟩,⟨(R u82 Z1115 82),Z2333,Z3913,(R u82 Z1115 82)⟩,⟨(R u32 Z1399 32),Z2691,Z4139,(R u32 Z1399 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
