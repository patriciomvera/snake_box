import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146674501828646) (lf 136904835670185) (lf 100066027552796)) (node (lf 14161240211) (lf 1135011022429913244) (lf 66528306159701) (lf 136355548954736)) (node (lf 10335993998) (lf 43435743043599) (lf 3547567) (lf 10335993998)) (node (lf 15906218155) (lf 1794139) (lf 3342697) (lf 15906218155))) (node (node (lf 13355901063) (lf 3825655833) (lf 15772246187) (lf 128655075131446)) (node (lf 100615582834823) (lf 56630151012359) (lf 1135043461982617780) (lf 100615582834823)) (node (lf 10847144912192706764806) (lf 120410953392339) (lf 3408175) (lf 10847144912192706764806)) (node (lf 7583703057) (lf 139103053766869) (lf 3391859) (lf 7583703057))) (node (node (lf 11476885643) (lf 33539064487979) (lf 1135037413930401964) (lf 128656685744206)) (node (lf 50031738724379) (lf 14564270279) (lf 1121530463204868280) (lf 50031738724379)) (node (lf 11342766217) (lf 14564368595) (lf 3522875) (lf 11342766217)) (node (lf 32439284424723) (lf 63229100089443) (lf 3219847) (lf 32439284424723))) (node (node (lf 13892722831) (lf 4094124077) (lf 1990771) (lf 138553095848026)) (node (lf 120409073868939) (lf 129207314768011) (lf 1056893) (lf 120409073868939)) (node (lf 102815948431499) (lf 118211661586583) (lf 3473751) (lf 102815948431499)) (node (lf 1089973376486105234) (lf 15504007335) (lf 119856431841296) (lf 1089973376486105234)))) (node (node (node (lf 9799024774) (lf 101717107957927) (lf 1925227) (lf 119857237147676)) (node (lf 954862087250813074) (lf 1441222253529727024) (lf 13724936101522781667380) (lf 954862087250813074)) (node (lf 10470228112) (lf 113813078204559) (lf 3277083) (lf 10470228112)) (node (lf 8707709976289488486540) (lf 12765570287955624935450) (lf 3457387) (lf 8707709976289488486540))) (node (node (lf 110511187370119) (lf 8120639541) (lf 62129722712109) (lf 113262180548666)) (node (lf 118209782145171) (lf 127008023109831) (lf 13872528070710125199416) (lf 118209782145171)) (node (lf 100066833784966) (lf 120410953375891) (lf 3162419) (lf 100066833784966)) (node (lf 7583703057) (lf 139103053766813) (lf 3539315) (lf 7583703057))) (node (node (lf 95117487743115) (lf 1414162721943142426) (lf 1974479) (lf 138552290541646)) (node (lf 10537361555) (lf 15638012041) (lf 14020102025498287898684) (lf 10537361555)) (node (lf 15637815465) (lf 16443449557) (lf 3408193) (lf 15637815465)) (node (lf 11289920813158069854226) (lf 16242262243) (lf 3359103) (lf 11289920813158069854226))) (node (node (lf 1187857) (lf 68723570860061) (lf 1666395641519685682) (lf 1982578)) (node (lf 10478164998020038606868) (lf 1679437) (lf 3162371) (lf 10478164998020038606868)) (node (lf 128655344107691) (lf 118211594469526) (lf 3391835) (lf 128655344107691)) (node (lf 4094107701) (lf 66528037642343) (lf 131951059927056) (lf 4094107701)))) (node (node (node (lf 4764852231) (lf 828762948696850582) (lf 1630362445917274154) (lf 131951865233436)) (node (lf 47832446984211) (lf 178126521466952) (lf 136905641320629) (lf 47832446984211)) (node (lf 1482925) (lf 7583948873) (lf 3227941) (lf 1482925)) (node (lf 166029477363726) (lf 121510733373595) (lf 3244397) (lf 166029477363726))) (node (node (lf 2885804043) (lf 136901614297269) (lf 13429788193594314162220) (lf 128655343566906)) (node (lf 118209782145159) (lf 963883583378350214) (lf 136905641238713) (lf 118209782145159)) (node (lf 3288670247) (lf 981902380739747986) (lf 3424567) (lf 3288670247)) (node (lf 131953275011240) (lf 995415378645057692) (lf 3252619) (lf 131953275011240))) (node (node (lf 5301739535) (lf 102816351084699) (lf 131957100691662) (lf 128657222615126)) (node (lf 102814874558603) (lf 58829979639883) (lf 139104597410012) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 16443416725) (lf 3547567) (lf 8560118009301034123400)) (node (lf 133603213615283) (lf 1612345848116297798) (lf 3473791) (lf 133603213615283))) (node (node (lf 3422740499) (lf 95509714816837451367415836) (lf 133605898215603) (lf 131956831289446)) (node (lf 121508719730843) (lf 14832738507) (lf 3285391) (lf 121508719730843)) (node (lf 3288703019) (lf 119311441764505) (lf 3162467) (lf 3288703019)) (node (lf 12685058227) (lf 13282196222757367775272) (lf 100065759117336) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 15906726059) (lf 113261912113206)) (node (lf 118207768879251) (lf 14228750536) (lf 139104933028021) (lf 118207768879251)) (node (lf 6912548903) (lf 63227623530515) (lf 3162407) (lf 6912548903)) (node (lf 401453) (lf 120960977551514) (lf 3457393) (lf 401453))) (node (node (lf 11476770955) (lf 136901614280857) (lf 130307900154029) (lf 117661569302606)) (node (lf 14564139161) (lf 598087) (lf 136905574121656) (lf 14564139161)) (node (lf 7046832169) (lf 1744981) (lf 3391803) (lf 7046832169)) (node (lf 32439284441139) (lf 6376087639) (lf 3449251) (lf 32439284441139))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 16175177961) (lf 126458467762266)) (node (lf 12550627467) (lf 129207314784459) (lf 1056863) (lf 12550627467)) (node (lf 3959775243) (lf 12617996333166656798742) (lf 3342661) (lf 3959775243)) (node (lf 133603213598867) (lf 15638257891) (lf 100065222246416) (lf 133603213598867))) (node (node (lf 10403111059) (lf 139100906021037) (lf 1099011914909499570) (lf 131957099724906)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 3416479) (lf 8117414155484147122316)) (node (lf 7315365933) (lf 136903762026649) (lf 3506535) (lf 7315365933)) (node (lf 12685058197) (lf 136904835915945) (lf 128653061865496) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 1080992019110232232) (lf 102265050841116)) (node (lf 14161436819) (lf 1135011022429847708) (lf 66528306159669) (lf 138554572243056)) (node (lf 1286297) (lf 52232104534031) (lf 3383707) (lf 1286297)) (node (lf 12685025453) (lf 50033349713947) (lf 3359083) (lf 12685025453))) (node (node (lf 13356032135) (lf 8120639543) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 118209782161559) (lf 118211393167559) (lf 2039929) (lf 118209782161559)) (node (lf 100616656707719) (lf 133605092925651) (lf 3440943) (lf 100616656707719)) (node (lf 7583703085) (lf 121510733455517) (lf 3424627) (lf 7583703085))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 1135039063399170220) (lf 131955220676686)) (node (lf 50031738707987) (lf 15638012103) (lf 2072701) (lf 50031738707987)) (node (lf 15637749927) (lf 14832804051) (lf 3277117) (lf 15637749927)) (node (lf 63225878470707) (lf 194620672491619) (lf 3375485) (lf 63225878470707))) (node (node (lf 13892706443) (lf 4094124061) (lf 64329148424243) (lf 1884262)) (node (lf 8043618171440365453450) (lf 981897982156300426) (lf 8658034801) (lf 8043618171440365453450)) (node (lf 129205167038635) (lf 118761685926086) (lf 3490135) (lf 129205167038635)) (node (lf 1482805) (lf 15503777959) (lf 1179664) (lf 1482805)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 59930564976683) (lf 1277980)) (node (lf 954862087519248530) (lf 175930450870328) (lf 13724936103172250435636) (lf 954862087519248530)) (node (lf 160532187676712) (lf 13893197967) (lf 3375389) (lf 160532187676712)) (node (lf 3288686631) (lf 12765570287405265141786) (lf 3506539) (lf 3288686631))) (node (node (lf 900812294652502150) (lf 8120639529) (lf 68727060930637) (lf 119859250413626)) (node (lf 12282159239) (lf 118211393151111) (lf 13872528070710125068344) (lf 12282159239)) (node (lf 126456052383911) (lf 133605092909203) (lf 3277107) (lf 126456052383911)) (node (lf 132503030833297) (lf 139103053717661) (lf 3277173) (lf 132503030833297))) (node (node (lf 95118293049483) (lf 103916399648939) (lf 1925351) (lf 119861129461846)) (node (lf 10537361547) (lf 1044953874296258696) (lf 139104664527069) (lf 10537361547)) (node (lf 12416524425) (lf 14564368533) (lf 3440961) (lf 12416524425)) (node (lf 11289920815357093109778) (lf 1892455) (lf 3383707) (lf 11289920815357093109778))) (node (node (lf 792713258540826760) (lf 8389107765) (lf 1666395090623021106) (lf 2031736)) (node (lf 10537361557) (lf 630859) (lf 3187075) (lf 10537361557)) (node (lf 128654404575370) (lf 1777753) (lf 3490139) (lf 128654404575370)) (node (lf 3825639445) (lf 62129454243913) (lf 136349106503696) (lf 3825639445)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 47832446984199) (lf 1679561) (lf 139104664576213) (lf 47832446984199)) (node (lf 12081004712) (lf 7583948817) (lf 3260709) (lf 12081004712)) (node (lf 166029477330958) (lf 120410684874907) (lf 3342701) (lf 166029477330958))) (node (node (lf 5033287691) (lf 101717107875993) (lf 139104396091627) (lf 131953878499386)) (node (lf 7896026202252887867526) (lf 1035941177416278150) (lf 136905641107641) (lf 7896026202252887867526)) (node (lf 3825541159) (lf 1089988771796639890) (lf 3473719) (lf 3825541159)) (node (lf 131953275011216) (lf 1135028616763703452) (lf 3375481) (lf 131953275011216))) (node (node (lf 5301723147) (lf 103366643826858) (lf 1974385) (lf 131955757547606)) (node (lf 120409073885339) (lf 58829979607051) (lf 139104597409980) (lf 120409073885339)) (node (lf 1400875) (lf 1761367) (lf 3178821) (lf 1400875)) (node (lf 102816619585683) (lf 1612345848116297766) (lf 3506559) (lf 102816619585683))) (node (node (lf 3422773267) (lf 103916399665309) (lf 134156727894226) (lf 133056342933606)) (node (lf 14832345237) (lf 15906480331) (lf 3293443) (lf 14832345237)) (node (lf 4094009387) (lf 136903762043081) (lf 3408231) (lf 4094009387)) (node (lf 16443154611) (lf 13282196226605859799080) (lf 102264782405656) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 130307900334251) (lf 119858981978166)) (node (lf 10268893319) (lf 1630279) (lf 1135043461982863540) (lf 10268893319)) (node (lf 3691307015) (lf 63228026216531) (lf 3162411) (lf 3691307015)) (node (lf 401449) (lf 120410617757850) (lf 3482023) (lf 401449))) (node (node (lf 13624254603) (lf 833265998702641304) (lf 139104396091597) (lf 119860592590926)) (node (lf 119309428007049) (lf 5973286983) (lf 136905573990584) (lf 119309428007049)) (node (lf 7046897705) (lf 6241820755) (lf 3440955) (lf 7046897705)) (node (lf 63225610018867) (lf 6376087631) (lf 3473785) (lf 63225610018867))) (node (node (lf 113809185431691) (lf 102816283967642) (lf 16175177905) (lf 128657491050586)) (node (lf 14698111115) (lf 120410282221707) (lf 25636634718) (lf 14698111115)) (node (lf 7181131819) (lf 12617996332616565440534) (lf 3457359) (lf 7181131819)) (node (lf 837769598330101906) (lf 128108608643271) (lf 102264245534736) (lf 837769598330101906))) (node (node (lf 12013723795) (lf 139100906021021) (lf 133605831098546) (lf 136355146301546)) (node (lf 1269911) (lf 15906480269) (lf 3449251) (lf 1269911)) (node (lf 11879686315) (lf 136903761928345) (lf 3539303) (lf 11879686315)) (node (lf 16443220149) (lf 128108608430249) (lf 131951596797976) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 1117020816129196200) (lf 113260167282716)) (node (lf 29139004497941) (lf 1135011022027194524) (lf 68727329415253) (lf 29139004497941)) (node (lf 1286289) (lf 52232104501263) (lf 3162383) (lf 1286289)) (node (lf 12684992653) (lf 12765570287955625001034) (lf 3391851) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 31339772715033) (lf 1941613) (lf 136351656640566)) (node (lf 12282159251) (lf 127008023060679) (lf 66528306077785) (lf 12282159251)) (node (lf 127005875314855) (lf 133605361361107) (lf 3457327) (lf 127005875314855)) (node (lf 3288670225) (lf 139103053766861) (lf 3473779) (lf 3288670225))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 1974507) (lf 133054732320846)) (node (lf 50031738707979) (lf 15638143177) (lf 68727329366077) (lf 50031738707979)) (node (lf 12416589993) (lf 16443416787) (lf 3350935) (lf 12416589993)) (node (lf 63225610002451) (lf 15705358563) (lf 3391869) (lf 63225610002451))) (node (node (lf 13892706439) (lf 8389107771) (lf 1666395641519816786) (lf 1917034)) (node (lf 1286173) (lf 1053955576194228362) (lf 1056889) (lf 1286173)) (node (lf 129205167022219) (lf 118761685926038) (lf 3539287) (lf 129205167022219)) (node (lf 3825639475) (lf 1044962122311188646) (lf 126453501706256) (lf 3825639475)))) (node (node (node (lf 1543626759) (lf 101717107859607) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 1237015) (lf 175930450870320) (lf 139104933028083) (lf 1237015)) (node (lf 1417385) (lf 13893165199) (lf 3391773) (lf 1417385)) (node (lf 3288686607) (lf 121510733439179) (lf 3539307) (lf 3288686607))) (node (node (lf 900812294652559497) (lf 8120639513) (lf 68727060930605) (lf 1523770)) (node (lf 14429642887) (lf 127007486173319) (lf 13872528070709319761976) (lf 14429642887)) (node (lf 126455112851590) (lf 133605361344659) (lf 3359031) (lf 126455112851590)) (node (lf 132503030800529) (lf 139103053652125) (lf 3309941) (lf 132503030800529))) (node (node (lf 918828892453732493) (lf 103916399648923) (lf 1925327) (lf 1753174)) (node (lf 12550643867) (lf 1663051) (lf 139104664395965) (lf 12550643867)) (node (lf 15637881001) (lf 16443482325) (lf 3473729) (lf 15637881001)) (node (lf 102816619602099) (lf 57731273482279) (lf 3408255) (lf 102816619602099))) (node (node (lf 1204243) (lf 8389107757) (lf 134706483716307) (lf 2064508)) (node (lf 12684861595) (lf 7315497035) (lf 3195139) (lf 12684861595)) (node (lf 128655344099466) (lf 66526426882073) (lf 3318163) (lf 128655344099466)) (node (lf 7852236853) (lf 62129454243881) (lf 138548129792016) (lf 7852236853)))) (node (node (node (lf 11208302727) (lf 101167352135830) (lf 15906726115) (lf 138548935098396)) (node (lf 10268893331) (lf 1745097) (lf 139104664576181) (lf 10268893331)) (node (lf 1368103) (lf 1728595) (lf 3309861) (lf 1368103)) (node (lf 166029074677774) (lf 120960977617098) (lf 3285391) (lf 166029074677774))) (node (node (lf 2885902347) (lf 136901614297257) (lf 139104127639757) (lf 136351925076026)) (node (lf 12416393367) (lf 1035945575462789254) (lf 136904835801273) (lf 12416393367)) (node (lf 7046766631) (lf 1089990970819895442) (lf 3522871) (lf 7046766631)) (node (lf 131953274978448) (lf 1135028616763637916) (lf 3408249) (lf 131953274978448))) (node (node (lf 5301723143) (lf 103366643826842) (lf 62129722695729) (lf 138552827412566)) (node (lf 12550627475) (lf 120410416455883) (lf 139104597278908) (lf 12550627475)) (node (lf 3959791659) (lf 12617996333166656897094) (lf 3227973) (lf 3959791659)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 3539327) (lf 133603213631667))) (node (node (lf 5570256915) (lf 139100906021045) (lf 134156727894194) (lf 136354877866086)) (node (lf 14832607389) (lf 13758980237) (lf 3326211) (lf 14832607389)) (node (lf 7315234859) (lf 119311441666201) (lf 3424615) (lf 7315234859)) (node (lf 12685090997) (lf 136905372803303) (lf 1245208) (lf 12685090997)))) (node (node (node (lf 13355835527) (lf 3825655861) (lf 130307900137643) (lf 1490998)) (node (lf 12282175639) (lf 56630151028807) (lf 1117027414004367540) (lf 12282175639)) (node (lf 6912663591) (lf 63227757748243) (lf 3309867) (lf 6912663591)) (node (lf 401425) (lf 1810525) (lf 3539313) (lf 401425))) (node (node (lf 11476787339) (lf 1116994424494424216) (lf 139104396091565) (lf 1687630)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 1121530463204868280) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 7852433491) (lf 3473723) (lf 11879653543)) (node (lf 63225878454323) (lf 6376054863) (lf 3539321) (lf 63225878454323))) (node (node (lf 9731956871) (lf 1548349) (lf 16175145137) (lf 131956025983066)) (node (lf 14698373275) (lf 129207314800843) (lf 8658067577) (lf 14698373275)) (node (lf 7181000715) (lf 119311441748167) (lf 3539279) (lf 7181000715)) (node (lf 1089973376620331187) (lf 15638257863) (lf 113259361976336) (lf 1089973376620331187))) (node (node (lf 14161207443) (lf 139100905906333) (lf 2007157) (lf 138554169589866)) (node (lf 1269903) (lf 1695823) (lf 3482023) (lf 1269903)) (node (lf 12684992683) (lf 977398781112287384) (lf 3178857) (lf 12684992683)) (node (lf 1499191) (lf 136905372803273) (lf 136349643374616) (lf 1499191))))) (node (node (node (node (lf 1204363) (lf 1396146124410372118) (lf 1117024664621220008) (lf 117658213859356)) (node (lf 46731190542357) (lf 4094107697) (lf 68727329415221) (lf 46731190542357)) (node (lf 1253521) (lf 12322848423038629232654) (lf 3211535) (lf 1253521)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 3441003) (lf 15906349229))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 68727060930667) (lf 138550679928886)) (node (lf 14429642899) (lf 118210990497927) (lf 13872528070710125199448) (lf 14429642899)) (node (lf 127005875298439) (lf 133605361377491) (lf 3522863) (lf 127005875298439)) (node (lf 7583703081) (lf 121510733389981) (lf 3506547) (lf 7583703081))) (node (node (lf 7453250302387237781643) (lf 1414163272302936090) (lf 1974503) (lf 136353267253326)) (node (lf 10404368996933625331722) (lf 14564270217) (lf 14020102025498824769596) (lf 10404368996933625331722)) (node (lf 11879653513) (lf 14832836821) (lf 3375425) (lf 11879653513)) (node (lf 63225878437907) (lf 16242229475) (lf 3416479) (lf 63225878437907))) (node (node (lf 927820697673220230) (lf 68723570860085) (lf 1666395641519816754) (lf 1966192)) (node (lf 51131384569883) (lf 1053962173263995018) (lf 1056881) (lf 51131384569883)) (node (lf 102266125508746) (lf 118761685827734) (lf 3359067) (lf 102266125508746)) (node (lf 4094074931) (lf 1908841) (lf 128652524994576) (lf 4094074931)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 47832447000599) (lf 175930450837552) (lf 136905641320661) (lf 47832447000599)) (node (lf 1482921) (lf 113813011087502) (lf 3178789) (lf 1482921)) (node (lf 166029477363750) (lf 121510733439131) (lf 3178861) (lf 166029477363750))) (node (node (lf 1812062219) (lf 101717107974297) (lf 13429788191944845393964) (lf 126456320278586)) (node (lf 14429905047) (lf 127008023044231) (lf 136905641238745) (lf 14429905047)) (node (lf 1384489) (lf 1089990970954121427) (lf 3408183) (lf 1384489)) (node (lf 97318323159184) (lf 1135028616763703500) (lf 3342709) (lf 97318323159184))) (node (node (lf 1171471) (lf 103916399583387) (lf 1892559) (lf 126458199326806)) (node (lf 14698127515) (lf 58829174317131) (lf 139104127525053) (lf 14698127515)) (node (lf 15637749897) (lf 14832803989) (lf 3522881) (lf 15637749897)) (node (lf 133602945179827) (lf 56631493189671) (lf 3441023) (lf 133602945179827))) (node (node (lf 5570207763) (lf 8389107741) (lf 134706483585203) (lf 128658296356966)) (node (lf 14832345243) (lf 893005) (lf 3260675) (lf 14832345243)) (node (lf 1417261) (lf 136903762043093) (lf 3514795) (lf 1417261)) (node (lf 12416622771) (lf 66527500755017) (lf 85772107743256) (lf 12416622771)))) (node (node (node (lf 13355786375) (lf 101167352037526) (lf 15906726091) (lf 102266795671606)) (node (lf 100615582834835) (lf 1745101) (lf 139104933028053) (lf 100615582834835)) (node (lf 3691323431) (lf 63228026200147) (lf 3326245) (lf 3691323431)) (node (lf 1450033) (lf 120960977617050) (lf 3375473) (lf 1450033))) (node (node (lf 5033385995) (lf 136901614297241) (lf 139104127639725) (lf 138550948364346)) (node (lf 14563877015) (lf 1646665) (lf 136905574121688) (lf 14563877015)) (node (lf 3825606697) (lf 1089990970954113170) (lf 3359035) (lf 3825606697)) (node (lf 1466419) (lf 1135028616360984732) (lf 3424633) (lf 1466419))) (node (node (lf 9961593089371192508422) (lf 103366643761306) (lf 13577380161132188991536) (lf 1785946)) (node (lf 14698111123) (lf 113813212455051) (lf 139104060407996) (lf 14698111123)) (node (lf 7181017131) (lf 12617996333166656897046) (lf 3293509) (lf 7181017131)) (node (lf 133602945163411) (lf 1612345298024710182) (lf 85771570872336) (lf 133602945163411))) (node (node (lf 14161191059) (lf 103916399599773) (lf 134156727763122) (lf 138553901154406)) (node (lf 121508719730837) (lf 15906611405) (lf 3350935) (lf 121508719730837)) (node (lf 7315267629) (lf 136903762043033) (lf 3457383) (lf 7315267629)) (node (lf 16443187381) (lf 136904835915977) (lf 126454038577176) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 3825655849) (lf 15772442795) (lf 126456051843126)) (node (lf 14429659287) (lf 56630687948871) (lf 1135041812513849524) (lf 14429659287)) (node (lf 6912532487) (lf 63228026183699) (lf 3359023) (lf 6912532487)) (node (lf 925745) (lf 68725718605853) (lf 3359091) (lf 925745))) (node (node (lf 13624270987) (lf 1531963) (lf 1080994218401956012) (lf 126457662455886)) (node (lf 1269787) (lf 860233) (lf 136904768684216) (lf 1269787)) (node (lf 12416524455) (lf 7852466261) (lf 3506491) (lf 12416524455)) (node (lf 63225475784723) (lf 1859683) (lf 3187075) (lf 63225475784723))) (node (node (lf 113809185431687) (lf 4094124085) (lf 132506990739632) (lf 133055537627226)) (node (lf 120409073868947) (lf 120410416439435) (lf 8658067569) (lf 120409073868947)) (node (lf 10994736881380184383498) (lf 119311441748119) (lf 3424599) (lf 10994736881380184383498)) (node (lf 1089971177462849682) (lf 15504007367) (lf 117657408552976) (lf 1089971177462849682))) (node (node (lf 12013756563) (lf 851282596235411612) (lf 68727597867123) (lf 133057014022256)) (node (lf 1237135) (lf 52232104534087) (lf 3514795) (lf 1237135)) (node (lf 11611234445) (lf 1117012018828214424) (lf 3309929) (lf 11611234445)) (node (lf 31339772796967) (lf 136905372803241) (lf 138548666662936) (lf 31339772796967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a342c32706c5 0x16e429146878342 0x198c1f4866a8d13 0x1a362e585468d17) (w 0x16da2a7c5010a9d 0x1a3e2a585b78b72 0x147a1bac3750531 0xfa425346918b96)) (q (w 0x140c2e484da8d27 0x1a5e2e585b28d2b 0x14da34cc5cb0b91 0x15b428a469b8b96) (w 0x1a76148810b0aae 0xf5c34fc4fd0aed 0x1a8e09f82148d43 0x136c34cc6990b65))) (q (q (w 0x1a3428f46a58d26 0x1a5e34b852c8a3f 0x10bc28885b10b21 0x144608e818e885f) (w 0x136a353c19f051d 0x98c30846a98ba6 0x19341dc86568d57 0x1abe0ad81908d5b)) (q (w 0x14a2358c1d90011 0x42c0e4850f0b7e 0x14a605781008393 0xa22359c2230401) (w 0x7dc25046b584ca 0x1ae600a802a8d6f 0x134a35dc1ef03b5 0x151a35ec17d0302)))) (q (q (q (w 0xddc25f46bf8d36 0x1b0e24684768d83 0x156a362c3fd096d 0x13ec298455b8b36) (w 0x17142e385488d8f 0x159a365c28d0d93 0x13fc29f45678b96 0x14fe2e3853889ff)) (q (w 0x19b227fc4ff0ad5 0x173c26d46cd89c2 0xdc61b883748b9f 0x18f21bac4fd0a49) (w 0x1932367c00900c6 0x1b4e36786d1877a 0x12aa296c5cb0a59 0x14b42a346d58d1e))) (q (q (w 0x157a36cc2050daf 0x166c2e8455f8b72 0x64c292c4db0a4a 0x149e28085268db7) (w 0x171236ec3a50531 0x88c33546df8b8e 0x14aa371c61d0dc3 0x72e28981cb09e2)) (q (w 0x13c608584f70a2d 0x96a27bc48d0975 0x3740804517807a 0x1b9606a80088a57) (w 0x10bc08546e781b2 0x1ba629f852e885f 0x15a2375c48d08e9 0x123425b45698b8e))))) (q (q (q (q (w 0x1bbe272866a8ddb 0x12ea298c6890a61 0x3dc04546898436 0x196207bc1f9069e) (w 0xd3e33981f98636 0x19ce13282630c29 0x136c146868d0b91 0x1832378c26f0b93)) (q (w 0x19f2379c62f04c6 0x199237ac60f04de 0x15bc2e946f78782 0x166627e85988ba7) (w 0x182c336839f0cad 0x1bee23f84aa8df3 0xa3a37ec5cb0b05 0xc541cd46ff833a))) (q (q (w 0x16e42d14701859a 0x167e2e5859e8e07 0x16a22c1c68d0b05 0x5140d745cb8a02) (w 0x4ae09f812a835f 0x1a3630d811d0cb1 0x1c162d085c70a5d 0x952383c5b30959)) (q (w 0x16d2384c1ef03ea 0x151c14545b58dbe 0xa2c35f82448e17 0x65429882008e1b) (w 0x195a387c1c302b6 0x13a2388c63d0776 0x428787138b7e 0x55c0ae87158216)))) (q (q (q (w 0x1c662e385a08e2f 0x16ca34bc6970401 0x56c0ca471b8b3e 0x16842e385728e3b) (w 0x64428f828c8e3f 0x13ac27480008e43 0x13ae29f857289d3 0x14e4391c5c70a41)) (q (w 0x1c9e07a83b68e4b 0x17f611082230bf9 0xa2c35fc6bf048d 0x1cae26c82650e53) (w 0xe5a396c15b0c69 0x474102472f81ba 0x1cce0e182488e63 0x150239ac11d0329))) (q (q (w 0x11fc26345018a02 0x1b4e03286d28a83 0x14ca39bc11d07ad 0x1c14234473989fa) (w 0x88c14747058402 0x1c1e1f487068e77 0x134239ec3e90959 0x98c386473f88fa)) (q (w 0x1a2c22b470d89b2 0x1ba637482008e83 0xe5436ec3a10db9 0x1d16368863c8e87) (w 0x80a3a3c3490939 0x1c3a36bc28b0dae 0x1c8c2d0470f823a 0x1194212873e8b43)))))) (q (q (q (q (q (w 0x1cfe1c782568e47 0x16223a4c0df072d 0x104c29e859b8b36 0x135c0fd84d08e97) (w 0x15de39c85768e9b 0x1cca39cc3d70402 0x4740ad83d709d6 0x70c12244eb8782)) (q (w 0x1d460ad84108e9f 0x14bc3a9c5c70b09 0x1d5e1a283328eab 0x161a3acc42509ad) (w 0x10342d1c5a30b72 0x1404121475b88ca 0xbf403286ce8ebb 0x474100475f8e22))) (q (q (w 0x1d8e06a862c8ec3 0x17d23b2c34d09ad 0x6742f44767811e 0x136439e4769833e) (w 0x1dae21384c88e7b 0x1db6032801f0201 0x15d420982ff07ad 0x148c27c84fb0b0a)) (q (w 0xf040ad81950a42 0x13ee193839a85ff 0x4b22bac5b90ae9 0x8c1b445858d46) (w 0xd1c14c45b9803e 0x6c011830e8d47 0x14d42e5846a8edf 0xd9a2e5c2070782)))) (q (q (q (w 0x168423547718046 0x1dd606b81008ee7 0xb1e1a482c70531 0x63a3bbc2ab06d1) (w 0x43411e45318a62 0x1dee17883968ef3 0x11fc255871b08d1 0x12fc0fb849e8e37)) (q (w 0xf34207477d896e 0x14842c48457031e 0x140c27c84fd0b2e 0x91c29b85390a7a) (w 0x56c26c8269084e 0x6d408681b2879b 0x6d61b0830e8367 0x12da27cc7230819))) (q (q (w 0xf9c25f44fd88fa 0x14de0f7823a8a07 0x100a29cc2d7061d 0x162625b84bb029a) (w 0x154a391c5850431 0x154e14880010e26 0x1c4e0dc81c10e29 0x1dfe26681fb0941)) (q (w 0x8623c0c3bf08e9 0x75412d478383aa 0x1e1e1a484d08f0b 0x1e2632983bd0c85) (w 0x14c608e8531040d 0x1364213839f0991 0x13340fd82848f17 0xac616082b08f1b))))) (q (q (q (q (w 0xece1d982970769 0xed61d282d90731 0x12da3c7c34d08e5 0x12ea3c8c40106e6) (w 0x42a0a6c4b7029a 0xbe403541cb8396 0x1dee3bd839a8f27 0x12aa3cac1d508f5)) (q (w 0x173234cc4db0d32 0x136c1c287978ad2 0xe5402182e48f33 0x9bc145479b872e) (w 0x11bc24e479d89c2 0x1b54145479f83e6 0x37412a46d589ca 0x1e8e213840c8f43))) (q (q (w 0x169a3d2c2a906d1 0x169e2b584650ade 0x11da3d3c1d508e9 0x95a3d4c47d036e) (w 0x5943c247ab84ba 0x1ebe09e812c8f5b 0x174e26d85d30ac5 0x171c2e6c5cd09b5)) (q (w 0x156414845c58b8a 0x1ec603181008ab3 0x1ac22b1c56f0ac5 0x14042ea47b382ca) (w 0x1ede26d82490f6b 0x175429ac5510a69 0xd922a8c4db0406 0xd8a3dcc3630042)))) (q (q (q (w 0xdac3dcc7b90566 0x1ef600f812c8f77 0x1ef23dfc213042a 0x1ef61098215021e) (w 0x85a3e0c3e907a1 0x73c23a47c3828a 0x155414847c58922 0x1f1e1fa84b68aab)) (q (w 0x8523e4c48d09a1 0x50c20147cb8966 0xa462ab82908287 0x11cc23d81f30941) (w 0x17462e884da8aaf 0xf441eb813507e5 0x1f361bc84ba826b 0xe6a2b5c56f0ad5))) (q (q (w 0x1ed426d456f81c2 0x1e5c1c347b5848a 0x1f3e060879789b6 0x1b523e8c2a906c5) (w 0x88414746d5845a 0x85400f82128fa7 0x5060a086b88fab 0x199a35cc34d0efd)) (q (w 0x138c349477f89ce 0x1bc627086f08d27 0x2279c4f30001 0x13b400044f589ea) (w 0x6277800089db 0x42a277c50f0215 0x1454085450f8a26 0x136e2ea84da8217))))))) (q (q (q (q (q (q (w 0x15c2286c5c70a19 0x16fc28245138b7e 0x14562df85188a0b 0x13b228cc5bf0a35) (w 0x16c42aa44ed8b82 0x62ca80008a37 0x13ca287c5950a1d 0x15b414844f38ada)) (q (w 0x13d62a284f48523 0x1ad22a2c3450f3d 0x82c35d455589c2 0x15c600d82188adb) (w 0x17322cac2630515 0xb443cc45b18ad2 0xcc404184748b7f 0x84c05587ae8b83))) (q (q (w 0x1f439145c7842a 0x5f414245d5800a 0x1e660be816a8d6b 0x2043cfc25b04aa) (w 0x1a542a347af800e 0x1f6614d830e8faf 0x1f6e06e82db0731 0x11ea3c7c3430f1d)) (q (w 0x10fa3eec475068a 0x223efc4d5030e 0xcc23f0c0ab014a 0xefc23d47e380fa) (w 0x1f9e01e816a8fcb 0x12b23ebc7d7051d 0x11da347c28f0d1e 0x1fae0db87e9862a)))) (q (q (q (w 0x1f923f6c22b0391 0x1e023f2c1b7062a 0xbcc26b4781836e 0x1fc619583688fdf) (w 0x15e23f9c54f0515 0xa7c1e883850ad6 0xa442bf457985a2 0x13d627a85808aff)) (q (w 0xd54206859b0ac1 0xc6c168829f0782 0x10b4215869c8ac3 0x10b63ef84d08857) (w 0x12ea3fac49709a1 0x1e2a3fbc21b08fa 0x1752365c26f0d96 0x7ec24e45d58106))) (q (q (w 0x2fc0db82548ff3 0x169e2d383848ff7 0x135a3fec01d06d1 0xd923fcc4d10ff2) (w 0xeb414c47ff813e 0x13c42c948018756 0x1e1e1a387869007 0xd9c1b1807d0669)) (q (w 0xd9a403c2a5100b 0xc8c2394809813e 0x28c1b3480b8926 0x125624a84748147) (w 0xd9a406c2f305c9 0x13c42c0480f8536 0x204e15283629023 0x205607082e10731))))) (q (q (q (q (w 0x205e12d827902d5 0x77a40cc2af06cd 0x96c40dc25703e2 0x207e0db8202903b) (w 0x95a410c6b104b5 0xa3a068c16501a2 0x1fc10a48238a8e 0x209e13285c8904b)) (q (w 0x1eba414c29f06a9 0x20b6199882b8106 0x11a2403c295100d 0xb941cc482f862a) (w 0xccc00380811063 0x75410948338f36 0xe9c1d18298906b 0x20de15383668747))) (q (q (w 0x13e241cc43b09a1 0xe5c1cc8315059a 0x85c0f781e089f3 0xdbc14c483b8432) (w 0xde414c483d86e6 0xff43be437986f6 0x994145483f852a 0x210e132828c9083)) (q (w 0x7c09f820d0251 0x12e2106c36707ca 0x12fa422c4990462 0x9e426b420d841a) (w 0x9d426a4847886e 0x1fc0ef48498932 0xf1a425c25304ae 0x1c0c232484d8896)))) (q (q (q (w 0x74c10c484f8b9e 0x214e11884ba90a3 0x12fa42ac1fb093d 0x21661fc8857846a) (w 0x1ee242dc145097d 0xc6c414485d888e 0x1f2c23a45d38ba6 0x20a624888528f97)) (q (w 0x1352429c1ab08bd 0xbcc1ca485f830e 0xe943e4486185ee 0xc9c430883c90c7) (w 0x21960ea825490c3 0x219e24881d108ed 0x218641e886110c5 0x1f24269827b0761))) (q (q (w 0x10f42694863891a 0xa6421d87c890d3 0x21b619286dd10d7 0x100a2e0c5c108e5) (w 0x125c2c4486f8292 0xfd40964871852a 0x10dc269487387fe 0x1b743fa829890eb)) (q (w 0x21de12e828c8feb 0xec243cc47d0981 0x69c278487b852a 0x7940e441a38346) (w 0x79617886a28393 0xb541c687df0f91 0x2a41b247df891a 0xcac1b2487d8656)))))) (q (q (q (q (q (w 0x220604e821490ff 0x1f42441c3410669 0xaa6154836700fa 0x1e9604080790f49) (w 0x1f4614b843b0ff1 0xd5a442c87709ad 0xdc440448878636 0x1c1e34a87069013)) (q (w 0x84a444c4ff048d 0x132c25b488b836e 0x223e2808246911b 0x782448c349093d) (w 0x224e1098217014a 0x197244ac0c1070d 0x13ee1dd878909f6 0x1e2600f807d0011))) (q (q (w 0xd9a44bc0ad0201 0x14640af48998556 0xc241cd451989de 0x1892184c32906d2) (w 0x59412d4625845a 0x6640cd84ee9137 0x99435f8842913b 0x210e17784308d7f)) (q (w 0x227e0cc819b0215 0x11ca450c0d304ad 0x95a451c3490682 0xd0419848a584f6) (w 0x1f8e1a087e2914f 0x1a3e0cf83e90d1d 0x22a60e8849108e9 0x22ae12980d902d5)))) (q (q (q (w 0x88437183770be9 0x2ec0a5802c915b 0xaac02f830e805b 0x22be36e83968177) (w 0x13e63a9871909f1 0x1192458c425081d 0x7cc0ef471f8e3e 0xd8c3c483669167)) (q (w 0x22de1a38396916b 0x22e603d807f06ca 0x8142bbc57707ad 0x22f629381909177) (w 0x1dd245bc8b70531 0x1b743394775814e 0x1b5a45fc7110746 0x98c36bc4d90442))) (q (q (w 0x230e107825a9183 0xd9a36cc6d9051d 0xaac3bb88c59106 0x23260568008918f) (w 0x76a465c07b0011 0x233623d847303e6 0xaca467c2370211 0xda41b288d18582)) (q (w 0x235618985e291a7 0x235e334832708f5 0x11ea46cc1b70386 0x236e193847303e6) (w 0x11ea46ec1730e29 0x236e19388db03b6 0x6dc386c21b0e19 0xdfa46fc219042e))))) (q (q (q (q (w 0x12cc15388e18172 0x11cc1b483650692 0x86410b81e1064e 0x35c00442a7815a) (w 0x239638888e381b6 0x1bea45bc77b116d 0x1bee26c866b0dc2 0x95c0db825d0dad)) (q (w 0x7bc15348e784b6 0x1b62153c219042e 0x15dc10346d98442 0x113433245778782) (w 0x22b6456861c91d3 0xaac3bb834106cd 0x23b61df841291d7 0x91c44f815909e5))) (q (q (w 0x6e42a785010512 0xf5c39c857b0382 0x9122bdc11d09b2 0x15ec1df88d90dd2) (w 0xabc4568663023a 0x1d141b483650536 0x18722bdc00b0c3a 0x1ba60db81c30432)) (q (w 0x644392c7250485 0x236620184b88e73 0x43c09f81e10429 0x63a477c83b025a) (w 0x1c3410b48f1833e 0x162434583d5022a 0x3ec05f835d08de 0xa6c0db83cb0cce)))) (q (q (q (w 0x1234349866a8e1b 0xd94239836b08fa 0x1c3633380fb0e1a 0x1c323c5c2690f15) (w 0x10241e2830f0546 0x16dc29e869f0796 0x56c0db82490a76 0x170c3c5866d017e)) (q (w 0x1c8c0db82490d36 0x195c02180bf11de 0xf2c33380cb0c16 0x2406c862d02b6) (w 0x12a2151c0fb11c6 0x123433586e10d16 0x19b426c847508fa 0x6dc3998669079a))) (q (q (w 0x148c29f85b70492 0x187408e818f0a42 0x10240ad83c50546 0x18b4065860b017e) (w 0x199c0cf800901b2 0x1c52151c8e90796 0xa8a1e6c11f0232 0xa8e22786630892)) (q (w 0x13ac1e2847b0cd1 0x187447486630812 0xda414d8723017e 0x1d8c03f808101f6) (w 0xec2151c2a30f4a 0x13ae26a84d305ee 0x1a3a386c475049a 0x6842ed4733845a)))))))) (q (q (q (q (q (q (q (w 0x1e2e1c9830e8ec7 0x56c0cf84d90d7d 0x1234399866a8d7f 0x3bc19a85f509aa) (w 0x1364067810301da 0x3b43c580e281db 0x2fc31686bf0cda 0x1ddc47580050006)) (q (w 0x1994155836706d6 0x198c2248667089a 0x3b615180fb089e 0xc3c17382f11109) (w 0x153c2cc8457084a 0x1a2c34985bd0b76 0x1c3423e848d0cd6 0x3740cf866309b2))) (q (q (w 0x1b2c33645bb819a 0xcd432b860b0b76 0x67c07680dd019a 0x113c33283c50cce) (w 0xd9c1b5844d0892 0x1415588eb0eee 0x136407d82a30006 0xa8e166830e81db)) (q (w 0x18722ddc19f0db1 0x11a22dec0ed0a52 0x149c0c746bf8e32 0x23408e85ba8d97) (w 0x27c2fa84d90b7a 0x16f60e182008b77 0x3b607685bb0201 0x198a2ddc19f0fa5)))) (q (q (q (w 0x3b607686d9889e 0x1d2a28fc51f031d 0x112433347338782 0xd9a076c0ed0e97) (w 0x15ea3d2c2c50586 0x9140e18669064e 0x98c14685470d36 0x18b447280bf09b2)) (q (w 0x1c44067860b01ba 0x3b4080819f03fa 0x1f4e46d86688af7 0x198c1e2811d05fe) (w 0x1c4422284470cca 0x1440fe863d0c5a 0x221631e871101ba 0x17d413182210e51))) (q (q (w 0x136444285e3020e 0x182c06e862d017e 0x1992394c711019e 0x1ca4442c15b088a) (w 0x374316857b0cce 0x15ee07687110202 0x1c4406e88850c59 0x104c3a985728e53)) (q (w 0xf04182830307ae 0x16e4193866905fe 0xa9c17fc711022a 0x198c2228665078a) (w 0x18f43168729088e 0xa9e38888e501ba 0x14f425c85990e81 0x9a414982450286))))) (q (q (q (q (w 0x108c33684250886 0x7c40f9816709aa 0x6dc0f082090222 0x199c0cf862d09b2) (w 0x1a3c3354167878e 0xc0e10d84d90462 0x1caa182c0510325 0x1344211866d02a6)) (q (w 0x8f441e84b30872 0x86c05c83030226 0x48c3338167042a 0x8c45a836b0cc6) (w 0x49c2dc8327078e 0x59e388862d11be 0x59c332815b05fd 0x16e43318393071e))) (q (q (w 0x187415388df024e 0x18b431e860b0af6 0x33c06e88e5017e 0x3b4388810101b6) (w 0xa9e223866282cf 0x19ac37086970e79 0x1c443ba816685ff 0xa94342416781da)) (q (w 0xd34255829906d6 0x80c0db847708fa 0x23426c866b0dc2 0x1dec1cb80af0c3a) (w 0x59c07d80ed0e22 0x11dc35d84bc8607 0xf6c1528299069a 0x16dc181883d0d0a)))) (q (q (q (w 0x104c2c685870a6a 0x2bc46d83bf078a 0x8fc166877b072e 0xe6c170866502b6) (w 0x29c056800901f6 0xc0e076871102ce 0x90c21382690c21 0x14bc2cd853f0822)) (q (w 0xd3434482030a66 0xa641d1866d088e 0x23438882a5115e 0x19a40e1815b01f6) (w 0xd8c0b380af0c3a 0x15da134c0ed107a 0xa6c1348663023a 0x70c046883d06c6))) (q (q (w 0x59c057861d0cd2 0x11f4269866c84d3 0xd8c1b584ab0df6 0x97433188bf054a) (w 0x104c12184250782 0x166c29f85b30822 0x80c299852f0a5a 0x70c134866b0dc2)) (q (w 0x13640ad83030cd2 0xe5c057861d011a 0xb8433282cd0ef6 0x2b400480fb0736) (w 0x3b43888167014e 0x9a4473862c84d3 0x234388839b008a 0x24057861d01f6)))))) (q (q (q (q (q (w 0x27c2fa80a7015a 0x1afa134c0ed02ce 0x80c336852f08fe 0x10fc33586e109a6) (w 0x2341f2844707ee 0xd8418a80af0c3a 0xc9c1e4866902ce 0x1c4413483210532)) (q (w 0x4742e5430381da 0xa4c25d84068747 0x198c1f28303088e 0x59433283c90746) (w 0x7bc0f9812904ae 0x77c087811103e2 0x187407d808d036e 0x29c0568009015e))) (q (q (w 0x59c1b0835f062a 0x1c4413483270cd2 0x14b4385412981da 0x44a181c25d09b2) (w 0xfee36e827507f6 0x11fc2a085b50951 0xf941f383fb0cda 0x1b841818205022a)) (q (w 0x97438884d90cd6 0x7d411d43fb873a 0x2152203c4bb029a 0x1cc43314439899a) (w 0x101c37083fb0606 0x5841e483990872 0x96c12a8165008a 0x3ec04f808d0252)))) (q (q (q (w 0x2b400480af0c3a 0x59c1b0835f014e 0x9a419386690642 0x832094c0ed0e22) (w 0x1fe4336420d87ee 0x90c2348425098a 0x166c29f87190822 0x1b8410185330a5e)) (q (w 0x56c1d18663041a 0xb8414c86650792 0x2341cc82cd05b6 0x29c056800901f6) (w 0xc841b0835f062a 0x19a4094862d0386 0x18743888269064e 0x3ee0768167015e))) (q (q (w 0x27c2fa88c10c15 0x11a423f866d0752 0x1b84101852f0e32 0x18b40e18315011a) (w 0x59c057861d0252 0x9a419386690cd6 0x83607d80ed0e22 0x11a216dc2650dad)) (q (w 0x1b1c38182030fee 0xb6e16d866c8607 0x47425f83f70cc5 0x80e10182070436) (w 0xff446085bb0c21 0x1c64234847d096e 0xea436e82030a5e 0x834181854b05b6))))) (q (q (q (q (w 0x4a431681c301f6 0xc541af83270cd2 0x23438884d904d2 0x27c2fa80af0c3a) (w 0x117a076c0ed02ce 0xd9407dc66b096a 0xc5423f82170cce 0x65c08a8425084e)) (q (w 0x654207846b08ce 0xdd42cd87030322 0x13c121853d0a76 0x9940ad80ed01fe) (w 0x1ba400d87228253 0x3b407f8129036e 0x1c92094c6630782 0x4a430e87350386))) (q (q (w 0x3b4027815b04ca 0x1c0423541298cc6 0x14843a987190826 0x1c9a0b3c3c10e6a) (w 0xca43a488b90ef6 0x96c12b81f103be 0x13c30e816702a6 0x1c4433480ed01fa)) (q (w 0xd9400e88d08407 0xddc084420d86d2 0xa4c33582b306ce 0xe7407a83b70a82) (w 0x2402c803f0732 0x83419080fd09b2 0x1c4433680ed01fe 0x86c145426984ba)))) (q (q (q (w 0x974134801b042e 0x136412d825703a6 0x4a4316820301fa 0x170c2d4854f0cda) (w 0x83418a846b0b3e 0x198c1e080ed01fe 0x136414542698cd2 0x12ac07d42db8436)) (q (w 0x86c1b582db098a 0x7410b866706ce 0x6040bd8115084e 0x5ac0ca840f0012) (w 0x16cc1348153007a 0x167c2a785270b36 0x80c23585a90b4a 0xca418a804f09b2))) (q (q (w 0x102407680ff041a 0x4a431686630782 0x3ee388866d0cd2 0x96c12a803d0f31) (w 0x4a431680fb036e 0x19b407680fd0cd2 0x16ec2fa40fb8812 0x1bec22283770cce)) (q (w 0x148c34885b70a8e 0xd9c30e836b0e6a 0x2400d801d0432 0x6dc12d8153007a) (w 0x198c07e804f09b2 0x199433686690652 0x3fc106832701f6 0xf52094c71101da))))))) (q (q (q (q (q (q (w 0x132421583eb0572 0x17d41cc8225073a 0x11141bb82d90cce 0x8042428487107a) (w 0x1b1c2ba84690df6 0x148c38c86df0b6e 0x187408e87350a42 0x136412a821904ba)) (q (w 0xc5433180fd009e 0x3ec332866d0cd2 0x6c0a98129064e 0x2400e836706d6) (w 0x1c441068329007a 0x2362101c0ed01fe 0x16dc37d8373088a 0x43c0f781f30a46))) (q (q (w 0x13c30e81df0e6a 0x19b433483290cc6 0x83419380fb0cca 0xdac38880ed01fe) (w 0x8d438d866a844b 0x85c0e6821b0226 0xd9c1b58203044a 0x58c004801b003a)) (q (w 0xc5426c8153007a 0x199433686690652 0x3fc106832701f6 0x80e094871101da) (w 0x199c1b3836b0d25 0x20540048445003a 0x16cc2e18541073a 0x136423f84690b3e)))) (q (q (q (w 0x19a419483150cc6 0x95c12e81290cda 0xc9c07d86650406 0x3f438880ff041a) (w 0xbdc211412981da 0x1df2112c2d90732 0x89414c883d0f4a 0x80c094866b04d3)) (q (w 0x19941e3832101fa 0x3fc106832701f6 0x1992094c71101da 0xc9c1e380fb04d2) (w 0x1c44106832101fa 0x1c1207dc0ed01fe 0x80e08e81c30dc2 0x9a6477801b1075))) (q (q (w 0x80e335847f0405 0x3ec0a987250329 0x187408e81c30406 0x4a4316826504d2) (w 0xc54331804f0cda 0x83419386690652 0x3ee38880ed01fe 0xbfc1ea836b101d)) (q (w 0x1a7c222866707d2 0x1c3c10086650a66 0x474027866b0dc2 0x9a430e81c30cc6) (w 0x83419386690652 0x18b438880ed01fe 0x11a43d284fc8253 0xed438c8299107a))))) (q (q (q (q (w 0x1c3c10086650a5e 0xc8418a80fd009e 0x18740e18663023a 0xc9c334832904d2) (w 0x1c4407680ff041a 0x80e07d81290c5a 0xa6441e87a5097d 0x19940ad816685b3)) (q (w 0x80c10d82d9076a 0x9a430e81c30252 0x198c07e804f0c5a 0xc9c33483290642) (w 0x3ec07680ff041a 0x6742f141298e22 0x2402e828d02cf 0x135c01f854904ba))) (q (q (w 0xe9421d839909f2 0x80e38880fd09b2 0xf41cc843904ad 0x12dc00e8009007e) (w 0xa6441e87a506ce 0xc9c194832101fa 0x1c4407680ff041a 0xf0410142d98252)) (q (w 0xb641da866508a2 0x19a4194866301fa 0x3b407f820d064e 0x1142101c71101f6) (w 0x3f41da83a50fa2 0x3b407f820d064e 0xb66101871101f6 0x20241cc83a90211)))) (q (q (q (w 0xc02e801d05ca 0x1c4407d80ed01fa 0x151426942db85b2 0xbfe12b82550832) (w 0xbbc24084830d39 0x115c234811902ea 0x167c2cc81b70326 0x151c2a6825b0d22)) (q (w 0x67c390828d02a6 0xfa422882ff04ba 0x3f402784d90cce 0xc9c33483150cc6) (w 0x80c335812901f6 0xc8416c8299056e 0x3b407f8711041a 0x6bc0a380bc82eb))) (q (q (w 0x42422f811306e2 0x3dc26781f104f2 0xe6412d82570752 0x2402c803f007a) (w 0x4a419480fd05b6 0xa643d28175088a 0x1c44106832105b2 0x3de07d80ed01fe)) (q (w 0xa9445b40fb888e 0x1b3a094c36906ca 0x1c02c85e30626 0x3ec33380ed0006) (w 0x5d60cf8720828f 0x1ce40ad844b0cc9 0x19a402782650dd2 0x178c0d0801b064e)))))) (q (q (q (q (q (w 0x4a4194800900ba 0x1c4407e80ff01ee 0x3ec33380ed028e 0x54c43b8256835f) (w 0x16742a785270322 0x109c1f283e708ae 0x18b422586650792 0x13c26c866d035e)) (q (w 0x68400e801b064e 0xca4004805d0bc6 0x3f407f80f70252 0x199c07681470e22) (w 0x12bc26840fb81f6 0x1b741cc82f30ff2 0xf241f287a50532 0x112c40c801d0036))) (q (q (w 0xc84194800901f6 0x3dc0a38129064e 0x3b407f80fd0e22 0x70c3b9819281ef) (w 0xf0430e862d023a 0x68433487230f5e 0x1994331832b0106 0x13c333875f0bc6)) (q (w 0x113c224806500c2 0x3dc1868369062a 0x2207dc0ed01fe 0x3f422680fb0612) (w 0x3dc032806301fe 0x1f408040ed81da 0x123423940fb81ae 0x33c1d483988253)))) (q (q (q (w 0x6be40b8254828f 0x80e076844d0e89 0x15bc19983430731 0xc00380b2854b) (w 0x1a407281088167 0x141c2848057018e 0x62768001013a 0x13543ab830b01f5)) (q (w 0xa3c116866b0fbe 0x19b40cf845309b2 0x3b43a286ad05ba 0x1bf43ac841080d3) (w 0x19940ad80690a8e 0x17d41cb82cd05ba 0x33c08183a9028e 0x98c132860b0cda))) (q (q (w 0x97407686ad0e8a 0x31e29886d880d3 0x63c0ad82030cc9 0x67c14685470d22) (w 0x1b6207dc4d900d2 0x3b43a280fb023a 0x408040fb8c3a 0xbc00780bf00e6)) (q (w 0x90c0c78247009e 0x1ab41c086d10322 0x1a6c34880fb01da 0x1a40cf828d0a8e) (w 0x56c474400189b2 0x607687450002 0x63c12181151115 0x232a034c5270a02))))) (q (q (q (q (w 0x3ee10b82130156 0x1e2400480830429 0xe5c16f80fb0eda 0x18b406e87450732) (w 0xb6607686ad0002 0x13c12d820f0201 0x4540c7819302a6 0xb761a1833285b7)) (q (w 0x2940ea82df0ade 0xc0e10b821301f6 0x1a442a384d90519 0x1d1416c830305b6) (w 0x431686ad01ba 0x40216dc19f01da 0x9540e9820f0d9e 0xc0c3b682db04ba))) (q (q (w 0x3743a286d105b2 0x3b435680010c5a 0x82c369810085b3 0x1ab406e874503a6) (w 0xf1423a42db81da 0x113c19986b90607 0x44c1cc8343046a 0x5ac05282df0ade)) (q (w 0x1c8402782030202 0x9740fa815302fa 0xb6416d825504b6 0x3740cf874509b2) (w 0x3b435680010c5a 0x20c185839a85b3 0x18b406e825505b7 0x19436786ad0002)))) (q (q (q (w 0xc2607686d10e8a 0x431680dd05b5 0x1d1403286cf0d5a 0x5aa16dc0ed0da2) (w 0xb6c12d817d089a 0x3743a280630612 0x3b435680010c5a 0xccc3c6830285b7)) (q (w 0xe641a18103089e 0x1c16f856f0166 0x40412d817d02d6 0x614026430981ba) (w 0xe64081810705f2 0x11e16f80b3008e 0x232c04d86d70be9 0xc240db824b008e))) (q (q (w 0xb6430e874504ba 0xb6c080808d0406 0x1ab4000862d01ba 0x54c063404781da) (w 0x11c12a8257036e 0x187416d8101011a 0x431680dd05b2 0x3b43568745033e)) (q (w 0x47433140018cce 0x1d142248000808f 0xd2425c400181da 0x31e1e0865a809b) (w 0xad2076c2c30569 0xf0423341858582 0xad624687a68407 0x7c4211824b03b5))))))))) (q (q (q (q (q (q (q (q (w 0x10d426884d305e2 0xe34125842285b3 0x1cfa16dc4d109a6 0x9341cc4309899e) (w 0x106418484d50617 0x12e435d82db082e 0xa6441e82c50b82 0x11d4239808305b2)) (q (w 0x134a16cc8a3091a 0x7bc089843704f2 0xb6425d814d0d76 0x123423a84730106) (w 0x137c137817485b3 0x6520bac66d0c16 0xe643f142db8a4a 0x13c0808793015a))) (q (q (w 0x14940c781950ed2 0x1a0c27d811d09c2 0xc2632186230ce2 0xb14056809b06f9) (w 0xe641d38174861b 0x17d43bf85ba82eb 0x5d42e083770c3a 0x67c0c886910a8e)) (q (w 0x5240a782990612 0x40402782c50806 0x113423988a3061a 0x54c12887b30842) (w 0x100c08781db05b2 0x11d42398083058a 0x5d608e86da8293 0x67c33684df0b91)))) (q (q (q (w 0x1872184c25d0cce 0x3dc1844047808e 0xb6411282570b82 0x20c201810f03b6) (w 0xb1414c844d08ea 0x2207bc4731146 0x3f4012822581b2 0x228c2e0835f06ba)) (q (w 0x11cc041810f03b6 0x43c0ed80dd08ea 0xc2623a84730106 0xc22186c26f0c15) (w 0x100c07b814f0286 0x173a07bc2c50292 0x1b1c333866d09be 0x430e86630ec2))) (q (q (w 0xb6407b84b90436 0x3de2258475036e 0x3da0a4c1450971 0x27c11d40f7888a) (w 0x112c2c487a50613 0x53425d81ef088a 0xd8607b84b708ea 0xa7c18387f30ab9)) (q (w 0x198c31e864d09be 0x9402786670cda 0x8ec12e80010136 0xe4c17082570012) (w 0x44c0b1821b059a 0x4ac04186bb03de 0xe0606e82568257 0x17040958423030e))))) (q (q (q (q (w 0xa5416182c906c2 0x1114226844b0b12 0x1aec0f7811302c6 0x3dc25d814d096e) (w 0x11d4239808305b2 0x4ae3ae84da81ef 0x37412d436184ca 0xe8e06c8256871b)) (q (w 0xed61c783430669 0xf1e23a87dd0d6d 0x25604a80d50201 0x94a1f5c0b90ffd) (w 0x9e442543fb83ea 0x10661a18330882f 0x5aa210c7650939 0x217c268442b8d7a))) (q (q (w 0xfee0f783fa8873 0x22d2210c4210935 0x2410c80230172 0x27402080d504a2) (w 0x941b9802c84a3 0x12cc239402d86ce 0xcac469444386ca 0x16e401188c48903)) (q (w 0xe6c3bd82e48907 0x121e02e8008890b 0x77c12a449b80b2 0x12d603381008957) (w 0xf12255c7090955 0x96a25ec445088e 0x123426944c583be 0x13661e0861e8993)))) (q (q (q (w 0x94a21fc2f7087d 0x11f43f444ed84ea 0x18f446a866689f3 0x134c21f84d489f7) (w 0x12ec1628142887f 0x50c25f45078972 0x141c24f8349052a 0x14961f484568a13)) (q (w 0x117a296c27b1141 0x111c202453187fa 0x9d4269453b88be 0xb441c4453d8932) (w 0x153638f83d08a7f 0xcd440280050565 0x15be41e88a68abb 0xa0a2b9c15b081d))) (q (q (w 0x100a140c2810222 0x1742141c449089e 0x17d22bbc3c10d42 0x1666335857b86da) (w 0x7cc237808303c1 0x16662cc864c8b3b 0x167e1b182c30f71 0x1f8a2dac6e70a51)) (q (w 0x2041da45cb86be 0x15ee2bd864c876b 0x1daa2a0c4dd0a81 0xee4443468989be) (w 0x174e1dd85d28773 0x15e2349c4e30d49 0x139c2dd4579877a 0x16fe1dd85be8b77)))))) (q (q (q (q (q (w 0xd8234bc4e1104d 0xef42b0436189c2 0x1a3e273868e8ac3 0x10e021839105cd) (w 0x12863ee84a108e9 0xf4a34ec0190ff9 0xa7c1ea46a18782 0x1ab603f81e08d4b)) (q (w 0x7860f080050259 0x85a35bc2b306cd 0x7cc35646d18032 0xfc2356c101042a) (w 0xf8423a43f19022 0x1b5e1fa84b88da7 0x209236cc27f09a9 0x29408046db814a))) (q (q (w 0x195c1dc864c8dd3 0x104a380c6690df7 0xd141b2470585a2 0xb26164802a8e17) (w 0xf1a387c07904a9 0x10f426b471183aa 0x10f421088688e37 0x1c961f3845e8e3f)) (q (w 0x127a393c1cd0225 0x143c2a14345868a 0x1ca619384728a87 0x96c12b82770e4d) (w 0x1cc642684228e57 0x85a39ac1d504a5 0x7c10a47398042 0x85239ec1d5106a)))) (q (q (q (w 0x7e00f81230e4e 0xc4618881a30ab1 0x1352210c42109a5 0x1a8a2a2c545076a) (w 0x15661b283690582 0x127a351c01b0da1 0x150224fc1d5039a 0x131a26ec4dd0b8a)) (q (w 0x12fa1c3c38709f2 0x44a27cc4b91122 0x17161188541846a 0x12ea368c27504a9) (w 0x20ac23b473f8476 0x18fc08e86188e83 0x15cc2d184668e8b 0x1d260e185a38782))) (q (q (w 0x168623385a1031d 0x195a3abc48d0971 0x8023acc63d05a2 0xf0408e85730eaa) (w 0xcf42bf47558386 0xaf409c83f305da 0xf5c209846b08ce 0x56c3aa818f07a6)) (q (w 0x166c34f83750782 0x80429787190a66 0x1882297c11d0386 0x136a299c61702b6) (w 0x15641cb457f8d96 0x1a12365c3270ef6 0x1742342c2c3058a 0xc446e475589be))))) (q (q (q (q (w 0x1e023aec193031e 0x12a435983d308fa 0x1d7e2db86c70aea 0xa323b2c1630e69) (w 0x704103476b833e 0x1b3424c86ee8edb 0x1dd60a281b08ee7 0x1df627384e50d01)) (q (w 0x11da3c0c2230fad 0x107c0b5478983aa 0x1de608887788f33 0x16ba1c4c8890711) (w 0x28410b41a38346 0x118444947af824e 0x64400781208fa3 0x4862778515031e))) (q (q (w 0x1d5428ac59b081d 0x223c26d4755884e 0x1f7e00086948faf 0xcc623d87dd0661) (w 0xe1e36f8569070d 0x20ba19ec33d0915 0x426d47dd88fa 0x1fa6145854f0fc7)) (q (w 0x1ed23f9c48d09a9 0x67c34b47f78386 0xf5c15e83f28ff3 0x56c09547fd87a6) (w 0x119c19e846a8257 0x144c2d783c3067b 0x63a1e1c4ef09e2 0x20c0ed415582aa)))) (q (q (q (w 0x144e0ad824283b7 0x20160d681ab0225 0x72234bc0010d2d 0x726123824300e6) (w 0x203e28381f30a11 0x20560fb81f509a5 0x103a40bc3c108d5 0x21ba40cc2411086)) (q (w 0x209627b8757058a 0x1d5c3f982c51001 0xb1425d482789ee 0x20be42284990806) (w 0x1222421c1cf0929 0xcfe25484ad067e 0x1722244c8030861 0x1d4c20944ad833e))) (q (q (w 0x1ff2401c3c10b9a 0x84a426c4f10b02 0x1d4242ac1f103ea 0x1440c8475185a2) (w 0x21be111860090bf 0x3e239dc19d0e75 0x1ad412d487782fe 0x69414746b584aa)) (q (w 0x150c13841a5843e 0x150e137860484e3 0x3da442c29f0e6d 0x127a07bc46f08e2) (w 0x151c37f4887869a 0xb141be48898d2a 0x222e25d84b9068e 0x17c62fe86250be1))))))) (q (q (q (q (q (q (w 0x15da2fec48d0b81 0x1c6a312c11d053e 0x88c2ec488f84f2 0xa34145819d0bd6) (w 0x11420e880c9123 0x18441378682883b 0x1c6e13e871a901b 0xa3c08a821b042d)) (q (w 0x1a9c40648a18326 0x1c9c36848b78516 0x1cb433d46d18226 0x22e600182b28e5b) (w 0x22fe13881e70d65 0x1e02460c2790ec9 0x12b2462c4e5033e 0x49c00444ad89ce))) (q (q (w 0x47435248d1878a 0x235614f83d68d4b 0x191a437c86f0c25 0x135a46cc6190446) (w 0x56c38248db8752 0x1c5602a871491bb 0x13ca36bc4910dad 0x44a061c0c3018a)) (q (w 0x5ec08940c584f2 0x239608e86a091bf 0x239e319815b0cf1 0x18ca440c1b71101) (w 0x222c26a47638ec6 0xa7c33848e98932 0x23ce066825691d7 0x170247ac8551125)))) (q (q (q (w 0xb1414148f79146 0xdf247cc75709ee 0x1d5c27b88a30802 0x23f600c878291f7) (w 0x85c1b4802311a5 0xf8e1f1836891ff 0x1aa480c59d0971 0xa5c1bf49038092)) (q (w 0x2a40588008920b 0x18dc0ad867c920f 0xda4160837e9213 0x1c2c24e42c186ca) (w 0x8c096449d8e8e 0x1efc0f088928e17 0x2409380fa83c3 0x1106220845e9217))) (q (q (w 0xb22021c2f10085 0x1ec38742c9829e 0x1a9e27386a68e1f 0x1c7a271c4e30a49) (w 0x7643a045258222 0xef61de86248e3f 0x1cea1ddc3bb0a7d 0x13943c0453f89ca)) (q (w 0x1cee01f82a48c4b 0x11423a0c2f708bd 0xa5c4184781861e 0x20c624283330686) (w 0x3f406e84830b69 0x4541084483815e 0x24360bd816a8423 0x1cea487c0c10c1d))))) (q (q (q (q (w 0x6842f3473b800e 0x18520d0c15b11ce 0xa7c32c49118182 0x1962489c3590772) (w 0x2248ac60d0182 0x4f40f0491783a6 0x2bc10a48939126 0x9143f588949233)) (q (w 0xa623f5c69b0ace 0x3041dd48139026 0x11dc1a482c09237 0xcac43e81d70152) (w 0x2476116868e8693 0x16160ea85850f05 0x247e17082df08a1 0x24860e980a90e45))) (q (q (w 0x1e9c19884cd0731 0x95412d83c5008a 0x9e436849238f5a 0x754491492584ae) (w 0x249e02c81009247 0x1b4649281610da1 0x422491c0071245 0x40402c803d114a)) (q (w 0x249648b8254914b 0xcfa28fc51f0519 0xc8c23b41a38346 0x21460548850867f) (w 0x422494c3a9072d 0xd4407c492b813a 0xa541a086b686a3 0xc6c40b46b7866a)))) (q (q (q (w 0x1ade35b88d2902f 0x24b60eb85d508f5 0xa92117c22f0429 0xe044928045000e) (w 0x1c17082a4924b 0x95c01e852885c3 0x1fc040847a925f 0x24ce1e087049263)) (q (w 0x2492108c21b0421 0x6f41e6492f925e 0x1b6621c86d8926b 0x1cf249bc0051075) (w 0x9bc30147118e22 0x14463493984ca 0x24ee06d87b0918f 0x11ea19fc493067d))) (q (q (w 0x6ba249c1d70656 0x24fe06f893d83a6 0xa9600380e10549 0xe64194803f0011) (w 0x238c46981010653 0xb0c1594941815e 0x2448387f09287 0x67c22b47f18792)) (q (w 0x75406c8516920f 0xb7c15245178b6a 0x251e08e86b2928b 0x1e6a4a4c1bb0d65) (w 0x29c43f494b8682 0x2536059810090ff 0x12ec0a6853708e9 0x1de03b80888a6f)))))) (q (q (q (q (q (w 0x1982044c1650011 0x253e33e86490776 0xeea488c9110cc1 0x641b345b18b62) (w 0xd9c1598951803a 0x1992159c0af0a52 0x41427d49538b7e 0x255e08285da92ab)) (q (w 0x25661498295075d 0x144c20987e50709 0x159c34d82d102b6 0xb6a2b3c0010dfa) (w 0x199216dc001023a 0x16c6000863d0b62 0x199a34dc3ff10ad 0xaca37ec665084e))) (q (q (w 0xf6c23947e581de 0x255242bc363096e 0x144a4adc3b3088e 0xc540db838509fe) (w 0x131c23e847308ea 0x99416885670b86 0x18f436680010cca 0x195c1ce895b078a)) (q (w 0x1fe600087f88acf 0x19b42b384450cce 0xd9405788cc8acf 0x22e41b3495b90fe) (w 0x38e15980af01c6 0x195c159c39d12a5 0x22e618a863d0dde 0x182a4adc3c512b6)))) (q (q (q (w 0x17342b486651236 0xe2248dc6ef0002 0x1d640ad80c104c6 0x257600086650c16) (w 0xe7432b891b0c79 0xc5437782b29237 0x18f41d683ab1026 0x256c2b3891b0cae)) (q (w 0x88c3f642b3847e 0x225414581eb00de 0x15a42a7817101d2 0x1ed43eb85c90a1a) (w 0x30413185cd09b6 0x11841ce866b0c16 0x11143be406f8002 0x68a037c2b300de))) (q (q (w 0x97c22286670d16 0x19ac261828b051e 0x8b408185f482e3 0x153c2d981710347) (w 0x118422584db0d2a 0x159c33586ef0566 0x1be32b806f0002 0x20da0b8c29310f5)) (q (w 0x1f3c30541eb8162 0x67c14442b38002 0x2bc1ee83668a1b 0xd9c0fa830887bb) (w 0x1bac19f83db09d6 0x12dc27b83dd0d76 0xc2643f848d029a 0xf1407186bb08e9))))) (q (q (q (q (w 0x13dc246887f0612 0x159c037823f02e2 0x11d4195856c81c7 0xfdc3d283c50b3e) (w 0x13dc11f80e31002 0x159c037848d096e 0x8ec20a881481c7 0x1622184c0af05b2)) (q (w 0x112c2468171088a 0x1e944048308867f 0xcfc1d688010586 0x12dc0a684f701c6) (w 0x1be2b3806f091a 0x195c071c39d12b9 0x56c47642c3888a 0x1d4c18a847d08e6))) (q (q (w 0x18f42e685bf0d32 0x8b400086650eb2 0xe7433583710bea 0x1bbc1d6806f06d6) (w 0x111432b85670586 0x1a4c3d487b48587 0x198c0608263062a 0x19ac30586670566)) (q (w 0x38c22580010efa 0x1bc161836b073a 0x154430e40e38cae 0x11dc04680af036e) (w 0x1a6418a847d0ab2 0x199431e839d0b7e 0x19ac2fa822d0002 0x112c38386628567)))) (q (q (q (w 0xdc42fa822d0566 0x1bc1b5866b0cce 0x38c1d682c30efa 0x38e32b80010ace) (w 0xe22159c5f1051d 0x182c3ac80c102b6 0x13ac12e80010cca 0x1bc071848d068e)) (q (w 0x200432b839d0ace 0x1bc07183730ace 0x1dfc188828c8587 0x21404384450cce) (w 0x1fac2a3850b01d2 0x18f42fa860b0182 0x412e8377091a 0x13ac1d882e90cae))) (q (q (w 0x159c161848d068e 0x200403780e3073a 0x159c03780e306e6 0x21600085c880df) (w 0x1612043c5430c91 0x12b2071c7830ee2 0x145c00440e98002 0xc26364876a8587)) (q (w 0xc462f2811d0bb1 0x1e0a19fc6b10f3d 0x155a1b8c1270162 0x111c1e2878f1172) (w 0xf6e037862c8713 0x178a1eec6cd12a5 0x201400088ad1112 0x1ee423984af08be)))))))) (q (q (q (q (q (q (q (w 0xf1445483dd062a 0x25641ce863d0d9a 0xf143c783af05ee 0xf761c483db088e) (w 0x1f940ea80af0f95 0xe241ed895907ba 0xe261d98447078a 0x1b1c45681b70ec1)) (q (w 0xc542e787b908f6 0xf14331861d12a6 0x172c3e543dd8002 0xe261c48656882b) (w 0x84a23bc6fd0cd9 0x12b60ea85c5024a 0x1e52184c3090d11 0xeca20ac1d5082a))) (q (q (w 0x225a1c4c38912aa 0xd1c3dc450b819a 0x88c3af45438686 0x9cc20f84a08aaf) (w 0x142a250c25504b6 0x11c421187b312a2 0x40c1bf87b90942 0xbdc1788543019a)) (q (w 0xf6c1d98543075e 0x11c61c4844b12b2 0x12861a1834d0f11 0x159e06680f504ad) (w 0x40400480f50e1d 0x188a285c0cd0a16 0x67c2b4c671023a 0x142c02781950322)))) (q (q (q (w 0x149c2b3815302ca 0x159e366800109b6 0x11b63dc846d0b11 0xf6c1d984450acd) (w 0x1cfa2b3c3890896 0xd0c1a68867029a 0x2c40448422869b 0x226071846d10fa)) (q (w 0x107c39a80f10f09 0x25641d98089082a 0xebc22282f105ee 0x11c422585670942) (w 0x173a044c3db0712 0x23440f40f18002 0x136c2ac847b0a6a 0x41ce85bf062a))) (q (q (w 0xebe00086248713 0x19ac00088c50ccd 0x155a1d9c61d088e 0x18942e781970e4a) (w 0x191c30c863f0e8a 0xf7220ac0010dde 0x105432b86ef073a 0x202c1d882f702e2)) (q (w 0xbde1d98089078a 0x254c18a87bb0e0d 0x19ac33186e30cce 0x5c432b80010dde) (w 0xe741d982f70c7a 0x152c08e855685ef 0x88c35386630d16 0x187437786670cd6))))) (q (q (q (q (w 0xbde17b844b088a 0x151c29a88bf0515 0x1a5426d819b0332 0x191c46c87450c4a) (w 0xe2433243dd8002 0x1bbc1d682230cae 0xf7433583c50112 0x1bbc07284c300de)) (q (w 0x187404483b305ee 0xbfc34e850a80df 0x95c12a80d10f66 0xf6c037827b019a) (w 0x1e5a037c08905ee 0x51441240d18002 0x2402e810885ef 0x14dc2e58101114a))) (q (q (w 0x12f42a184730e1a 0xf6c0b8848d088e 0xd3217fc08900de 0x126c035434d868e) (w 0x44c3ab87750296 0x2294243438987b2 0x11cc38685cb0202 0x9d408484070712)) (q (w 0x114424684eb04f2 0xbe4246871f05fe 0x1bc1ed834d0762 0x31427542f98112) (w 0x12341ed854305ff 0xd360b8808900de 0xd3442b834305fd 0xddc27b814d0472)))) (q (q (q (w 0x1bc24683db05f2 0x17441042398112 0x13ec3c9805901fa 0xbe20a7c14f05f3) (w 0x107c0a787570296 0x44c1d8844505ee 0x150c275827504f2 0xb641ed844b02e2)) (q (w 0x1bc044848d0472 0x14dc05a87a4829f 0x12dc1fb8827078a 0x2d6246827b107a) (w 0x44c0e880ef04b1 0x2d416c84370836 0x200424683ad0f22 0xeb41d5886304f6))) (q (q (w 0x2241ed806f029e 0x1cf4128877880df 0x1cd4020800902d6 0x124c3d386b910ca) (w 0x10439a40b5897a 0xdc416140ef90ca 0x2d4228806f07b6 0x234a05ac06f07b6)) (q (w 0x25c24987f107be 0x1400383490656 0x85204bc06f016a 0x75405780e311c2) (w 0x25c25081710896 0x219204bc06f07b6 0xf6c04b827b019a 0x44a04bc08900de)))))) (q (q (q (q (q (w 0x3bc13a8279095a 0x1e2419583710012 0x172c10a40b5891a 0x23042e284f701c7) (w 0x7543c480b5078a 0x25c1ed848d056a 0xd52037c08900de 0x41c240898002)) (q (w 0x2d60008358812f 0xd5a0a7c00106b5 0x41c541d18002 0xb0e00083068473) (w 0x154217bc0010de1 0x434c42f98002 0xc1e00085cc85ff 0x1742195c0010d51))) (q (q (w 0x42d343498002 0xd5600087b6869b 0x22521abc00106c1 0x42bb43598002) (w 0xd86000884e86b7 0x1ed21b8c00109b9 0x43aa43858002 0x4ae000812a8713)) (q (w 0x200a1c3c001070d 0x42bf438b8002 0x5d600081748757 0x23121d9c0010fad) (w 0x43fb43d98002 0xf76000891287b7 0x2232000c0011111 0x158c05a43df87fa)))) (q (q (q (w 0x101e25e8472816b 0x11e220ac0dd0731 0x8c39c40e381c6 0x1234362886a8837) (w 0x91c27f835888db 0x8ee0fb823a86b3 0xfe442c82b107c9 0xf9605888988563)) (q (w 0x1caa201c7a50805 0x4cc0c740d381a6 0x142ea88d288e3 0xfc609d83f088f3) (w 0x2282090c4710241 0x226a238c54f0a4e 0x56c1aa447b81b2 0x121e137876a86ab))) (q (q (w 0x120a249c5710e45 0x1e412d44838e7a 0x3d41cc44a183a6 0xf144918331050a) (w 0x852256c86503aa 0x113402144db846a 0x120c10b44dd861e 0x342241c0ad01aa)) (q (w 0xc6c11c40d18636 0x13fe1e0857889d7 0x1872171c2f105c5 0x198c33286690a5e) (w 0x14f406284d285e3 0x11243bf40c58d9a 0x98c06083588a17 0xd66334860b0636))))) (q (q (q (q (w 0x19a2297c3ff0189 0x56c331840f0782 0x18ca207c62d0cca 0x9e412b453784a6) (w 0x152e0e186328a87 0x243a2a8c5c505e1 0x144c122865b0a26 0x20f41d6895c8acf)) (q (w 0x195c377850b0d9a 0x142c31e456d873a 0x3c18e84f48ae3 0x63c044813500a6) (w 0x149c2af85750d5e 0x56c207858d0b0e 0x1dfc22986ef0946 0x199433483c1047e))) (q (q (w 0x4d62b88663053e 0x1584334848d11ed 0x1bbc1b586cd0cae 0xa9218ec64d0ae2) (w 0x13d60b5840f808a 0x158624684cb1065 0x20c08982350d75 0x1b34375847303de)) (q (w 0x86c2a885778dde 0x114c37784a30972 0x1dfc25e8445088e 0x103c21545518c5a) (w 0xfec2a0884a881f 0x10f441984cf081e 0x1bbc3bf84450ac2 0x1872207c6cd0a16)))) (q (q (q (w 0x2242b285350ec2 0x11cc3d381b7062a 0x154410d840f0dd6 0x1b3421e85610972) (w 0x1114377836b0a16 0x198c326829f097a 0x103e2b8877f088e 0x31637781490189)) (q (w 0x111408684f50701 0x5ec1c041498efe 0x13340a4842b8226 0x14f4062848d1066) (w 0x1114377850b0d9a 0x15420a4c40f0efe 0x123426484738306 0x65c0a4862d026a))) (q (q (w 0x193418e840f08be 0xa5415b82c506e6 0x1bbc1b586cd0526 0x19942238663097a) (w 0x154209ac77f088a 0x1b74268843908b2 0x20e20a4c77f0d9a 0x52418e883d0ada)) (q (w 0x198c25e86ef0d9a 0x1dfc2228665088e 0x171c30e41498c5a 0x1d242d1845f036e) (w 0x12cc14c86690876 0x11f424b848d095e 0x1bbc366862d0292 0x111433284470cc6))))))) (q (q (q (q (q (q (w 0x154a0a4c1350efe 0xf5c0ae8055053a 0x149c2ba818f0326 0x1d6c2c68587062e) (w 0xa761e082d1081a 0x1b743ed80dd0f3d 0x15c40e2829d0cae 0x1b3417484450cca)) (q (w 0x111c331811d032e 0xc04206429d8efe 0x1a7c2cd819307ae 0x119c2d485a50a4e) (w 0x171c30e811d053a 0x111c33183c10ae2 0x65c3bf84450cca 0x1b7418584d6853b))) (q (q (w 0x103416682d10cae 0x6dc23385a50b36 0x10ec1e0845f053a 0x12bc25982990cd2) (w 0x1b3423e8497091a 0x111c33185710dde 0x4d43bf84450cca 0x116c062429d8292)) (q (w 0x117a062c77f08ba 0xade3bf86ef0a5e 0xa6418e83471295 0x31415b843b107a) (w 0x1b3409a8149053a 0x198c25e86ef0a16 0x1dfc2228665088e 0x19342fe8358826b)))) (q (q (q (w 0x18b432b815b0ada 0xa641ce83ad074a 0x12bc16284d1056e 0x199425e86ef08be) (w 0x10943c3877f088a 0x134a0a4c6cd026a 0x117436680c508e6 0x70c2d040c58efe)) (q (w 0x224c30e429d823a 0x65c316815b053a 0xa7633186690782 0x64415bc0510bc5) (w 0x201423385a90a4e 0x65c2b8877f036e 0x19341b9874285d3 0x22141668657062a))) (q (q (w 0x15d4209870508ca 0x148429187530e32 0x171c30e811d031e 0x11f40cb857105d2) (w 0x19a41e084b30932 0x10940a480c5091a 0x198c37786cd026a 0x1dfc2228665088e)) (q (w 0x6ec177848885d3 0xf0422984c308ce 0x18740ab86630cd2 0x54c20b8113025e) (w 0x1234259829d05d2 0x111c222866508fa 0x52406284990efe 0x1b343778135084a))))) (q (q (q (q (w 0x149c15b8192825f 0x44c0d6812f0b52 0x15c430e8417023a 0x12cc14e81970cc6) (w 0x1b343778499091a 0x4d421280c508fa 0x111c22286650292 0x4be17481530efe)) (q (w 0x193214ec2b70ae1 0xa7c10b82b7815e 0xa740c982c3022a 0x16a42d285270ab6) (w 0x171c0db880508ce 0xf04174840b025e 0x126424684b30cd2 0x5240cb80c508fa))) (q (q (w 0x198c3328135084a 0x1bbc3668447088a 0x1992062c5710efe 0x974222824702b6) (w 0x22ea097c62d0efe 0x198c11083c1023a 0x4d62fa861d0cca 0xd9414d808d015e)) (q (w 0x111406283630ffe 0xc54326877f088e 0x167c25b41498636 0x4d2174c7c7053b) (w 0x118442e8445100e 0x142c04683630536 0x3141b280af0ffe 0x19a42468406826b)))) (q (q (q (w 0x524377830b8d9a 0x4ba0a4c77f062a 0x11b426b86690e66 0x198c14b843b02b6) (w 0x1114223879b0cca 0xe5416680c50a16 0x18b43668397017e 0x6ac46742978e5e)) (q (w 0xb94022803b0312 0x8c00a82ca8077 0x36c00480ab126e 0x44c01d839b01ae) (w 0x133410d82f10d36 0x111425b84bf0932 0x128c229850b088e 0xff437683a9074a))) (q (q (w 0x1b3406282970dba 0x2054260403b8c5a 0x35e06286cd0ee6 0x524377803b0cad) (w 0x1212165c77f062a 0x9e41c0804502c6 0x131218ec0dd0736 0x12121acc007008a)) (q (w 0x44c34d8359088a 0xb2c06e839b063a 0xff4376850b01ae 0x31432b82970dba) (w 0x1dfc18a81490dde 0x1b741fe888d0d9a 0x5243778657052e 0x1dfc06286cd062a)))))) (w 0x1bbc06283de8293 0xa5c36e803b0d9a 0x37436686ef0efe 0x2cb8736)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8590393361),(15,6899911046515666509959),(22,5050852365374812762992500056113287),(29,75264524664624116806402177),(33,128657693171867),(35,15436529703),(38,1121523865128444088),(52,130873009199294454394388522),(55,1094496220117393614),(59,954879131560116373),(66,8590426160),(67,1135020366264647741),(68,1540279456911474758),(74,102814606057614),(75,1558296054712647754),(81,972895730301067417),(89,963870386017198219),(90,1932092624492609558),(93,968387732895309959),(97,1824007880823758854),(98,1777793),(99,8634058074443668545626),(104,4722884447410435317786),(105,8080516178031825715357),(107,1121526065158070401),(113,604188189753717388217981264050),(116,925756),(118,1049465171377447046),(119,1094478076094898315),(120,3440768),(123,9187573052623585460403),(125,101167352037514),(133,222104838832168),(144,747746613439941906456316837930),(148,1139547611231699154),(149,576519580202524722),(151,1414234199326466074),(154,8892312546458364551283),(160,109962371203209),(161,1080992019110232231),(163,139102919409821),(164,1056851),(166,136905573990569),(167,1540278906820018198),(170,1360119526280503334),(179,1179697),(184,121510666248348),(186,576517380843634702),(194,1035947225669755014),(208,72544183090852946040463403),(209,10537082937),(210,1441222253194059793),(215,9335106446426121650314),(217,16107577488),(218,7933050325029493072014),(228,6368958884011645846577117779017768),(229,34456525915544702910005266),(232,1540279456911474710),(237,950361788171845811),(240,73148498426729669506531496),(242,121510599155912),(245,972895730502393991),(252,8486484121853924925523),(257,13651113095330943262770),(262,8486470663288824971407),(264,824256598410469415),(274,102814740267142),(279,824258249557745814),(284,1558295504352788506),(285,1103483625746530456),(296,64986662719836433367130265),(308,73148498426729117535846543),(312,37478951172067865624117276),(320,138551150198940),(321,128106997809320),(328,222656742391880),(331,9187564037178530611329),(334,75264635318065312367788238),(337,113812742193227),(338,8929210537655118815371),(339,1974374),(340,1040450275608486035),(344,5050891987919620723782104919621766),(345,11807033199947460640816),(346,9335174031210079281335),(347,12282159190),(352,9150553451042148909206),(353,1504245711217672206),(355,134704738697353),(356,128103306305670),(357,120410617757825),(364,9335174031210683580598),(365,576517380843585550),(366,1089992620221554834),(368,73148683042805687247913099),(369,995415378242396298),(372,75264635367604908268863694),(376,599233709660893503874685952056),(379,8389001245),(380,576491542320398358),(383,576527280542253112),(385,1099011915446534322),(386,1360130521396723729),(387,3408000),(388,4722929494952654897212),(389,1121528812460318834),(390,10470006845),(392,1035927979517337616),(398,9335038905077974130861),(404,66499000721098818089771142),(405,3506304),(408,8966135553199758000274),(414,921139219441970303187357696050),(415,8966171564950319874182),(418,1135041812513841332),(420,3473536),(422,35063091961364546388115530),(423,8929260079443331440723),(424,74054823978158554413744268),(426,576519580135342106),(427,68723436568618),(428,73147502307052189104947339),(429,4722884455657577693222),(432,576524531696156754),(440,563016481593065532),(442,3481903),(444,136903761952921),(448,120409141239978),(450,576493741612089370),(451,8458366497383761163934009743867930),(452,563012083009732650),(453,4722884455657577725994),(454,120409074057386),(465,103366643761291),(469,70371965747238),(471,8120623152),(473,576493741612023834),(474,133055739748507),(476,12618090910408166268950),(477,12765628834750780792858),(478,38689869460746877604061239),(481,61479310120983581885907971940762877992),(483,9298276039463032791218),(486,3800263490556664102922),(492,8121098295),(493,4722884429816101527578),(494,846820508149126327687409426454),(497,1040449725516800150),(498,972895730905047175),(501,118211594363033),(504,36271648864101102483046444),(509,102816753819818),(513,8855486620552029077654),(522,120960977551547),(523,76473487157030168680571050),(524,995415378779332754),(525,109413756493959),(526,130305953980587),(528,9335169527061367193780),(533,8080520683831147503784),(534,9335151511563212128460),(535,37480722275684918531293224),(540,139104597278893),(543,9335151511563211866284),(544,76171219020335035855536300),(545,75264598406562216347639958),(568,15975704609036242911246),(571,138554573144173),(572,8486470661088258211987),(573,129205167079563),(576,73450730012249808406995078),(577,7932942225992777425031),(578,8634062630277010899082),(579,1441222257892270109),(580,37480832969660159670714408),(585,1035928531555762319),(586,1139544311555596466),(589,9799082127),(590,9150688575523980214422),(591,9298262511619103187123),(592,842273747041968275),(597,73146948904731627220058258),(598,2709859084136554524754204197894198204979888267),(602,7600752195183987212422),(606,1974499),(612,1139547611231781052),(620,8486321992267675230262),(621,1121496924475957398),(622,995409330391179406),(625,13577348635934797389872),(628,213856219643910),(629,12765664862997775466522),(630,1139513522210095274),(631,213308745809960),(632,224853617901608),(633,222652312666118),(634,73148646149317539828957355),(635,1139547611231617208),(636,9298280542513306992820),(637,16107815056),(638,136904768684149),(639,2332742055024220923773504356761679),(640,3547451),(641,136903694680169),(642,3186959),(643,9187577558973266985127),(644,623997044361407791257462669479),(645,1695873),(646,1441222257086529592),(647,220455571390504),(648,1360143716006101034),(649,1414189110893436978),(650,1914089222441812010),(651,8966085996559346000006),(652,32038674276311596202786826),(653,218258695880776),(655,576493740873826342),(658,9335169527061702738093),(659,3547439),(660,118209782169742),(661,120409073827982),(662,1139531114798727325),(664,1121528814205739184),(665,1053944579600334891),(666,3547447),(667,8855283929978474725434),(668,932357836096258187),(669,9150670557825929183400),(671,175929981067281),(673,1139513521673158810),(674,76473708765672976156090523),(677,8855274888140710928435),(678,35063091988392191936053318),(679,3547457),(681,3099395317538511470598),(682,1441220604195176496),(683,1042418960044743255793500348454),(684,995413729243398294),(685,3481935),(686,4908912642396202648349303235002568),(687,3449175),(689,3514711),(691,94909310897845370985340978),(692,1080990366620844071),(693,3514715),(695,9187460452737296728210),(696,1056846),(697,1630362445917470779),(698,3449191),(699,73753441132027985282826369),(701,117657945710681),(705,2974017),(706,8966153550553756647558),(714,1441222253462618141),(716,136353804386393),(717,3481963),(718,134704335896755),(719,8597218685024632193230),(728,8634004038394227417114),(730,968376736503939206),(731,3449209),(732,118211594215559),(733,175929444196377),(734,11437499272096421175334),(735,4722848418613416312911),(736,9003105606939157643476),(738,136901614297260),(745,38689869442725882091987023),(746,126457998663827),(760,136351656902713),(766,76473745663672971553325268),(825,138548934582331),(834,1094502817254269129),(835,9664602161),(838,1035947773277192231),(839,544997684231733304),(840,3383599),(843,8389091376),(845,1121528812863414441),(847,3481959),(848,13208386729564038815782),(849,101167351849095),(850,13208337187767973437495),(851,21475762232),(853,1080949679992578107),(854,74055635513298410416554126),(855,1360145915297792014),(857,1396182408629731366),(858,9298001285247925452954),(859,599232500292500697545736077446),(860,136355885326525),(862,139104596893867),(863,1878064824006098994),(864,1121523864993988761),(865,1139547611231568050),(867,3449143),(869,1094495120403939478),(870,2064513),(871,80273946493006),(872,9334894775043940892811),(873,1099011915244781735),(874,544999332492312601),(875,9187573055923462537397),(876,9335151500564874297500),(877,101167351947411),(878,139103053766856),(879,3416445),(880,16643465271),(881,16644489273),(882,102814740201606),(883,12550627462),(884,100615649910926),(885,1139547611231699122),(886,1139547611231748312),(887,2031745),(889,1035930179346415677),(890,1135035759427665981),(891,128650578813027),(892,138553096110173),(893,12618554848791562485782),(895,175930450837521),(896,12618662937388286410774),(897,3449203),(898,13355924648408021327914),(900,102816753819802),(901,126457193234599),(903,103366643605651),(904,76171477315281164759916679),(905,17833685210871661313736710),(906,23878203596952967038754826),(907,3947837442596651810822),(908,3416435),(909,1139543211641249949),(910,1360145915297710094),(911,1099011915446182035),(912,576493740873826318),(913,1035928531555762310),(914,132506990280809),(915,842273747646120104),(916,1099011914909573335),(918,1117021362931564587),(919,120960977617083),(920,1090000867967975594),(922,1094478076094898346),(923,1612345298024710199),(925,73148092724462484783751307),(926,1094477526137757831),(928,1085495068377850032),(930,1035941176207327271),(931,1117027414004408500),(932,35063092006408789804146743),(933,1695856),(934,139104060407989),(935,11585073225236054728730),(936,13355929156955451023419),(937,3416427),(939,1139547611231748280),(940,119860592730187),(941,35063092006408789468790858),(942,747734221765796387574675292166),(945,1080966174814453809),(946,8966176069101918019757),(947,83568722632727),(948,16107307057),(949,175930451304508),(950,11437247068317056942099),(951,113813010833543),(955,968389382498336903),(956,136351858401432),(957,120410617782426),(959,1966209),(960,8855491124150784278670),(961,1094477526070509718),(962,1094477526070542490),(965,8080624277618901082254),(966,1103503417425625244),(967,133605831188693),(970,1094498968359362743),(972,124806113878154),(974,175930249510941),(975,1053945129088532618),(976,120409141239986),(977,13356005721448725102666),(978,128107534688406),(979,1099011914909311159),(981,102815746965565),(982,8966176068551893532811),(983,1040432681274515591),(984,113809789468811),(988,8486475169637500305608),(990,1035929081647374514),(991,1035929081647349928),(992,13208413754460270772294),(993,824256049930616982),(994,1121529913046130869),(996,1139547611231781084),(998,1121530461929537689),(1000,6863017558368784269427),(1001,68312389450507019835555954),(1002,101167352135815),(1004,113813010628679),(1006,1666466566462398514),(1007,3383424),(1008,12282159242),(1009,3539072),(1011,128654404575375),(1012,8590426168),(1015,1139531665762771132),(1017,1139547611231649980),(1018,9335174027361318961352),(1020,8389533755),(1021,103366642786331),(1022,891425031574052344718489354278),(1023,118761685926041),(1024,139103053611165),(1026,132503232192657),(1030,1135039057962598461),(1031,623997044361407791257462661287),(1032,198465338834984),(1035,111829881547431942942285874),(1036,60487216347533177735584826015986638892),(1037,73146911988722182323912850),(1038,8929066404872709161106),(1041,226507985715248),(1043,9335174031207529119901),(1044,1121529912375042229),(1045,128657021952147),(1046,8929278091650200658107),(1047,626472924366146514227314466984),(1048,599233709255209296722970951818),(1050,1094477526137757862),(1052,1139544862318362829),(1053,8929061901822569136274),(1054,136903762043084),(1055,9298280542513911234761),(1056,1441222257891827768),(1057,1139544311555612853),(1058,1139547610493149365),(1059,1139539913106481325),(1060,1139547609687875765),(1061,8929070911221921120426),(1062,7261399777570449922909246547361830),(1064,968376736504135827),(1065,1085497268139040913),(1066,103916131229862),(1069,1121523865061040297),(1071,1360130521396756497),(1072,9335174031209609765079),(1074,1094478076094898330),(1076,1139544862318100653),(1078,76473745663681217957617864),(1079,1116992773615460380),(1080,9335174029561080512725),(1081,1121528814004134022),(1082,1139544861915447469),(1083,66497856833793073716871316),(1084,1121523865061097589),(1088,101167351930931),(1089,1089990971155439762),(1091,9298262516566905512115),(1093,9187577548526832779416),(1094,9335174027911947329752),(1095,1139543211641364653),(1096,11807033199946923769916),(1102,26038665265),(1103,27112407089),(1105,133605831155925),(1107,981904030141407378),(1108,1121529913046163637),(1109,8633923006042299793563),(1110,119311441510457),(1111,1139531116342476954),(1112,1630433364417462314),(1113,1103514961828012178),(1114,972895730300936330),(1115,11807051246232075763768),(1118,238047488983054),(1120,9335147005211651268781),(1121,6899906535768877908119),(1123,8929206034605582499975),(1124,118207634620554),(1125,98416425255046),(1126,8966135548799832473746),(1128,8634098644228005576842),(1130,13208332681419566997542),(1131,1017933926738837618),(1132,1117005969499996217),(1133,1139540462795194525),(1134,13355924648408021327931),(1135,98967926169768),(1137,14698111110),(1138,13208386729564038815799),(1139,1080992565912535083),(1140,76473745533047689356681368),(1141,8855473044873370263623),(1143,73148498426729117535846534),(1144,166033839439910),(1145,103366643761309),(1146,8929075414271926919334),(1148,9335174031208804188328),(1149,626472924476808980763803721880),(1150,8965959893569615552647),(1151,69521167673662056447795350),(1152,9187523499831867146419),(1153,6494033116405420875912),(1154,1117012018358452376),(1155,1657395039200706664),(1156,1135035761441079339),(1157,1040432681274458250),(1158,128654740119690),(1160,9298140883638609731611),(1162,8486484144393913065499),(1163,842273747645841542),(1164,118209849516210),(1166,544997684231733273),(1167,1080990369104617611),(1168,8486470650642897723526),(1170,599229175598801197092744413318),(1171,84672462856331),(1172,1139531116342124698),(1173,100615784161424),(1174,1094501168456327315),(1175,599229174639565999459250823302),(1176,133605830647955),(1177,109412029908202684592807978),(1178,284757341052438048398643445770),(1180,102265051390013),(1181,120410416005259),(1182,76473192009125537338515594),(1183,76473192153242926383784074),(1184,69521352181640139468365958),(1185,1049465170840576134),(1186,8929210537655454359691),(1187,1396182411850997810),(1188,11437526324480443850790),(1190,7896026203352466571403),(1191,856730678146176996341057290266),(1192,118761685377159),(1195,102265117949968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba1b1c4450efd 0x44a01dc77f0076 0x142c18e83590d36 0x31436e83fd0dda) (w 0x1bbc14b83910d9a 0x1b741fe80d70076 0xa5c1d2836305ca 0x142c366877f0dde)) (q (w 0x1b741fe888d0596 0x1dfc06286cd052e 0xf043ad403b8dde 0x111c25b866308fa) (w 0x1bb43348665084a 0x10cc16686ef018a 0x31425b42978d9a 0x1d2430e42cb8dde))) (q (q (w 0x111c34d862d0cc6 0x12642658113082a 0x19a414b82cb08fa 0x109437780c50dda) (w 0x1b342198665087a 0xa5e0a4877f08b2 0x104c03980371269 0x166c097824307a6)) (q (w 0x16a42d285010d3e 0x5bc316846502b6 0x44c12e82790782 0x135c334847d0cca) (w 0x198c41c84450e9a 0xfd43fa86dd10da 0x1bbc1f383fd07fe 0x60c22f40378d9a)))) (q (q (q (w 0x1b341d2807389ae 0x1ce03986cc825f 0x124a165c4cd096d 0x17541998529015e) (w 0x111425f821b05e2 0x1bb42518453088e 0xb9636686ef018a 0xed416584d30b3a)) (q (w 0x4bc3fa829500e6 0x1b3437780c50dda 0xed4172412f8c5a 0x1a6c0ee862d0742) (w 0x314376812f0226 0xb2e37786cd01ae 0x125c13f80cf05c9 0x77416584d109ae))) (q (q (w 0x18b409781130d36 0xa5c01b86ed01ae 0x3143bf81490076 0x1e7a097c6cd0dde) (w 0xd64222882b1166 0x1cc20a81130d36 0x35c06286ed09a2 0x1dfc0a4803b006e)) (q (w 0x37437786cd052e 0x7ac0044073825e 0x1334255869b0da2 0x12dc25f882b105a) (w 0x1b741d086ed088a 0xdc09780dd00e6 0x314366803b052e 0xde37781490efe))))) (q (q (q (q (w 0x1114172879f0c59 0xed419a80070106 0x1bbc06286ed0686 0xb94316403b8d9a) (w 0xcd404180811056 0x1bb422284d1092e 0xec36686ef018a 0xcba01dc0370efe)) (q (w 0x20e24b80738aba 0x142c36687c909a2 0xfd41fe8037018a 0x35e377877f0076) (w 0x1cc03784bd0bf9 0xff41fa80d70686 0x31428586cd0076 0xee01b86ef0efe))) (q (q (w 0x314366857709ed 0xa8406140738dde 0x15ac2d683d10472 0x161c2c5848b0aea) (w 0x19a41e0840d0eb6 0x78c424862d00e6 0xf1419c84970686 0xfd414c81130cc6)) (q (w 0x130c1f383fd07fe 0x1bbc251877f0d9a 0x1d6a039c66505a2 0x19a416883c109fa) (w 0x1b3437780c50dda 0x199403982a701af 0x109421e843b0866 0x5243bf86cd0076)))) (q (q (q (w 0x1dfa01dc0370cae 0x1c942a64073888e 0x11f4089829f0306 0x135c268874d0c9a) (w 0xf040a486cd026a 0x1cc33184450cca 0xdc377803b0616 0x216c22f412f8efe)) (q (w 0x1bbc062812f07fe 0xf9c25b412f8efe 0xd34326847d09fe 0xf04097839d026a) (w 0x314222866505a2 0x1cc33186570292 0xdc377803b0616 0xba4326412f8efe))) (q (q (w 0x161c2ba83d1053e 0x1d6c20683e708fa 0x199416883c101ae 0x198c09784250866) (w 0x195c01d830b00e6 0x142c36686ef006e 0xde0a4877f018a 0x15c201dc4f502d1)) (q (w 0x1f7c4114037806e 0x31606c86d080e7 0xdc31685950c15 0x14055883a81af) (w 0x4d61cf8386825f 0x1ca0a4c563029d 0x1afc183414f833e 0x77601b808482d3)))))) (q (q (q (q (q (w 0x6c608781110361 0x78e25b823b097d 0x222a0f5c59b0691 0x5d211dc4f706f2) (w 0x139c0a74175806e 0x72e03881ca829f 0xa5e0888499087d 0xbfa153c1ff0ff9)) (q (w 0x22ac12a42cb844e 0xbc601b87e285cb 0x188418d82d10471 0x1d8a17fc61b0c32) (w 0x6860c981950342 0xc2e06082630765 0xcaa18ec26303b9 0x104a05ac29f016a))) (q (q (w 0x88c31a41eb83d6 0x11ec0b2881a865f 0xd0e01b83068673 0x1c06f882b0909) (w 0xa601480bc81bf 0xe8a1a6c27b11e5 0x884102435982ca 0x18fc40b863886c7)) (q (w 0xe1e31d86450c82 0x3a21c8c6f70cc5 0x221c445439584ba 0xccc1a084ba873f) (w 0x1f7c2cb4333868a 0x1ac0bf816a8683 0xb1c21d845e868b 0x80c32d415182a2)))) (q (q (q (w 0x80c30742c78cbe 0x221c1a8849e8407 0xe7c1a580f886a3 0x2bc13b804b06fa) (w 0xff43f080d9013a 0x75427c83ff0226 0x1aa07cc1cd0416 0x73407f8109100a)) (q (w 0xc04e82c9013a 0x82c0e684f90fc2 0x177a07fc0f903aa 0xbda1a5c5e5016a) (w 0xe8632a8607033a 0x3e407f80490211 0xffc08987e1013a 0x75410581cd09f2))) (q (q (w 0x9dc02583508093 0x201402c89028097 0x44c001809d0592 0x12ec025892b039a) (w 0x13e41ff81130092 0x36410581cd03aa 0x9740ee40498fc2 0x1441a5404b84ae)) (q (w 0x3e4224838681f3 0x1f8c38185270322 0x594223892501e2 0x6b402581530496) (w 0x12e41b58151032e 0x3141ff869b006e 0x6dc05780d90092 0x83c105808d03aa))))) (q (q (q (q (w 0x1c02024c7e10006 0x12e01b80f10abe 0x12a042c7690109 0x12e05781d5011a) (w 0x241a07cc0370655 0x3fe01b866708ee 0x21c420085390531 0xdac03180ff018a)) (q (w 0xf9c01b87df0b2e 0xdac25f800301da 0x2bc02487e10416 0x3fa025c44f0096) (w 0xf9c01b80ed8682 0x114415880c509f2 0x12c1e480af0006 0x82c10787e10092))) (q (q (w 0xb1a025c1d5039a 0x18ea07fc4690636 0xdc042415187ba 0x199c1ca8358810b) (w 0x12e3f080490096 0x314199839f0e5d 0x7340e9891f0562 0x124001820f0416)) (q (w 0x36417083c9013a 0x7540578945054a 0x175a024c7e10096 0xafc1f8404b84de) (w 0x4fc384811282cb 0x92e11886d68417 0x73c24880e31051 0x1dbc10b40e38462)))) (q (q (q (w 0xac602284ac854b 0xafe22788f903c1 0x18f2163c049042d 0x843c142e18892) (w 0x6c47e43338046 0x12840be870e8683 0x1e140be820a8697 0xd4638780088417)) (q (w 0x1f41a587990f29 0x21921a5c0070942 0x75410a82190416 0x24c41f085848417) (w 0x141a582190416 0x37431d434b83aa 0x15243248605026a 0x44c14488c104ee))) (q (q (w 0x1cd41fd819f04ba 0xf14226841f0c86 0x86c170803707c2 0x75410c8215027e) (w 0x1e021cfc20b017e 0xd9c19883930846 0x9e40c387110966 0x1e54105834b049e)) (q (w 0x44c09383410666 0x85409f847503ee 0xcc2127c1d50432 0xccc0ea87950f16) (w 0x94411e43418682 0x11441a083e50966 0x44c12787350eca 0x4fc105834b024e))))))) (q (q (q (q (q (q (w 0x85423a81f70432 0xd2c170822503aa 0x22127c39f0416 0x9dc35a80d90156) (w 0xd2c0ea811104f2 0x2154369812c84a3 0xac20fdc10f03f6 0xac63c281d508f6)) (q (w 0x97422780e90c85 0xac400442e185c2 0x2bc0fd82e1044a 0x9441a581d50156) (w 0x2ac1a841fb849e 0x7ee12781fb01de 0x1ff402b85050af9 0x6741c583c10066))) (q (q (w 0x63c0ca863f0336 0x86408a812711e2 0x54c251800b0fc2 0x15d43f185270c8a) (w 0x1904372803701e2 0x94c0b182550082 0x1c8c03c800880af 0xeac035876880f3)) (q (w 0x8642498115002a 0x112422780790156 0x1040bd817f00ae 0xdc12a825302a6) (w 0xde4014404183f6 0x44420b4029846e 0x1e616a830e80af 0x19e20bfc2c70425)))) (q (q (q (w 0x24fa0c7c19f08be 0x1940804213800e 0x48c11a817e844b 0x9463878100849f) (w 0x2482158c19f11cd 0x138442042c7800a 0xd06273876a85c3 0x145a1a5c0ef06a1)) (q (w 0x139c24343518006 0xe7e003893c8727 0x24ba184c4df0611 0x1c19c43a381b2) (w 0x63e0cb818e8673 0x155a041c4af0105 0xdc14643b589ca 0xf26118882e851b))) (q (q (w 0x11e21ebc0e10e75 0x28401443dd8152 0x20e24680828053 0x44a1efc3f90789) (w 0x22a1f8c27904ea 0x30430540eb81d6 0x91e484824687eb 0xc162f186870609)) (q (w 0xd3a1fdc59d0a0d 0x3fe0b4871901fe 0xd3e2f9822d0c69 0x44a09ec13d0f85) (w 0x10063f987c9030e 0x1a02197c32f0c2d 0x1f22203c6230446 0xb820c3c7f3030e))))) (q (q (q (q (w 0x9bc31b440b8446 0x222207c6730c06 0xb741cd4089853e 0x23ac32142dd8732) (w 0x3ae0758028882f 0x161220fc21b1231 0xdc03944238e7a 0x10ee01b85be8867)) (q (w 0xd2221fc03701a1 0x11b634f845b806e 0x86c21944738d4a 0x11e60cb84bf08eb) (w 0x532243c1970865 0x56c1d9414d891a 0xa2c1a084068767 0x205c338448b806e))) (q (q (w 0x194c33f865d0cf2 0x3443fd81688923 0x8dc3d740d18636 0x120600284808927) (w 0x13ba24bc461107d 0x87410f889d02aa 0x56402982da82ab 0x246048876c82b3)) (q (w 0xbae17582ef0819 0x4ce09d813307a5 0x13dc0a681f50225 0xad413f41f58fe6) (w 0x9fe42181870fe6 0x103631883c10c5d 0x144224cc4d90c41 0x61c0fa449f82b6)))) (q (q (q (w 0xd4150855283eb 0xae418f83170e0a 0xf041dd82c305d6 0x166c2ad82d10b7e) (w 0xa86195856b0692 0x85a11dc48d0475 0x89215cc0a1046e 0xb4606e82c38156)) (q (w 0x8f2175c2fd03f5 0x85c013814b039a 0xd12012c0250432 0x1eac0744027921a) (w 0x9bc3064317804e 0x8415243458cee 0xe842ef4021861e 0x198417b86088743))) (q (q (w 0x1da403942f789d6 0x86c255c0370943 0x3fe07f8306895b 0xe8438b88b109a5) (w 0xb0c066847d063e 0x9740f4846708d6 0x407483c10266 0x177c327864b0ca2)) (q (w 0xd242cd869f0016 0xdc18387190922 0xbf40fd82d1089e 0x135402180208017) (w 0x19416180e904ba 0x8400c82a48087 0x2fc17b82cd0043 0x11f402182c3019a)))))) (q (q (q (q (q (w 0x1da4256800b01fe 0x1c64248832b0ad6 0xb442278037060e 0x7ec33482fd03f6) (w 0x6dc3ea400b85fa 0x112422684ad0016 0x19ac34786668017 0xa9648e85f48087)) (q (w 0x19ac2fa822d0085 0x1124021c6630b32 0x92161c00b020e 0xb0c09382ad0156) (w 0x1fba012c00b00be 0xc3c18b82e709ba 0x203c38c82790922 0xdc2268449060e))) (q (q (w 0x106c005805f0006 0x7c00a873d05a2 0x93c3df81b702fe 0x1134248400b804a) (w 0x1f8c2a781b70d4e 0x75401b83070e32 0x2c10d82d10892 0x1fa412e8040802b)) (q (w 0x86c1188113002a 0xbf412780370016 0xa2005c44f004a 0x5614c83b701e6) (w 0x6cc0c481030501 0x41c005800302da 0x8422682f505e6 0x141c0f982bf0226)))) (q (q (q (w 0x28410a81270892 0x8dc00582b90246 0x3ac00a8396804b 0x84012829905ce) (w 0x7cc15f8509091e 0x112410a85070b3a 0xae40938123089a 0xc00280a1046e)) (q (w 0xafc07640158016 0x12fc25d83e703e6 0x1124226800b006e 0x19b2010c44f0f7e) (w 0x9631686670ff2 0xa61be82830099 0x12e40f982bf0049 0x1efc0108029058a))) (q (q (w 0x54224844f0016 0x18cc08286aa802b 0x12843f48073033e 0x2c00a821b006e) (w 0x8d407d40158892 0x5600180150246 0x178a010c56303a1 0x50c48040298002)) (q (w 0x113c00180fb042a 0x113418140418892 0x10401684b30412 0xaac175844f00ca) (w 0xf941b980b10eee 0x85c1fd8214805b 0x112422780b10eee 0xb842c184108083))))) (q (q (q (q (w 0x19b423b821b02b6 0x7ec3e480410c5a 0x79416a82f31106 0x113405d8665059a) (w 0x2c43bb8449000a 0xbf41f2883d06e6 0x1401688828083 0x104058877707ca)) (q (w 0xf9441e82ab00f2 0x82a00ac01500ca 0x1e54198808100fa 0x15ec36a402d83aa) (w 0x13638583668083 0x1ee202fc3770ffd 0x1ce14a836f0646 0x10f422f84b110d1))) (q (q (w 0x286177842e80f3 0xb8205dc41d09ad 0x1da435740eb845a 0x6fc18c846a81db) (w 0x163c2c884e90a36 0x4e422a84310912 0xaf4019801102ee 0x149c35081950756)) (q (w 0x1c641a4869f0fc6 0xf040f582ed060e 0x19c15482c68067 0x1d42079c9510012) (w 0xb6433440fb884a 0x16f40c582428287 0xac035416d8386 0x6263b3861c8057)))) (q (q (q (w 0x6ce2fa808f0e01 0xa8a0dfc20d0201 0x1b0c33441e58536 0x83603787c88413) (w 0x1432140c4810cd1 0x1443a24283806e 0xc9c33442958622 0x73e0e786688547)) (q (w 0xa22147c037051d 0x11840ef4289806e 0xaa6230833483bf 0x129a155c48d0cd1) (w 0xdc25442ad806e 0xafe19286688573 0x19a2161c461066d 0x11bc33442c5865a))) (q (q (w 0xb5601b845685a3 0x19a216cc037098d 0x123c33441d583aa 0x7660ec866885cf) (w 0xa2a0ebc1d70cd1 0x11843a3428b806e 0xbbe3d6866885d7 0x19a2179c03705f1)) (q (w 0x1e0c33442f58f92 0xbe601b87de85ef 0x19a2078c03701e1 0x218433443038f1e) (w 0xc5e4368668860f 0x174a18cc5c10cd1 0x228c334431f806e 0xc9601b87208647)))))))) (q (q (q (q (q (q (q (w 0x20ea193c46111dd 0xad4334432b88c2 0xcb64548668856b 0x19a2134c46104d1) (w 0xdc1ad43318886 0xcde2308508866b 0x19a21a4c03706c1 0x1bac334435b878e)) (q (w 0xdce394866886c3 0x19a21bec4610a49 0x1e9c33443a18e7a 0xf9641a8668878f) (w 0x1ab21fdc4c90cd1 0x1254334441188c2 0x107623084208837 0x19a2210c4610a89))) (q (q (w 0x2334334442f8eae 0xe1601b83848863 0x19a2221c7650cd1 0x1c7c33444558d96) (w 0x11be230873088af 0x4aa23bc6850cd1 0x1fcc334412b806e 0x123641386688903)) (q (w 0x19a2247c8430cd1 0xdc1c544918f8a 0xeae01b83aa8717 0x69224ac0370dfd) (w 0xdc1de41a5806e 0xf6e01b83da877b 0x12720f0c46103c1 0x118447a449d88c2)))) (q (q (q (w 0x129e47d86688943 0x21ebc46107ad 0x24b43344001806e 0x12b601b851e8953) (w 0x1ada258c461118d 0x11841d144b788c2 0xd461a886688747 0x19a2260c4611289)) (q (w 0x1bc33444c59262 0xb6e01b82da80df 0x19a2159c0370565 0x230433440ef81de) (w 0xed61da8668898f 0x19a207bc0f70cd1 0x1184097433f867e 0xee230803a825f))) (q (q (w 0x212a264c4611061 0xdc23844cb88c2 0x13362fe866888e3 0x19a2094c1290cd1) (w 0xdc2ca44d18dda 0x137e01b889089b3 0x7aa05ac0370169 0x118419c41eb806e)) (q (w 0x7ee0fd86688673 0x13e2125c24b0cd1 0x11841c344e188c2 0x19a401b8134870f) (w 0x82e1058668826b 0x20721a5c34b0cd1 0x118444144e588c2 0x5a601b816889cf))))) (q (q (q (q (w 0x19a227ac037116d 0xccc33440e381c6 0x15e23080568667 0x19a216ec46105b9) (w 0x10043344187830e 0xc2e01b830a8803 0xd5227bc0370fd1 0xdc1654355806e)) (q (w 0x5360a686688597 0x342211c4230cd1 0xdc0ac40d1806e 0x8ee11d866882b3) (w 0xa21d9c0370765 0xdc2d84029806e 0xa8601b82a089f3 0x3fe230803701fd))) (q (q (w 0x19a20fac1f50cd1 0x1cc334427f84fe 0xb6016866880e7 0x6ca019c0370065) (w 0x834334403788c2 0x83635586328367 0x13da230c22109ed 0x41c27d44fd84ba)) (q (w 0x116c1e0851489ff 0x142629382f08a0b 0x38e12583c501c5 0x92e30783350c19) (w 0x142e31883350c5d 0x6f428981ed02d1 0xb520f6c2f10a02 0x43c1e4416582ca)))) (q (q (q (w 0x18bc47286168793 0x414306450d8c62 0x14562d5833c8a27 0x241228bc1c306a9) (w 0x157c078451b8526 0xe0431a43b98772 0x60c1d78613063a 0x434088819711be)) (q (w 0xf9c23943818752 0x193433a864708be 0x11ce21e84470892 0x198c07887250769) (w 0x111c23981fd008e 0x10c21c0c43d0702 0x1ec22f86b90856 0x156423b837311ae))) (q (q (w 0x1b7425e83810546 0x10f4086811103fa 0x13141cb4373874a 0x66c38a43818862) (w 0x1c7404881590372 0x11c331812b0512 0x18b437186650c7a 0x149c2a781fd0c9a)) (q (w 0xa8c0b782f10a6a 0x112422284bd0702 0x135c0fe888f04ba 0x6e6223843d06e6) (w 0xe940c185310fe9 0x10f40dc818707f6 0x10f423c845e8373 0xdce36e828987fa)))))) (q (q (q (q (q (w 0x117c2fa8221090d 0xff41d2837306f2 0x22ba1b9c43d0dba 0xf6c23480bf062a) (w 0xf9c1fe850d0386 0x1c0c2ba847d03fa 0x10e4223844501e2 0x223c21e84d704ba)) (q (w 0x60c22f81b906e6 0x60e21e837309ae 0x19ba1b9c32f09ed 0x90c095872d128e) (w 0x14d428083730386 0x9740fe844505e2 0x6e40c1837d04f2 0x9e420e4183888e))) (q (q (w 0xff442941b98222 0x1c6c14488008703 0x3c42af80368513 0xdac41e83790c9a) (w 0xfec38d83ad0512 0xde13e8183087a 0xa2601b827d06f9 0x88c15c84870e49)) (q (w 0x134c23e80f10b6e 0x193215cc43d04fa 0x191c03783e70d4a 0x9c21d6c44910a6) (w 0x6740d2821d093e 0xeb426f85eb092a 0x3c42a785270aea 0xae433d867505e2)))) (q (q (q (w 0x60c0b781fd0986 0xa2426b803701ca 0xde223827d087a 0xda0d2c46d07a5) (w 0x98c1ed4037888a 0x1604153833c84fb 0x87c28784f10b56 0x6341504289843a)) (q (w 0xe7422486290e0a 0x10cc27b825d09ae 0x114c318862b0512 0x15d421e816f0986) (w 0x116c2cd80f10e06 0x66c42642a18306 0x114c219811d054f 0xa24078857502de))) (q (q (w 0x134c23e84670376 0x130c22982a104f2 0x1c0c2ba843d02de 0x112432042a181e2) (w 0x12bc041859e8573 0xeac0c783fd0107 0x15c06881530c9a 0x11f408e82b905fa)) (q (w 0x9e426b84d3073a 0xa841e0840d0cb6 0x1114251843d03fa 0xcbc27e40578306) (w 0x63e21e837d0372 0x34422f80830c99 0x42f284490702 0x135c1ce8659090e))))) (q (q (q (q (w 0x9e421e84d308fa 0x7e402f864c8107 0x17e32c843b062a 0x17dc02f84490c7d) (w 0x135c1ce80830442 0x15c317866f04f2 0x10f40fe818f088a 0x9f430640578306)) (q (w 0x31c144405f922a 0x1d3c11180c1088a 0x130c229826309b2 0xbc4280854f02de) (w 0x17c07887030aea 0x20e0c1803700ae 0x80a060c3c10c1d 0x10f4269847d088a))) (q (q (w 0x88c0608288818f 0x31c12e84f7088a 0x15d4381805f0106 0x114c02b81c301e2) (w 0x60c01b816f0986 0x17e1fa865680af 0x17a02bc44700ad 0x1992041c0370306)) (q (w 0x20e04184450766 0xec43a0819703b9 0x3060b88303080a 0x12f4060888f06e5) (w 0x60c08681fd088e 0x3060418057006e 0x3041fd82790c59 0x20e02b843d0106)))) (q (q (q (w 0x20c12e83fb0dc1 0x65c2198057087a 0x135c1fd81710a76 0xdc02b808304ba) (w 0xde086843d0306 0x115202bc0a71191 0x1f4c46b84c500f6 0x20e25982ea80f7)) (q (w 0xa2a060c2610785 0x52407c40c78446 0x436213850481a3 0x12c20a4c21b09ed) (w 0xbf436740b18162 0xb0a00cc07d0032 0x5be17e81fb0982 0x18ca02dc05b061d))) (q (q (w 0x4440ef4171829e 0xb340f5416b82d6 0xeac14d83cf061e 0x56c227866301a2) (w 0x199c332862d033e 0x234226806302de 0xadc057807d062a 0x1124055807d0012)) (q (w 0x8840a7874a82df 0x5be2fa816f0c3a 0x8e20c1c6e30051 0x15ac0ee809701ce) (w 0x178c30580f9033a 0x41c08182cd0cae 0x2204bc16f062a 0x1f404d809705be))))))) (q (q (q (q (q (q (w 0x25e0da807d82de 0x25c32687d901a1 0x6403e8315011a 0x1f61ff86c08033) (w 0xeac17882951179 0x8c400f817e812f 0xb5c2b7401f8222 0xd740c240d185be)) (q (w 0x4460b9851881cf 0xaac0fa88391079 0x93c089416f80de 0x63e02e8100830b) (w 0xb020dac0dd015a 0x10ba0dcc365068e 0x12220fcc4a707be 0x5de0bb819f0336))) (q (q (w 0x1c00281050969 0x122a064c0a50192 0x53a101c2f90a8e 0x19aa11cc64311b2) (w 0xa2630e827d87b2 0x14e02a805309d1 0x6540a982410a6d 0x1c40f3889d00a6)) (q (w 0x81410083af036e 0x188c2b48681080e 0x3c436382390512 0x80c12e845b06ea) (w 0xf4415d82ac83cf 0x7c0c2423987de 0x44c39384ec803f 0x83610684f6830b)))) (q (q (q (w 0xa3414581370391 0x21209bc54f0a02 0x142435741c984ba 0xa861e08678852b) (w 0x4043b4804f08e1 0xd8420d823c855b 0x20e0fb8082856f 0xd52077c3a301dd)) (q (w 0x641cd41c7838e 0x19ea0fbc2df1276 0x19f431086310816 0x7de06d81f68573) (w 0x217a15dc2a3072d 0x41430a42c1833a 0x1a82161c6610616 0xd2c10a42d788da))) (q (q (w 0x8216fc1d50742 0xb2c17980f908c6 0x912010c227011e 0x100a01ac243006a) (w 0x1412047c4d1029a 0x152c31140338066 0x199414a862c829b 0xd9c2738368844f)) (q (w 0x20604082a88487 0xa02122c37703e9 0x22b425f40998132 0x10d417a42818436) (w 0x12fc0a581e2852b 0x4419a42a98592 0x384368400f801e 0x13441fb86dc8023))))) (q (q (q (q (w 0x98409040e183ea 0x5461dc81508243 0xbc4164c199026d 0xb2e132869702b6) (w 0x6560ca82b10325 0x1472158c22d09b1 0x99416442eb89e6 0x18cc34188e70d2e)) (q (w 0x13e432b42f385e2 0x195c3ac84ea85eb 0xf6430f430b8cca 0x206419e432f8ce2) (w 0x98427885930b5e 0xcf6078870304be 0xcf409c813105ad 0x4c61e084f70866))) (q (q (w 0x138c050c1790141 0x53c114822b050e 0x73c117417981d2 0x69e0d3828e839f) (w 0x69a115c06f0489 0x20f40fa41a7843e 0xc1c070422f852a 0xc841b787b881c3)) (q (w 0xaac18382e8848b 0xc1c14e42958546 0x19da14ec2a30556 0xb9c3e642d786ae) (w 0xba623e816885cf 0x188c29983890c4d 0x4aa183c4990c42 0x922133c1bd04ce)))) (q (q (q (w 0x14040de81ed0706 0x30c0e341bd85e2 0xb4c0de810b079a 0x126428284130852) (w 0x47c08c83430ea6 0x76c09441198c3e 0xdb4010411f86c2 0x71e20b87368043)) (q (w 0x79a0edc3fd0531 0x7b6222844d03fa 0x83625581050419 0x12fc25d87dd0b3d) (w 0x8bc14e806e8493 0x244049875c845f 0x90414ec11d040e 0x1444018811085a7))) (q (q (w 0xf0a088c62f02ea 0x4440e18261053a 0x3a40d3814f03d2 0x149c17c8547033e) (w 0x3c438182f10a6a 0x86c11d84808223 0xa76074814f04ba 0xa041f380a105a9)) (q (w 0xbe42cb84c303fa 0x1932050c1e9033e 0x69c0a780a10222 0x151c26184a301d2) (w 0xddc12440a185f2 0x24404984e88493 0x8842fd82490c9a 0x81c0aa81590436)))))) (q (q (q (q (q (w 0x15a4321814d0b7a 0x7f405086710c66 0x1c0c17885350a4e 0x10d41fd40a181e2) (w 0x536074829d04ba 0x19340a681c70ce1 0x2840a183bf045e 0x15d420481fd089a)) (q (w 0xbaa050c1ed01e2 0x340b9815f00e2 0x16f410082050062 0x3608e81750a22) (w 0x16f412f81170785 0x3431781c304c2 0x692006c19f0506 0xf9c43c4031823a))) (q (q (w 0xa6c18a83d502d2 0x81c046836706ca 0x3c42ba82f10a6a 0x45e326807186ee) (w 0x19dc08885ff023a 0x53c3fc85bb0436 0x70c17c85470946 0x28605080248287)) (q (w 0x14440f4821f05a5 0x14d429381dd0866 0x76c25f414d85e2 0xa620afc37905ce) (w 0x5a641e8497048a 0x10ca050c4450141 0x112c05041a58352 0x14040b685548143)))) (q (q (q (w 0x5b6132854f0a6a 0x3020d4c1050bd1 0x53c07481a7043a 0x71e15086708183) (w 0x14520edc2210bed 0x7b638b850f038a 0x6544788173001e 0xfa41f68341043a)) (q (w 0x18c43198171023a 0x7f4317840d0a1a 0xbc429382f90a8e 0x28407887030aea) (w 0x47410d811682e3 0x19bc00685f90222 0x14d417c85470cf2 0x3c40b887030386))) (q (q (w 0x128c05082f10a4e 0x19e41ec85bb0cf6 0x3605082f90a8e 0x47424f82870b79) (w 0x1a32088c1c30256 0x46c21280c311b6 0x69c47881650216 0xcbc379819f029e)) (q (w 0x97c13081110ce2 0x56c28b812b04ba 0x7f40b881c3001a 0x149c17c85970a8e) (w 0x3626182f10a6a 0xc04027830f0c51 0x1e8c0ca829b059a 0x18cc31b811d0e6e))))) (q (q (q (q (w 0x149c317840d0c62 0x1d4c078857505e2 0x30e00680a10686 0x7f433c81430571) (w 0x3405082f90a8e 0x44416b410b8186 0x42c08bc1c302b6 0x149c29a800d0186)) (q (w 0x41c2f1400d85e2 0x9b40b240c38bea 0x40c437410b884e 0x151c0cf86a70566) (w 0x7f4101826305f2 0xebc08287688287 0x98c0a186110d02 0x19e20a1c1fd0406))) (q (q (w 0x70c17c85470182 0x134a060c0f10e06 0x1094274807505d2 0x13bc0b2811b005e) (w 0x69c35388f10d5e 0xbe42cb8547033e 0x145c0ad82f10a4e 0x4ac130825f04ba)) (q (w 0xb040d4402f8386 0xbc308844f0c86 0x3040ad812b04c6 0x149c1e581430946) (w 0x3426181c305e2 0x36012862d0142 0x7f413e84070419 0x98c246860a805f)))) (q (q (q (w 0x53c074821b04ba 0x34316866700eb 0x1124006c025005e 0x9c408e8948805f) (w 0x41418840c18c5e 0x130c0fe80c10b7a 0x14d411184f70002 0xebc0cd819905e2)) (q (w 0x35c006844701ca 0x30617c85470446 0x17742f080fb09ad 0x41403d806f0bce) (w 0x14a072c0a103fa 0x18f444e871d0122 0x3943268665008e 0x2840fe83c5005e))) (q (q (w 0xbc429a8527075e 0x97c12e83430ea6 0x13dc00080c112ae 0xbe00684470446) (w 0x35a060c0530e39 0x88c17c8547005e 0x7fc060402f8cd6 0x774095889d0382)) (q (w 0x30610e82f10a4e 0x1442072c81107e5 0x5ba07dc1570332 0x144c2f2411b852a) (w 0x16f400084d9023a 0xbc429a82f90a8e 0xa1c01a41438c5a 0x24c048814d09d2))))))))) (q (q (q (q (q (q (q (q (w 0x17e40aa80710c9a 0x149c08e8111040e 0x70c17885010a6a 0x1bca01ac2210436) (w 0x19bc2fb812b0206 0x70c0a18221006a 0x1c6017862d0142 0x7bc1fd8459085d)) (q (w 0x1c41b0811f03e2 0x3405081fd078a 0xbe0068447005e 0x7f415c81170c59) (w 0x14d429382f90a8e 0x1c6050802f05e2 0xa2c219826b054d 0x3c42ba82f90a8e))) (q (q (w 0x87410f884c8127 0x18dc08e80fb0126 0x114c318840d0c5e 0x15d41788527001a) (w 0x24e050802f01e2 0x19f4337803502d9 0x1c42518093022e 0xbc17885270a6a)) (q (w 0x66c0e540358142 0x10cc100820504d6 0x14d417c85470516 0x554100407185e2) (w 0x56402a80530e26 0x193422480910c92 0xd41e281fd00f6 0x3ec08e800d0a6a)))) (q (q (q (w 0x18b433e849f0336 0x19dc16d82f10a4e 0xb0c050802f1212 0x19dc24f819d0bda) (w 0xbc4293867d1212 0xbe31680a1005e 0x112433280c10c79 0xbc1708265001a)) (q (w 0x18b405082f90a8e 0x23a006c00d088e 0xd3c0d2402f8032 0x5e201ac6330bb6) (w 0x1fc19340538ff2 0x15605785290e46 0x1872036c06d0799 0x7941c5407b801a))) (q (q (w 0xe4433287c102b6 0x18b4333866b0cc6 0x1fe0788575089a 0x18c433c80530cdd) (w 0x22029c2f90b2e 0x1abc0ae862f00da 0x21402981e902e6 0x1da40c8872d0956)) (q (w 0x13c03080630342 0xbc4293844d00fe 0x53c10888f080c7 0x18c032807e80db) (w 0x2fc0db835480c7 0x2bc294807f8e46 0x1fe03f81008123 0x24e027806101d9))))) (q (q (q (q (w 0xa92029c0530cf5 0x28633386630b32 0x18b403f809d0122 0x19ac03d844d00a6) (w 0xd404e847080ff 0x13c03080930ed2 0x14c178852700fe 0x8f201ac44d00f6)) (q (w 0xbcc0918103091e 0x1b410c82150c22 0xd541d981b704c6 0xbc4293862d02b6) (w 0x2ac02983c5001a 0xd40558225017e 0x112403d844d00c6 0x14e0ce8470806b))) (q (q (w 0x482030c167044d 0x3a40a7852704be 0xd2031c19f05e2 0x56c0314035889e) (w 0x18e00686650cce 0x16a03fc32310e1 0x6404780e701a2 0x42a00cc0150252)) (q (w 0x10640fa405b83d2 0xb141044091914e 0x540fb800903ae 0x30612e83248127) (w 0x1fe049807f0999 0x46416681470c35 0xc741d581eb0c02 0xc1c2998621033e)))) (q (q (q (w 0x24e00686230932 0x13c00480a50821 0x1f4408a8507032a 0x7dc333814f0436) (w 0x149c04983c9002a 0x1932068c03505e2 0x90402780ff00aa 0x141c478819508fa)) (q (w 0x3a410d87d1022a 0x24c1e48015029e 0x34401a82f10a4e 0xcf40bb806880ab) (w 0x4cc17681bd0436 0x71c28281eb0262 0x19c432e88e70cf2 0x15d43a980d100aa))) (q (q (w 0x128c17880f10686 0xd4316844d0126 0x42202ac0250986 0x1ec400c83770196) (w 0x12a40578009011e 0x9401a801500fe 0x15422683c500f6 0x13c36d86e88033)) (q (w 0xd60a784710436 0x18b200cc44f0031 0xd4178405580c6 0x182a01ac19f014a) (w 0x62034c5e3020a 0xca445740198892 0x144034407f8dba 0xbc4074847104c6)))))) (q (q (q (q (q (w 0x53a034c0af033e 0x3a4131860b0346 0x4540828304811f 0x18f433383c90fa2) (w 0x24e006861d0032 0x24c1e5844b00c5 0x98c305808f0cd6 0x53c07485270436)) (q (w 0x18b4333802505e2 0x23e06d892680c7 0x187403484ff0141 0x6431e862d001a) (w 0x92034c66b0cce 0x199c316806300ea 0xf2c02a402580d2 0x96012844b004a))) (q (q (w 0x90c25b80230655 0x15600c80af07ba 0xddc03e804d042d 0x11fc020404d846e) (w 0x19b407585f48083 0x5da031c62d0cd6 0x111401240698452 0x35c034831c80eb)) (q (w 0x18b426181470c16 0x227c19d829080d3 0x99416c84650472 0x19b4133847f0d2e) (w 0x104c16682cf00d2 0xe44332857302b6 0x18b431e866b0cc6 0xbe42e185b30a8e)))) (q (q (q (w 0x1c0c22d859b0d3e 0x1a603a801901e2 0x11141c888dd0cc9 0x94316863d0cae) (w 0x1a400c845b0b36 0x182034c025088e 0x54203ec051088a 0x178a049c0f90ac6)) (q (w 0x9431e810500fa 0x144029407d8032 0x4c430740518bc6 0x28600c863c80a7) (w 0x12ec3df81f303c1 0xb72065c0250d36 0x1042068c39b0baa 0x103423540838106))) (q (q (w 0x86c10a81b7070a 0x20c41c840f09ee 0xd9c18a838f107a 0x14a401185b9017e) (w 0xf7413483270656 0x1ec03e8025015e 0x6403480f10e06 0x10cc0c5838a8107)) (q (w 0x1f44068821b059a 0xf9c097884511c6 0xa7c28583d1022a 0x1a7c317840d0c62) (w 0x23a2068c64d08b6 0x85c3e884a1013a 0x1364029860c81b7 0x116c2cd82f90a8e))))) (q (q (q (q (w 0x198c1c888d480a7 0x86c06d80e7822a 0x130c05080d100a6 0x116c34f84a308a6) (w 0x346326802500ea 0x85c04680b50cc5 0xa7c12540b58436 0x39c05a40db8c1a)) (q (w 0x86c065836b0c7a 0x1934068840f09ee 0x6422d869f0106 0x1a403e807b00ea) (w 0xdac04680928107 0x2d600c80cb042e 0x114c10d80530c59 0x159a029c4a3004a))) (q (q (w 0x2341318215036e 0x454316809301b6 0x140406580b506d6 0x13da05ac01905e2) (w 0x2d410d80531272 0x20c02a864d0142 0x1ec034807d00ea 0x182029c025088e)) (q (w 0x2340808105009e 0x193407c856303a2 0x24a415d83150b32 0x14c01284450752) (w 0x18a02ac0cf0206 0x15408182f90a8e 0x56c164831c80ab 0x18b4305866504c6)))) (q (q (q (w 0x154012800d088a 0x17d202ac05305e2 0xac410d83851102 0x182c06b805f04c6) (w 0x151c335862d00fa 0x15602a807b05f2 0x17e2078911048d 0x2bc151833111fd)) (q (w 0x100411a84a680c3 0x1992031c4910752 0x18c33680698596 0x111400681030c5a) (w 0x9422384bd00c2 0x64029805500f6 0x8ec10d80d680c7 0x12f4030827f074a))) (q (q (w 0xbe42a38019088e 0x154012805300f6 0x242409b406180c6 0x940298445001a) (w 0x103c0ee819900d2 0xbc4031862d00c2 0x940298445001a 0x18e048812880c3)) (q (w 0x1b6425e83030999 0x38c00c811b0556 0x9402a8053088a 0x1a402f401980f6) (w 0xbc4280862d0032 0x14c222800d00fa 0x8fc006c061004a 0x960e6800c8033))))))) (q (q (q (q (q (q (w 0x32029c2750019 0x58c006405584e6 0x18606e800c80bf 0x32034c0d90019) (w 0x3340064075849a 0x1f606a800c80f7 0x32041c2530019 0x964006409184ae)) (q (w 0x2d612a800c8143 0x32065c27b0019 0x75400640cd84b6 0x3460ec800c819f) (w 0x3206ac1d30019 0x9e400640d782c2 0x36e13b800c81b3 0x3206ec6e70019))) (q (q (w 0xbdc00640e385de 0x3ae415800c81cf 0x32076c8470019 0xad400640fb8a56) (w 0x446196800c8217 0x3208bc1af0019 0x14b40064095812a 0x47e393800c8233)) (q (w 0x32090c5b50019 0xf94006412b878e 0x4c6221800c825f 0x32099c4570019) (w 0xb1c006413787ae 0x53635a800c8287 0x320a8c79f0019 0x21440064155867e)))) (q (q (q (w 0x56e265800c82b3 0x320b0c47b0019 0x105400640d381a6 0x596241800c82c7) (w 0x320b3c39f0019 0xd3400640c5818a 0x5be172800c82db 0x3206fc0df0019)) (q (w 0xce400641718e1e 0x5de1ac800c82e7 0x320bcc1fb0019 0x93c006418b87e2) (w 0x5fe0bf800c832b 0x32024c0490019 0x82c006419984a2 0x6861a5800c8337))) (q (q (w 0x320d1c4e50019 0x84c00641a58f42 0x6a6199800c834f 0x320d7c4230019) (w 0x2c006402d805a 0x6f61a8800c8017 0x320e0c4c70019 0x3bc00641c3871a)) (q (w 0x3ce079800c81df 0x320e3c9170019 0x230c006401f803e 0x6d60da800c8397) (w 0x320e6c5430019 0xb7c0064185830a 0x36008800c83a3 0x2ea008c01900e1))))) (q (q (q (q (w 0x6606581470752 0x189a038c30d0cd9 0x186205dc61f021a 0x32e30f861b1266) (w 0x2061b288710101 0xc7c1e884a50691 0xb41e0869f0636 0x195c1e2866508b6)) (q (w 0x4363268663053e 0x44a00cc0190231 0x188a02ac05501b6 0x188205dc6210176) (w 0x87410040cb8196 0x55c07240db8376 0x3960ba82db0272 0x64208cc11d0755))) (q (q (w 0x13c09cc45b06ea 0xce0198334828f 0xebc219813b03d9 0x2394381800f031a) (w 0xcc0ab80f10aea 0xbc429a811d01b6 0x71400984f2801f 0x39411186b3040a)) (q (w 0x3c0c9819f113e 0xbc429a852701b6 0x239415e803302ba 0x47419a80f10aea) (w 0x8d4092817e801f 0x10dc171846e8027 0x36e00f805f01da 0x56202fc05f0399)))) (q (q (q (w 0x2a605480eb07c6 0x53c074859700b5 0x14c14b40e585f2 0xe6c02280cc80a7) (w 0x43c27040ed890a 0x4760bf8873025a 0x4b60fb81c702a1 0x54c004817100d9)) (q (w 0x71c074825d0106 0x20e2dd85f480db 0x199c178854f0c3a 0x13240da80088277) (w 0x90a0abc061034e 0x19340548009055e 0x4c06287e102ae 0x41c09d40a98896))) (q (q (w 0x199a054c0a902af 0x56605a825d01d2 0x199c178854f0105 0x12cc06c88748107) (w 0x3ec0b28081003e 0x2bc24d85290242 0x55c228864d0286 0x77c08b40818152)) (q (w 0x422054c003000a 0x112c0b380090926 0x13ea07dc013018a 0x1644a640818102) (w 0x55e0048121820e 0x4e412e815302b5 0x404027819f01d2 0x1c33381171196)))))) (q (q (q (q (q (w 0x20a054c0a902ae 0x2fc03082ff020e 0x3e42b583530152 0x1240c7408389f6) (w 0x2a60b381170012 0x242c10d86a70ccd 0x31422580a900fa 0x51c08040a98026)) (q (w 0x45c0b6804902a6 0x4c062844b01f6 0x1f423a890a81f7 0x314054876901f6) (w 0xbc42a780830026 0x20e040844b00a6 0x23c2054c1530181 0x54c33380c1808e))) (q (q (w 0x3ee17885270346 0x2440cc8153028d 0x67c1a0811784ba 0xbc42a780fb0cce) (w 0xbc429380c081f7 0x54c474815a8183 0x53c12e821b0182 0x153c08386670682)) (q (w 0x20c040835305e2 0x124080408189f6 0x199a060c16100b2 0x1b6178852700da) (w 0x30403680ab031d 0x306041808108a2 0x1a403080db01b9 0x1b40e4817681b7)))) (q (q (q (w 0x17c00f406d88a2 0x114406d80c100da 0x1bd202fc0830102 0xd040a7866d00b6) (w 0x153c3338105033e 0x128c17882f90b2e 0x16e22583cb00be 0x1b60a8816b0345)) (q (w 0x3a202dc05b09f5 0x206333819f022e 0x199202dc05b01f5 0x1c40744083877a) (w 0x30603d866700e3 0x199a02dc05f00b6 0x13c0578471033e 0x23c433340db8a52))) (q (q (w 0x5340a98855022a 0x40402480cd016a 0x47a07dc10500b2 0x97404880b501ae) (w 0x153c07d8769051a 0x4c00482f10a4e 0x13d2009c05b00be 0x29406482150436)) (q (w 0x63c156409181aa 0x24400980a58156 0x16c02f82f10a9e 0x5fc3de83368027) (w 0x13d4080821b0092 0x2427d810500b2 0x4c178854f0122 0xbc4052805f00b6))))) (q (q (q (q (w 0x63c27d401380b6 0x17c060801280b7 0x19b407286648027 0x246227801280bf) (w 0x113402981df02b1 0xe4c2f740a58026 0x13d411085ff0bf6 0x1da402383aa8193)) (q (w 0x27c05d80c9020a 0x68c3d8817302a6 0x4c178854f0012 0xc206ac0a50122) (w 0x1bd41e0861d0a06 0x2cc05b8103068a 0x86c00487b102e6 0x3540ab80850956))) (q (q (w 0x2040488013014a 0x54402981de8063 0x113405d4081889a 0x12ac08c81da814b) (w 0x29406481050ed2 0xbc42a781a302a6 0x14112809b0102 0x4c04880310006)) (q (w 0x20605684b08063 0x135c013801709b9 0x9740b7815b0302 0x194034866701d2) (w 0x1f4226805303be 0x3fc0ff861c804f 0x1af40a9847d0756 0x12ac12e816f02b6)))) (q (q (q (w 0x77c0138769010a 0x1f42268053089e 0x18406e80810c9a 0x1822013c0130062) (w 0x10fc074866104de 0x193401386f90cce 0x1ec05f80130102 0x9e01880dd00c2)) (q (w 0x282018c44d0259 0x45410788f102a6 0x86c004817f0f62 0x3a40a7803504ba) (w 0x199c1788527002a 0x5406e80270026 0x199a009c013004e 0x9e00980158512))) (q (q (w 0x1c08380670129 0x8b418980c2800f 0x4c0a7863d0cd6 0xd400440658cce) (w 0x2742cc86fa806b 0x36c01a87b1011a 0x4c07c82f10ac6 0x199c01380650062)) (q (w 0x2ac112805a8027 0x2a009c0270026 0x1f400480650162 0x9c009806900c2) (w 0x6b422e81e28017 0xe9c0b4401380d6 0x422013c4470032 0x27c15480270026)))))))) (q (q (q (q (q (q (q (w 0xe6c0b1810106be 0x11401c803d05ba 0x4e00581a30012 0xd8a018c1530345) (w 0x14d430e85f5008e 0x23404f803585e2 0x4c0058447096e 0x17941de85e6807b)) (q (w 0x32c04b819d0bba 0x5cc09084470062 0x19341a187530012 0x4e0058013007a) (w 0x111c0df844501d5 0x20c3314031814e 0x1114223863d0c3a 0x2c00980310c9a))) (q (q (w 0xf60b980088027 0xc3202dc4470015 0x31c00785e3020a 0x198c1c886650a7e) (w 0x153c02d866b0c3a 0xf601e801305e2 0x19ac30e80210be9 0xf400380310c9a)) (q (w 0x2a003c00b0026 0xc0368013888a 0x117a003c007000a 0x1fc09e84cf0f4a) (w 0x111c05785291282 0x13dc116866a8043 0x70c04e80490bea 0x8409b803b0202)))) (q (q (q (w 0x3bc006825d01b2 0x1a8a006c0df0012 0x40407981090172 0xc055818f0992) (w 0x1c0058019001a 0x132006c01301be 0xdc43364019888e 0x3d408480190cd6)) (q (w 0x3bc0b1825d073a 0x14a4004808f007e 0x17d200cc0df015e 0x124335866d0082) (w 0x40412e81c3013a 0xb7409b80ef008a 0x6606f80190992 0x9c02a887701a5))) (q (q (w 0x1102010c195003e 0x8f43bc87a5027a 0x1dc010851b06fe 0x9435180b90212) (w 0x54408080f30642 0x2ac0c784850992 0x37c00680190006 0x3600980070016)) (q (w 0x193a00cc0af096d 0x24c0a986510066 0x8608a808d0396 0x136c0db80ff0c99) (w 0x5fc25c847d0042 0xffc34d823506d6 0x8622380c50986 0x18f4013c10d0cd5))))) (q (q (q (q (w 0x2400c80210063 0x1e200cc44702ce 0x5fc06c81cd02f6 0x1c0c1c38027003e) (w 0x7400d824301e2 0x2ac0a88101036e 0x59c22380190006 0x2bc22384b68033)) (q (w 0x8422381428043 0x86003800d0016 0x1f8408980d70199 0x1441c340278092) (w 0x4040db81c700b2 0x3c438180270e46 0x474118823505e2 0x4c0068019088e))) (q (q (w 0x66010800b000e 0x64013c4470061 0x1c009800d0042 0x86c01440198016) (w 0x6c121802702fe 0x2ac0c78101003a 0x4c0068019000a 0x2a002c00b000e)) (q (w 0x3a002c0050892 0x130c33286630782 0x1be417a40078c3a 0x2fc030807b000e) (w 0x36185864c800f 0x14009805b000d 0x3e03c801e800f 0x108426a83eb0371)))) (q (q (q (w 0x9403a8165093a 0x18412180230432 0x2bc03e80690012 0x3c0d581088033) (w 0x2c00c801f009a 0x86403a816500f6 0x2403082430046 0x3e057807d00d2)) (q (w 0x253c1dd879d0c11 0x15ac2a780870dea 0x1be407c82f109ee 0x240b2821b001e) (w 0x1f403d8069017e 0x4c003800500c2 0x15ac006400780b6 0x2fc009800701f2))) (q (q (w 0x2c224800500c2 0x13dc02585ec800b 0x1e10d80018002 0xaac0fc888b0801) (w 0x3600280e08017 0x3e230826d0021 0x112c2e287e1035d 0x1406781610382)) (q (w 0x1843f0819a8023 0xe540bb4013800a 0x13c054401980ae 0x3dc08080b5019a) (w 0x112c333819f037e 0x199c00c80c1000a 0x66002844b045e 0x112c00dc1890069)))))) (q (q (q (q (q (w 0x79a00cc0190c9a 0x55200cc0190896 0x1ac07e805900ba 0x13ec217814b028a) (w 0x10b408982fb07f2 0x340d9806f030e 0x3600282ab00a6 0xe7437c80610575)) (q (w 0x178c082830d0612 0x199c332866d0626 0x18f400c800d000a 0x199a006c01908a2) (w 0x2c10d801d829e 0x64006800500a6 0x360cf805e8017 0x199c00683cb08a1))) (q (q (w 0x2e00c84a30016 0x199c00585f1029d 0x19b4110800e8017 0x142fa861d008e) (w 0x14223811b001b 0x3c00d864c801f 0x2a007c00b088e 0x11c1004019888a)) (q (w 0x14d412e816f036e 0x111c01b82f109ee 0x6c223800c8037 0x3c2f880190c3a) (w 0x524097400b8016 0x140628125001b 0x43c0d8802a801f 0x3c1db82850526)))) (q (q (q (w 0x4243c6812b078a 0x3b40b182bf01ea 0x1143f3803904ba 0x69400180e302fa) (w 0x33c03080130386 0x23c2001c0050016 0x151c0c2869102a6 0x39c35381150246)) (q (w 0x107c1ee86670012 0x7040678161015e 0x112c021844b000a 0xada007c00b0022) (w 0x85403e88d1027e 0x6f4057815101ce 0x46002800b019e 0x4bc0e881250315))) (q (q (w 0xb41e2801d0436 0x14005800f0022 0xc3409a400f8006 0x662a4860b0cae) (w 0x2fc03d821b051e 0x199c0cd8215033e 0x1433680cf015e 0x86c00c84f48037)) (q (w 0x66c10a80bf00f6 0x3c002866d019e 0x3200cc00b0006 0x9740b083c507c2) (w 0x6405581a10fc2 0x33c007801b005a 0xe00180050016 0x69402286b90731))))) (q (q (q (q (w 0x42c03080130386 0x441e2812b005a 0x2c0678445088e 0x12cc45a400d800a) (w 0x23440d4812b06b6 0x39c10a807d0012 0x33c0de80af02a2 0x65c256400f800a)) (q (w 0x21540a0806b022a 0xedc084814d0526 0x97415f816301ea 0x5f402287e70072) (w 0x70c0d280ed02a6 0x1406780610026 0x2c001800d088a 0x4425e802c8023))) (q (q (w 0xc0068445001e 0x4ea001c0050016 0x1400182fd02f2 0x1342001c0030892) (w 0x4a418b837b07fa 0x8aa005c003000a 0x3440318377005e 0xc00283610252)) (q (w 0x55404d8224801b 0x13fc001400f83ee 0x1840074011889e 0x42007c003000a) (w 0x113427f4011888e 0x3c00640138006 0x4400983c508a2 0x3e0838002801b)))) (q (q (q (w 0x52009c1030005 0x1c4406400d801a 0x3c00680850026 0x140058062801b) (w 0x4e222800c8017 0x46c15581330015 0x5c4a1400b800a 0x22c00384bf017a)) (q (w 0xddc039809906ce 0x3c001809f0206 0xf1400580050222 0x1e00680130022) (w 0xdac31e80890cc5 0x1dec18a82d10976 0x3c42af8061029a 0x11f418682d8802b))) (q (q (w 0x5417386f90632 0xd0c10d86df02be 0x1408880030002 0x2c003866d0c9a) (w 0x440068013078a 0x60018103001e 0x1124000800f0305 0x13f40984001801a)) (q (w 0x2e4051802d078a 0x2408981a9024e 0x18403e821b0466 0x66c10a81cf00d2) (w 0x4067809d01ce 0x3000a 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h31 h32 h40 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1363 u31 31) u59 59),Z2693,Z3944⟩,⟨(R u65 Z450 65),(R Z1549 u96 96),Z2968,Z4163⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1971,Z3339,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2276,Z3800,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1400 32),(R u119 Z2742 119),Z4045⟩,⟨Z546,Z1765,(R Z3017 u114 114),Z546⟩,⟨(R Z941 u17 17),Z2091,Z3538,(R Z941 u17 17)⟩,⟨(R u23 Z1192 23),Z2361,Z3835,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1452,(R Z2804 u114 114),Z4109⟩,⟨Z628,(R u98 Z1827 98),(R Z3123 u128 128),Z628⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3596,(R u82 Z999 82)⟩,⟨Z1247,Z2499,Z3868,Z1247⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1502 32),Z2912,Z4132⟩,⟨Z664,Z1898,(R u63 (R u32 Z3268 32) 63),Z664⟩,⟨Z1057,Z2211,Z3721,Z1057⟩,⟨(R Z1286 u81 81),(R u119 Z2633 119),Z3908,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1369,Z2700,Z3951⟩,⟨(R Z509 u66 66),(R u32 (R Z1628 u31 31) 32),(R Z2990 u50 50),(R Z509 u66 66)⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1997,Z3446,(R (R (R u80 Z829 80) u96 96) u112 112)⟩,⟨Z1126,(R Z2300 u61 61),Z3806,Z1126⟩⟩,⟨⟨Z176,(R u32 Z1407 32),Z2757,Z4053⟩,⟨Z554,Z1789,(R Z3093 u59 59),Z554⟩,⟨(R (R Z964 u81 81) u87 87),Z2103,Z3553,(R (R Z964 u81 81) u87 87)⟩,⟨(R u32 Z1202 32),Z2365,Z3841,(R u32 Z1202 32)⟩⟩,⟨⟨Z276,(R (R Z1473 u31 31) u61 61),(R u127 (R u119 Z2840 119) 127),Z4113⟩,⟨(R u79 Z645 79),(R u98 Z1841 98),(R Z3201 u61 61),(R u79 Z645 79)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3615,(R u82 Z1009 82)⟩,⟨(R Z1259 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3880,(R Z1259 u17 17)⟩⟩,⟨⟨Z353,Z1510,(R (R Z2935 u59 59) u61 61),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z694 u16 16),Z1905,Z3317,(R Z694 u16 16)⟩,⟨(R (R Z1071 u81 81) u87 87),(R (R Z2222 u111 111) u123 123),Z3735,(R (R Z1071 u81 81) u87 87)⟩,⟨(R u18 Z1299 18),Z2652,Z3914,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1388 u95 95),(R (R Z2724 u55 55) u61 61),Z3957⟩,⟨Z528,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2995,Z528⟩,⟨(R u82 Z910 82),(R u40 Z2017 40),Z3491,(R u82 Z910 82)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2311,Z3813,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1424,(R Z2779 u50 50),Z4060⟩,⟨Z558,(R Z1794 u97 97),Z3112,Z558⟩,⟨(R u18 Z971 18),(R Z2112 u97 97),Z3575,(R u18 Z971 18)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z2377 u112 112),Z3854,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R u23 Z310 23),Z1490,(R u119 (R Z2855 u87 87) 119),Z4119⟩,⟨Z652,Z1866,(R (R Z3224 u125 125) u128 128),Z652⟩,⟨Z1021,(R u98 Z2163 98),Z3620,Z1021⟩,⟨Z1268,(R (R Z2615 u55 55) u59 59),Z3884,Z1268⟩⟩,⟨⟨(R u1 Z420 1),Z1525,Z2958,Z4154⟩,⟨Z707,(R u98 Z1936 98),Z3324,Z707⟩,⟨(R u18 Z1077 18),Z2253,Z3765,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),(R Z2671 u50 50),Z3923,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R u119 Z2730 119),Z4038⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3004,Z542⟩,⟨(R u23 Z924 23),Z2074,Z3498,(R u23 Z924 23)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z2326 u111 111) u125 125),Z3829,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R u65 Z226 65),Z1436,Z2789,Z4103⟩,⟨(R u80 Z610 80),(R u40 (R u34 Z1800 34) 40),(R (R Z3119 u123 123) u128 128),(R u80 Z610 80)⟩,⟨(R u18 Z983 18),Z2117,Z3591,(R u18 Z983 18)⟩,⟨Z1236,(R u63 Z2394 63),Z3861,Z1236⟩⟩,⟨⟨(R u79 Z328 79),(R Z1498 u125 125),(R u119 Z2886 119),Z4127⟩,⟨(R u79 Z658 79),Z1886,(R u63 Z3235 63),(R u79 Z658 79)⟩,⟨(R u23 Z1037 23),(R Z2195 u59 59),Z3641,(R u23 Z1037 23)⟩,⟨Z1280,(R u119 Z2621 119),Z3901,Z1280⟩⟩,⟨⟨(R u65 Z443 65),Z1535,(R Z2962 u123 123),Z4158⟩,⟨Z722,(R u98 Z1949 98),Z3331,Z722⟩,⟨(R u18 Z1094 18),Z2265,Z3791,(R u18 Z1094 18)⟩,⟨(R u82 Z1331 82),Z2682,Z3935,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),(R Z2696 u114 114),Z3945⟩,⟨(R u65 Z452 65),(R Z1550 u96 96),Z2969,Z4164⟩,⟨(R u80 (R u79 Z804 79) 80),Z1973,Z3341,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1113 82),Z2294,Z3801,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1401 32),(R Z2751 u125 125),Z4046⟩,⟨Z548,Z1777,Z3071,Z548⟩,⟨Z951,Z2093,Z3539,Z951⟩,⟨(R u32 Z1197 32),Z2362,Z3837,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),(R Z2805 u114 114),Z4110⟩,⟨Z637,(R u98 Z1828 98),Z3177,Z637⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3602,(R u82 Z1000 82)⟩,⟨Z1248,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873,Z1248⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1503 32),Z2922,(R (R Z4135 u48 48) u112 112)⟩,⟨Z669,(R Z1900 u97 97),(R u63 Z3269 63),Z669⟩,⟨Z1058,(R (R Z2217 u111 111) u123 123),Z3722,Z1058⟩,⟨Z1288,(R u119 Z2639 119),(R (R Z3909 u48 48) u112 112),Z1288⟩⟩⟩,⟨⟨⟨Z88,Z1370,Z2710,(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z510 u66 66),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z2991 u50 50),(R Z510 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u119 Z2000 119),Z3451,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u23 Z1130 23),(R Z2302 u61 61),Z3808,(R u23 Z1130 23)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1412 32),Z2767,Z4055⟩,⟨(R u79 Z555 79),Z1790,(R Z3094 u59 59),(R u79 Z555 79)⟩,⟨(R (R Z965 u81 81) u87 87),Z2106,Z3559,(R (R Z965 u81 81) u87 87)⟩,⟨Z1224,Z2374,Z3847,Z1224⟩⟩,⟨⟨Z281,Z1478,(R u127 (R u119 Z2843 119) 127),Z4114⟩,⟨(R u79 Z646 79),(R Z1850 u104 104),Z3220,(R u79 Z646 79)⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3616,(R u82 Z1010 82)⟩,⟨(R Z1260 u17 17),Z2594,Z3881,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z402 u104 104),(R u32 Z1513 32),(R (R Z2938 u59 59) u61 61),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u80 Z698 80),(R u40 (R u34 Z1906 34) 40),Z3318,(R u80 Z698 80)⟩,⟨(R (R Z1072 u81 81) u87 87),Z2223,Z3739,(R (R Z1072 u81 81) u87 87)⟩,⟨(R u18 Z1302 18),Z2653,Z3916,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨Z532,(R u98 Z1735 98),Z2997,Z532⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u40 Z2021 40),Z3493,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2320,Z3817,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1428,Z2781,Z4061⟩,⟨Z562,(R Z1795 u97 97),Z3113,Z562⟩,⟨(R u18 Z972 18),(R Z2114 u97 97),Z3577,(R u18 Z972 18)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z2378 u112 112),Z3858,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨(R u23 Z316 23),(R (R Z1495 u95 95) u125 125),Z2859,Z4120⟩,⟨Z654,Z1872,(R (R Z3225 u125 125) u128 128),Z654⟩,⟨Z1023,Z2170,Z3632,Z1023⟩,⟨Z1273,(R (R Z2616 u55 55) u59 59),Z3885,Z1273⟩⟩,⟨⟨(R u1 Z423 1),Z1532,(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨(R u80 Z710 80),(R u98 Z1937 98),Z3325,(R u80 Z710 80)⟩,⟨(R u18 Z1081 18),Z2257,Z3786,(R u18 Z1081 18)⟩,⟨(R u82 Z1323 82),(R Z2673 u50 50),Z3924,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2733,Z4040⟩,⟨(R u79 Z543 79),Z1746,(R Z3013 u114 114),(R u79 Z543 79)⟩,⟨(R u23 Z934 23),Z2076,Z3517,(R u23 Z934 23)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z2328 u111 111) u125 125),Z3830,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1441 u96 96),Z2793,Z4104⟩,⟨Z611,(R u34 Z1801 34),(R (R Z3120 u123 123) u128 128),Z611⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3593,(R u18 Z985 18)⟩,⟨Z1239,(R u63 Z2396 63),Z3862,Z1239⟩⟩,⟨⟨Z330,(R (R Z1499 u95 95) u125 125),(R u119 Z2889 119),Z4128⟩,⟨(R u79 Z659 79),Z1887,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u79 Z659 79)⟩,⟨(R u23 Z1038 23),(R Z2196 u59 59),Z3684,(R u23 Z1038 23)⟩,⟨(R Z1282 u81 81),Z2623,Z3902,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),Z1536,(R (R Z2964 u123 123) u125 125),Z4160⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1950 98),Z3333,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1103 82),Z2269,Z3792,(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),Z2683,Z3936,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),(R Z2697 u114 114),Z3949⟩,⟨Z471,(R Z1552 u96 96),Z2971,Z471⟩,⟨(R u80 (R u79 Z805 79) 80),Z1976,Z3382,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1119 82),(R Z2297 u61 61),Z3803,(R u82 Z1119 82)⟩⟩,⟨⟨Z139,Z1402,Z2753,Z4048⟩,⟨(R u79 Z550 79),Z1780,Z3085,(R u79 Z550 79)⟩,⟨Z952,Z2096,Z3540,Z952⟩,⟨(R u32 Z1199 32),Z2363,Z3839,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R u127 (R u119 Z2834 119) 127),Z4111⟩,⟨Z638,(R u98 Z1839 98),Z3195,Z638⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3613,(R u82 Z1007 82)⟩,⟨Z1251,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3874,Z1251⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1504 32),(R (R Z2933 u59 59) u61 61),(R (R Z4136 u48 48) u112 112)⟩,⟨Z671,(R Z1901 u97 97),(R u63 (R u32 Z3271 32) 63),Z671⟩,⟨Z1069,(R (R Z2219 u111 111) u123 123),Z3724,Z1069⟩,⟨(R u18 Z1290 18),(R Z2644 u123 123),Z3912,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1375,(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨Z512,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2992,Z512⟩,⟨(R u82 Z906 82),(R u119 Z2003 119),Z3452,(R u82 Z906 82)⟩,⟨(R u23 Z1132 23),Z2307,Z3809,(R u23 Z1132 23)⟩⟩,⟨⟨(R Z193 u66 66),(R u32 Z1413 32),Z2768,(R (R Z4056 u48 48) u112 112)⟩,⟨(R u79 Z556 79),Z1791,(R Z3096 u59 59),(R u79 Z556 79)⟩,⟨(R (R Z966 u81 81) u87 87),Z2109,Z3572,(R (R Z966 u81 81) u87 87)⟩,⟨Z1227,Z2375,Z3848,Z1227⟩⟩,⟨⟨(R Z299 u66 66),Z1479,(R u127 (R u119 Z2846 119) 127),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u79 Z647 79),Z1852,Z3222,(R u79 Z647 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3617,(R u82 Z1011 82)⟩,⟨Z1262,Z2598,Z3882,Z1262⟩⟩,⟨⟨Z406,(R u32 Z1515 32),Z2946,(R (R Z4140 u48 48) u112 112)⟩,⟨(R u80 Z700 80),(R u34 Z1911 34),Z3319,(R u80 Z700 80)⟩,⟨(R (R Z1075 u81 81) u87 87),Z2233,Z3756,(R (R Z1075 u81 81) u87 87)⟩,⟨(R u18 Z1306 18),Z2654,Z3917,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1390 u95 95) u123 123),(R u119 Z2727 119),Z3960⟩,⟨(R u79 Z539 79),(R u98 Z1736 98),Z2998,(R u79 Z539 79)⟩,⟨Z917,Z2064,Z3495,Z917⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3823,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1429,Z2787,Z4063⟩,⟨(R u80 Z597 80),(R Z1796 u97 97),Z3117,(R u80 Z597 80)⟩,⟨(R u18 Z974 18),(R Z2115 u97 97),Z3579,(R u18 Z974 18)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z2379 u112 112),Z3859,(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1496 u95 95) u125 125),Z2872,Z4123⟩,⟨(R u79 Z656 79),Z1880,(R (R Z3226 u125 125) u128 128),(R u79 Z656 79)⟩,⟨(R u23 Z1025 23),(R Z2191 u59 59),Z3635,(R u23 Z1025 23)⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),Z3886,Z1274⟩⟩,⟨⟨(R u1 Z424 1),Z1533,(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨(R u80 Z713 80),(R u98 Z1938 98),Z3327,(R u80 Z713 80)⟩,⟨(R u18 Z1083 18),Z2258,Z3787,(R u18 Z1083 18)⟩,⟨(R u82 Z1325 82),Z2678,(R (R Z3931 u48 48) u112 112),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1395 32),Z2736,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u79 Z544 79),Z1752,(R Z3015 u114 114),(R u79 Z544 79)⟩,⟨(R u23 Z935 23),Z2080,Z3524,(R u23 Z935 23)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2329,Z3832,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1446 u96 96),Z2794,(R (R Z4105 u48 48) u112 112)⟩,⟨Z615,(R u34 Z1802 34),(R Z3121 u123 123),Z615⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3594,(R u82 Z997 82)⟩,⟨Z1242,(R u63 Z2399 63),Z3864,Z1242⟩⟩,⟨⟨(R u79 Z331 79),Z1500,(R u119 Z2892 119),Z4129⟩,⟨(R u79 Z660 79),Z1892,(R u63 Z3265 63),(R u79 Z660 79)⟩,⟨(R u23 Z1039 23),Z2198,Z3688,(R u23 Z1039 23)⟩,⟨(R Z1283 u81 81),(R u119 Z2626 119),Z3906,(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),Z1546,Z2965,Z4161⟩,⟨(R u80 (R u79 Z752 79) 80),Z1958,Z3335,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1107 82),(R Z2271 u112 112),Z3793,(R u82 Z1107 82)⟩,⟨Z1341,Z2690,Z3938,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1367 u31 31) u59 59),(R Z2699 u114 114),Z3950⟩,⟨Z472,(R u32 Z1617 32),Z2972,Z472⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1984 u55 55),Z3384,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3805,(R u82 Z1120 82)⟩⟩,⟨⟨Z172,Z1404,Z2755,Z4049⟩,⟨(R u79 Z551 79),Z1781,(R Z3092 u59 59),(R u79 Z551 79)⟩,⟨Z963,Z2102,Z3543,Z963⟩,⟨(R u32 Z1200 32),Z2364,Z3840,(R u32 Z1200 32)⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u61 61),(R u127 (R u119 Z2837 119) 127),Z4112⟩,⟨(R Z640 u15 15),(R u98 Z1840 98),(R Z3200 u61 61),(R Z640 u15 15)⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3614,(R u82 Z1008 82)⟩,⟨Z1254,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3875,Z1254⟩⟩,⟨⟨(R Z349 u87 87),Z1507,(R (R Z2934 u59 59) u61 61),(R (R Z4137 u48 48) u112 112)⟩,⟨Z681,(R Z1903 u97 97),(R u63 (R u32 Z3273 32) 63),Z681⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z2221 u111 111) u123 123),Z3733,(R (R Z1070 u81 81) u87 87)⟩,⟨(R u18 Z1293 18),Z2647,Z3913,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨Z522,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2994,Z522⟩,⟨(R u82 Z907 82),(R (R Z2006 u104 104) u111 111),Z3488,(R u82 Z907 82)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2309,Z3810,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1423,(R Z2778 u50 50),Z4059⟩,⟨(R u79 Z557 79),Z1792,Z3111,(R u79 Z557 79)⟩,⟨Z970,(R Z2111 u97 97),Z3574,Z970⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2376 u112 112),Z3849,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z300,Z1481,(R u127 (R u119 Z2849 119) 127),Z4118⟩,⟨(R u79 Z648 79),Z1855,Z3223,(R u79 Z648 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3619,(R u82 Z1012 82)⟩,⟨Z1265,Z2610,Z3883,Z1265⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1516 32),Z2948,Z4153⟩,⟨(R u80 Z701 80),(R u40 (R u34 Z1917 34) 40),Z3323,(R u80 Z701 80)⟩,⟨Z1076,Z2252,Z3763,Z1076⟩,⟨(R u82 Z1316 82),Z2655,Z3918,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1392 u95 95) u123 123),(R u119 Z2729 119),Z4034⟩,⟨Z541,(R u98 Z1739 98),Z3003,Z541⟩,⟨(R u23 Z922 23),Z2070,Z3496,(R u23 Z922 23)⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3826,Z1182⟩⟩,⟨⟨(R u1 Z212 1),Z1430,Z2788,Z4064⟩,⟨(R u80 Z598 80),Z1799,(R (R Z3118 u123 123) u128 128),(R u80 Z598 80)⟩,⟨(R u18 Z981 18),(R Z2116 u97 97),Z3589,(R u18 Z981 18)⟩,⟨Z1235,(R Z2381 u112 112),Z3860,Z1235⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1497 u95 95) u125 125),(R Z2881 u55 55),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u79 Z657 79),Z1882,(R (R Z3227 u125 125) u128 128),(R u79 Z657 79)⟩,⟨(R u23 Z1027 23),(R Z2193 u59 59),Z3639,(R u23 Z1027 23)⟩,⟨Z1277,(R (R Z2620 u55 55) u59 59),Z3896,Z1277⟩⟩,⟨⟨(R u65 Z441 65),Z1534,(R (R Z2961 u123 123) u125 125),Z4157⟩,⟨Z716,(R u98 Z1948 98),Z3328,Z716⟩,⟨(R u18 Z1089 18),Z2259,Z3789,(R u18 Z1089 18)⟩,⟨(R u82 Z1329 82),Z2681,Z3934,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1399 32),(R u119 Z2739 119),Z4044⟩,⟨(R u79 Z545 79),Z1763,(R Z3016 u114 114),(R u79 Z545 79)⟩,⟨(R u23 Z936 23),Z2083,Z3536,(R u23 Z936 23)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2339,Z3833,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,(R Z2802 u114 114),Z4108⟩,⟨Z618,(R u40 (R u34 Z1811 34) 40),(R (R Z3122 u123 123) u128 128),Z618⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3595,(R u82 Z998 82)⟩,⟨Z1245,Z2488,Z3866,Z1245⟩⟩,⟨⟨Z333,(R u32 Z1501 32),(R (R Z2911 u104 104) u128 128),Z4130⟩,⟨Z663,Z1893,(R u63 Z3266 63),Z663⟩,⟨(R Z1048 u17 17),Z2200,Z3719,(R Z1048 u17 17)⟩,⟨(R Z1285 u81 81),(R u119 Z2632 119),Z3907,(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1547 u96 96),Z2966,Z4162⟩,⟨(R u80 (R u79 Z755 79) 80),Z1969,Z3337,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1108 82),(R Z2275 u112 112),Z3799,(R u82 Z1108 82)⟩,⟨Z1343,Z2691,Z3939,Z1343⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
