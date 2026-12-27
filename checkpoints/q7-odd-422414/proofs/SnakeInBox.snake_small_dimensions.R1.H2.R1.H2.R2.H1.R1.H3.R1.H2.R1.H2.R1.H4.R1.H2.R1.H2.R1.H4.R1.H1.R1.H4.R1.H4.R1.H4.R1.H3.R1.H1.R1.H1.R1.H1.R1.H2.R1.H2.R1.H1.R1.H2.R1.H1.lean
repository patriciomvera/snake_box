import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 7852236853) (lf 12839352759550854397980) (lf 3309933)) (node (lf 10256777044238889312262) (lf 4094124061) (lf 8855486620552901755048) (lf 113260301500446)) (node (lf 319523) (lf 119860593524939) (lf 16712114393) (lf 136353804124246)) (node (lf 3020251149) (lf 6241820755) (lf 3522863) (lf 3020251149))) (node (node (lf 112161729937549) (lf 1396146124410372118) (lf 6376087639) (lf 3416479)) (node (lf 14564139161) (lf 581699) (lf 1639370194458083372) (lf 1966115)) (node (lf 56628540153895) (lf 15906611405) (lf 2072825) (lf 16913268832)) (node (lf 1360113478899417126) (lf 12617996332616565440534) (lf 3375425) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 3825639449) (lf 128658297356515) (lf 126453501706256)) (node (lf 14698143899) (lf 98530627489893313900199942) (lf 64329148555347) (lf 16912924726)) (node (lf 3825541159) (lf 1712209) (lf 3449251) (lf 16242311282)) (node (lf 3288702993) (lf 66526963769417) (lf 3359055) (lf 3288702993))) (node (node (lf 1466519) (lf 1414163272303001642) (lf 128108608413863) (lf 16107372568)) (node (lf 10671579287) (lf 14564270279) (lf 66528306159669) (lf 2064451)) (node (lf 32438747504683) (lf 1728595) (lf 3473695) (lf 32438747504683)) (node (lf 12282405043) (lf 12765570287955625001034) (lf 3318163) (lf 12282405043)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 123709890977949) (lf 3359091)) (node (lf 100615985504407) (lf 4094009373) (lf 1630362445917470794) (lf 10604027934)) (node (lf 434217) (lf 5436448843) (lf 16712016057) (lf 126458467762266)) (node (lf 7315365933) (lf 7852499029) (lf 3309875) (lf 7315365933))) (node (node (lf 25839664226315) (lf 101167352135846) (lf 6376054815) (lf 3441023)) (node (lf 50029859676187) (lf 630857) (lf 139104127639757) (lf 123156980039726)) (node (lf 56628540137479) (lf 44535523106831) (lf 2040033) (lf 1966309)) (node (lf 97318524510375) (lf 118761685926038) (lf 3547567) (lf 97318524510375))) (node (node (lf 113811198828687) (lf 8120639513) (lf 860261) (lf 85772107743256)) (node (lf 1286173) (lf 127007486189767) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 7046832169) (lf 53331750395921) (lf 3383707) (lf 16913465464)) (node (lf 132503030849709) (lf 136903762043093) (lf 3178833) (lf 132503030849709))) (node (node (lf 1728691) (lf 103916399648939) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 10671595673) (lf 15638077641) (lf 139104664576213) (lf 13825253454)) (node (lf 58827026554891) (lf 12470512451469814947906) (lf 3195173) (lf 58827026554891)) (node (lf 12550856883) (lf 121510733439179) (lf 3514795) (lf 12550856883)))) (node (node (node (lf 9740205152083657170950) (lf 16443220149) (lf 121510733389981) (lf 3252619)) (node (lf 14429708439) (lf 103916399599773) (lf 130307900334251) (lf 133051511095326)) (node (lf 1876137) (lf 7315529805) (lf 16980549853) (lf 136354072559706)) (node (lf 15906218155) (lf 14832836821) (lf 3424567) (lf 15906218155))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 1585320401457348696) (lf 85771570872336)) (node (lf 50029859659787) (lf 1679561) (lf 8855504637150434525356) (lf 113261912113206)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 3187075) (lf 2064485)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3293509) (lf 792729753094504590))) (node (node (lf 1187857) (lf 136901614297257) (lf 1908965) (lf 102264782405656)) (node (lf 14832607389) (lf 126457663258823) (lf 134706483716275) (lf 128655343566906)) (node (lf 11342766217) (lf 132505178595533) (lf 3490073) (lf 11342766217)) (node (lf 1466419) (lf 136903762043081) (lf 3359063) (lf 1466419))) (node (node (lf 1237015) (lf 103366643826858) (lf 66527500755017) (lf 123155772080156)) (node (lf 15100797081) (lf 58829979639883) (lf 9298262528114529304756) (lf 16107814990)) (node (lf 129204361732267) (lf 133605361361107) (lf 3326245) (lf 129204361732267)) (node (lf 1089973376620331187) (lf 120960977551514) (lf 3424615) (lf 1089973376620331187)))) (node (node (node (lf 2885804043) (lf 30239992635415) (lf 6510338139) (lf 3506553)) (node (lf 10330573028832560988180) (lf 4094107697) (lf 129758144512170) (lf 12482723875)) (node (lf 125356406571176) (lf 15906480331) (lf 139104664395965) (lf 128657893703776)) (node (lf 1433647) (lf 1761367) (lf 3391803) (lf 1433647))) (node (node (lf 43433863536651) (lf 3825655833) (lf 1859683) (lf 113259361976336)) (node (lf 102815008792731) (lf 125358554317000) (lf 16175177905) (lf 12214640694)) (node (lf 126455515512999) (lf 114363102478534) (lf 3285391) (lf 16913317990)) (node (lf 1450033) (lf 48934106505241) (lf 3342663) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 33539064487979) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 1288081172555055126) (lf 5973352521) (lf 134156727763122) (lf 16912957498)) (node (lf 12416524425) (lf 114912858284177) (lf 3490077) (lf 12416524425)) (node (lf 11289668611578937106466) (lf 9150593986187708924056) (lf 3359067) (lf 11289668611578937106466))) (node (node (lf 47832447000599) (lf 102816283967642) (lf 132506789404873) (lf 16912711708)) (node (lf 15100780689) (lf 120410416455883) (lf 1693419988130267224) (lf 123159664394326)) (node (lf 128654538801323) (lf 16309215443) (lf 3244331) (lf 128654538801323)) (node (lf 4094107701) (lf 53332555817037) (lf 3342697) (lf 4094107701))))) (node (node (node (node (lf 1006706695) (lf 12416622771) (lf 123709890978005) (lf 3342701)) (node (lf 10671562903) (lf 33539064504349) (lf 9150634525732254580904) (lf 117658348077086)) (node (lf 352291) (lf 128656686547147) (lf 16712114361) (lf 16913186902)) (node (lf 4094042157) (lf 7852433491) (lf 3211569) (lf 4094042157))) (node (node (lf 112161730035853) (lf 101717107957911) (lf 6376087631) (lf 3359103)) (node (lf 7969822186296669536392) (lf 614467) (lf 139104396091627) (lf 16643981347)) (node (lf 30239724199943) (lf 15906480269) (lf 2072817) (lf 15436914790)) (node (lf 1360113478899417102) (lf 119311441649815) (lf 3440961) (lf 1360113478899417102))) (node (node (lf 96217938927759) (lf 8120639541) (lf 133056343867619) (lf 16107307024)) (node (lf 120409073901723) (lf 98531217785703672605851654) (lf 64329148424243) (lf 113262180548666)) (node (lf 7046766631) (lf 53331750412365) (lf 3482023) (lf 16644964472)) (node (lf 3288670225) (lf 53332287234073) (lf 3457359) (lf 3288670225))) (node (node (lf 1728663) (lf 1414163272303001626) (lf 127008828350631) (lf 136349643374616)) (node (lf 10671579279) (lf 15638012103) (lf 13724904574675183108148) (lf 117661569302606)) (node (lf 58827026571307) (lf 63227757764691) (lf 3490079) (lf 58827026571307)) (node (lf 12550840499) (lf 12765570287955625000986) (lf 3375457) (lf 12550840499)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 139103053766869) (lf 3391859)) (node (lf 118208171548823) (lf 11658617006051033448476) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 16711884985) (lf 128657491050586)) (node (lf 11879686315) (lf 14564368595) (lf 3326259) (lf 11879686315))) (node (node (lf 17043571204103) (lf 101167352135830) (lf 6375989279) (lf 3473791)) (node (lf 32437539397643) (lf 696393) (lf 139104127639725) (lf 16107552814)) (node (lf 88859811084653856798556166) (lf 12322848423588720623686) (lf 1974497) (lf 16241279077)) (node (lf 96218744414351) (lf 118761685827734) (lf 3178821) (lf 96218744414351))) (node (node (lf 95668115996815) (lf 101717107974297) (lf 893029) (lf 86871619387416)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 1666395641519685682) (lf 12483076154)) (node (lf 7046897705) (lf 53331750363153) (lf 3293449) (lf 7046897705)) (node (lf 97318524493969) (lf 119311441764505) (lf 3244369) (lf 97318524493969))) (node (node (lf 945853788618670228) (lf 103916399583387) (lf 127558852591782) (lf 102265050841116)) (node (lf 10671595665) (lf 15638143177) (lf 139104664576181) (lf 15369617486)) (node (lf 90068884478223274941366282) (lf 120410953392339) (lf 3227941) (lf 90068884478223274941366282)) (node (lf 133603213631667) (lf 120960977617098) (lf 3539297) (lf 133603213631667)))) (node (node (node (lf 110511187435657) (lf 1499191) (lf 139103053766813) (lf 3375481)) (node (lf 14429905047) (lf 139100906021037) (lf 130307900137643) (lf 136350046027806)) (node (lf 1482925) (lf 5436448781) (lf 16980549821) (lf 16913219674)) (node (lf 12685025453) (lf 16443449557) (lf 3506487) (lf 12685025453))) (node (node (lf 43433863553039) (lf 1515577) (lf 1585320401457348688) (lf 86871082516496)) (node (lf 50031738740763) (lf 1745097) (lf 9298226494919463764140) (lf 117659958689846)) (node (lf 127005875314855) (lf 114912858300615) (lf 3195139) (lf 2064613)) (node (lf 96768768688270) (lf 53332287348809) (lf 3342661) (lf 96768768688270))) (node (node (lf 44533509398543) (lf 136901614297241) (lf 1941733) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 126458200129735) (lf 133605898215603) (lf 16107651130)) (node (lf 15637749927) (lf 114912858316945) (lf 3244315) (lf 15637749927)) (node (lf 63225610018867) (lf 119311441666201) (lf 3424599) (lf 63225610018867))) (node (node (lf 17044108140551) (lf 103366643826842) (lf 66527500754985) (lf 126454307012636)) (node (lf 15100797073) (lf 50033081278475) (lf 9298276040562678857908) (lf 136353267253326)) (node (lf 129205167038635) (lf 14698586323) (lf 3162407) (lf 129205167038635)) (node (lf 3825639475) (lf 120410617757850) (lf 3457383) (lf 3825639475)))) (node (node (node (lf 5033287691) (lf 1396146674501828646) (lf 6510338135) (lf 3539321)) (node (lf 10330573028832560988168) (lf 21475328056) (lf 129758144315562) (lf 13825064995)) (node (lf 1368103) (lf 13758980237) (lf 139104127525053) (lf 16107962464)) (node (lf 26941189349391) (lf 12617996333166656897094) (lf 3522875) (lf 26941189349391))) (node (node (lf 25840603750407) (lf 8120639543) (lf 63229100089443) (lf 119856431841296)) (node (lf 12550643867) (lf 1630279) (lf 16175145137) (lf 128655075131446)) (node (lf 126456052383911) (lf 114363102478478) (lf 3293443) (lf 16108044394)) (node (lf 3288719405) (lf 66526426882073) (lf 3162443) (lf 3288719405))) (node (node (lf 1466517) (lf 33539064487963) (lf 1612345848116297766) (lf 10201374744)) (node (lf 1288081172555055118) (lf 7047094345) (lf 133605831098546) (lf 14362001475)) (node (lf 15637881001) (lf 123709085573265) (lf 3359007) (lf 15637881001)) (node (lf 11289920813158069854242) (lf 1794139) (lf 3391835) (lf 11289920813158069854242))) (node (node (lf 30238650327047) (lf 1548349) (lf 132506789404841) (lf 10603487262)) (node (lf 15100747921) (lf 129206509478091) (lf 1693419988130267192) (lf 14362124374)) (node (lf 128655344107691) (lf 16309248211) (lf 3309867) (lf 128655344107691)) (node (lf 3825639445) (lf 53332555816989) (lf 3391851) (lf 3825639445))))) (node (node (node (node (lf 2617319431) (lf 12685058227) (lf 123709890977997) (lf 3285391)) (node (lf 12282175639) (lf 33539064438813) (lf 9150666052578913616040) (lf 119857371365406)) (node (lf 417827) (lf 128657491853515) (lf 136905641238745) (lf 123159932829786)) (node (lf 3288702989) (lf 6241853525) (lf 3162419) (lf 3288702989))) (node (node (lf 1171471) (lf 101717107859607) (lf 6376087583) (lf 3383707)) (node (lf 1269787) (lf 680003) (lf 132507057873101) (lf 2064419)) (node (lf 56628540203047) (lf 1695823) (lf 2072801) (lf 15705350250)) (node (lf 1360113478899384334) (lf 118211661586583) (lf 3506497) (lf 1360113478899384334))) (node (node (lf 113810124972175) (lf 3825541145) (lf 133056612303075) (lf 136349106503696)) (node (lf 14698373275) (lf 98531217821732469624815622) (lf 63228563054643) (lf 117660227125306)) (node (lf 3825606697) (lf 53331750412361) (lf 3514795) (lf 2064624)) (node (lf 11215841098488869093392) (lf 66526963769369) (lf 3490127) (lf 11215841098488869093392))) (node (node (lf 1466523) (lf 1414163272302936090) (lf 127558852821190) (lf 16912678936)) (node (lf 10671546511) (lf 13490512009) (lf 139104933028083) (lf 119860592590926)) (node (lf 58827831877675) (lf 63228026216531) (lf 3522847) (lf 58827831877675)) (node (lf 133603213615283) (lf 12765570287955624935450) (lf 3440993) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 121510733455517) (lf 3424627)) (node (lf 118209782161559) (lf 103916399665309) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 1417385) (lf 7315497035) (lf 1121530463204868280) (lf 16107913306)) (node (lf 12684992683) (lf 14832804051) (lf 3359031) (lf 12684992683))) (node (node (lf 25839664226311) (lf 828762948696850582) (lf 1843297) (lf 3506559)) (node (lf 50031738724379) (lf 827477) (lf 132507057627309) (lf 16912859182)) (node (lf 88859811120682653817520134) (lf 12322848423588720623630) (lf 138555110064352) (lf 16643981413)) (node (lf 792729753094504590) (lf 118211594469526) (lf 3195205) (lf 792729753094504590))) (node (node (lf 113260302041231) (lf 136901614297269) (lf 958565) (lf 10200834072)) (node (lf 10478164998020038606860) (lf 127008023109831) (lf 1666395090623021106) (lf 15369453626)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 3490065) (lf 11879653543)) (node (lf 132503030849705) (lf 123709622509769) (lf 3277139) (lf 132503030849705))) (node (node (lf 12147990677) (lf 102816351084699) (lf 127008761233574) (lf 113260167282716)) (node (lf 15100797085) (lf 1663051) (lf 134706483601589) (lf 126457662455886)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3260709) (lf 90068884532266470469812234)) (node (lf 16308953267) (lf 990912328639266970) (lf 3309923) (lf 16308953267)))) (node (node (node (lf 109962438312073) (lf 31339772796951) (lf 9298167940976811344076) (lf 3424633)) (node (lf 118209782210711) (lf 139100906021021) (lf 129207851638955) (lf 16912728094)) (node (lf 1876141) (lf 14027432139) (lf 16980484285) (lf 15369764960)) (node (lf 15906250925) (lf 14564368533) (lf 3522871) (lf 15906250925))) (node (node (lf 25840603750411) (lf 3825655861) (lf 1585320401457315920) (lf 100065222246416)) (node (lf 10404369013426366930954) (lf 1876169) (lf 9298240007367613317292) (lf 119858981978166)) (node (lf 127005875364007) (lf 114912858300559) (lf 3227907) (lf 16108011622)) (node (lf 96768768655502) (lf 66526963769431) (lf 3162439) (lf 96768768655502))) (node (node (lf 10035389090457605750796) (lf 1116994424494424216) (lf 2007269) (lf 117657945423896)) (node (lf 1302559) (lf 5436416071) (lf 134156727894226) (lf 133053390143546)) (node (lf 12416589993) (lf 123709085573321) (lf 3375389) (lf 12416589993)) (node (lf 63225878454323) (lf 136903762043033) (lf 3490135) (lf 63225878454323))) (node (node (lf 30238650343447) (lf 103366643761306) (lf 13282128667113555558440) (lf 16107405340)) (node (lf 10537345169) (lf 99740291179273090748661770) (lf 2039929) (lf 16913121358)) (node (lf 129205167055019) (lf 133605361377491) (lf 3211559) (lf 129205167055019)) (node (lf 4094074931) (lf 1810525) (lf 3211625) (lf 4094074931)))) (node (node (node (lf 2885902347) (lf 1396146674501828630) (lf 6510338127) (lf 3187075)) (node (lf 14563877013) (lf 21475328048) (lf 129207784521898) (lf 15033172003)) (node (lf 30239724216359) (lf 14832771277) (lf 1139544861982818492) (lf 133055940280416)) (node (lf 26941189316623) (lf 12617996333166656897046) (lf 3277117) (lf 26941189316623))) (node (node (lf 43432789794823) (lf 66524279136297) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 14698127515) (lf 56630687899719) (lf 1085497268139327664) (lf 16107618358)) (node (lf 1384489) (lf 114363102445710) (lf 3326211) (lf 136355146301546)) (node (lf 3288719401) (lf 66526963769429) (lf 3293515) (lf 3288719401))) (node (node (lf 1728661) (lf 33539064422427) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 1288081172555022350) (lf 5973286921) (lf 2007157) (lf 1966147)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3408159) (lf 8560118009301034123400)) (node (lf 11289920815357093109794) (lf 51133398278171) (lf 3490139) (lf 11289920815357093109794))) (node (node (lf 47830836371463) (lf 4094124085) (lf 136904835915977) (lf 100066161770526)) (node (lf 123155906789520) (lf 129207314784459) (lf 1693419988130136120) (lf 15369683030)) (node (lf 3288703019) (lf 1744981) (lf 3457327) (lf 3288703019)) (node (lf 7852204085) (lf 53332555767837) (lf 3457387) (lf 7852204085))))) (node (node (node (node (lf 1543626759) (lf 16443154611) (lf 139103322218715) (lf 3482023)) (node (lf 14429659287) (lf 4094074909) (lf 1925227) (lf 123155906297886)) (node (lf 811043) (lf 1679437) (lf 16712016089) (lf 14630559834)) (node (lf 7315267629) (lf 5973385237) (lf 3277107) (lf 7315267629))) (node (node (lf 17043571204107) (lf 828762948696850582) (lf 6376054863) (lf 3408255)) (node (lf 32437673631771) (lf 811075) (lf 132507057873069) (lf 119858445107246)) (node (lf 56628003266567) (lf 44535523139599) (lf 2040049) (lf 1966181)) (node (lf 1360112928808026126) (lf 118761685926086) (lf 3522881) (lf 1360112928808026126))) (node (node (lf 113811198713999) (lf 8120639529) (lf 827491) (lf 16912613392)) (node (lf 981886983952629915) (lf 118211393167559) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 3288670217) (lf 53331750412305) (lf 3547567) (lf 16913416306)) (node (lf 97318524526737) (lf 123709622509781) (lf 3539279) (lf 97318524526737))) (node (node (lf 1728667) (lf 1414162721943142426) (lf 127558852821158) (lf 86871887822876)) (node (lf 87421510402190) (lf 14564335817) (lf 136905641320629) (lf 123159127523406)) (node (lf 58827831894059) (lf 12470404365078758056002) (lf 3178789) (lf 58827831894059)) (node (lf 16308936883) (lf 12765570287405265141786) (lf 3490145) (lf 16308936883)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 139103053766861) (lf 3309941)) (node (lf 12282224791) (lf 139100906021045) (lf 1630361895557480490) (lf 16107421726)) (node (lf 1482921) (lf 6241787981) (lf 16980549869) (lf 133055537627226)) (node (lf 11611234445) (lf 16443416787) (lf 3408183) (lf 11611234445))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 12986944728738600517712) (lf 3539327)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 102266795671606)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 3162371) (lf 16644874360)) (node (lf 96768768688294) (lf 1777753) (lf 3227973) (lf 96768768688294))) (node (node (lf 113261375783055) (lf 101717107875993) (lf 1876195) (lf 100065759117336)) (node (lf 12684861589) (lf 117661570236615) (lf 134706483716307) (lf 126456320278586)) (node (lf 12416524455) (lf 123709085573325) (lf 3277079) (lf 12416524455)) (node (lf 132503030849681) (lf 123709622509721) (lf 3342675) (lf 132503030849681))) (node (node (lf 954862087519273109) (lf 846779546229620890) (lf 1908841) (lf 119857237147676)) (node (lf 10671562897) (lf 50033081294923) (lf 9150688575524852891828) (lf 128656685744206)) (node (lf 102816082665643) (lf 14430150867) (lf 3309861) (lf 102816082665643)) (node (lf 16308986035) (lf 120960977617050) (lf 3408231) (lf 16308986035)))) (node (node (node (lf 1812062219) (lf 31339772698647) (lf 9298167940976408625308) (lf 3449251)) (node (lf 1253401) (lf 1135011022027194524) (lf 129758144512202) (lf 12214255651)) (node (lf 1876149) (lf 14832738507) (lf 16980353213) (lf 126458870415456)) (node (lf 15906349229) (lf 16443482325) (lf 3359035) (lf 15906349229))) (node (node (lf 43432789794827) (lf 3825655849) (lf 1843417) (lf 102264245534736)) (node (lf 10671595675) (lf 1745101) (lf 16175177937) (lf 123157516910646)) (node (lf 100067236446375) (lf 113813078204559) (lf 3260675) (lf 136354877866086)) (node (lf 96218677297294) (lf 53332287348761) (lf 3211591) (lf 96218677297294))) (node (node (lf 10035389090457605750792) (lf 1531963) (lf 1892455) (lf 119856968712216)) (node (lf 17044242358287) (lf 7047028807) (lf 134156727894194) (lf 136351925076026)) (node (lf 15637815465) (lf 132505178595529) (lf 3391773) (lf 15637815465)) (node (lf 63225878470707) (lf 136903761928345) (lf 3539287) (lf 63225878470707))) (node (node (lf 47830836387863) (lf 846779546229620890) (lf 13282196222757233557544) (lf 136349911810076)) (node (lf 15100780697) (lf 99740291233316286277107722) (lf 66528306077785) (lf 119861129461846)) (node (lf 102266259734699) (lf 14698602707) (lf 3309863) (lf 102266259734699)) (node (lf 7852171315) (lf 53332555817045) (lf 3309929) (lf 7852171315)))) (node (node (node (lf 5033385995) (lf 1396146674501730326) (lf 6510338079) (lf 3219847)) (node (lf 119309428007061) (lf 21475295280) (lf 1941613) (lf 15435874339)) (node (lf 56628003282983) (lf 15906513101) (lf 3129438) (lf 136354475212896)) (node (lf 25841409253391) (lf 12617996333166656798742) (lf 3350935) (lf 25841409253391))) (node (node (lf 43433863536647) (lf 66524279136281) (lf 133606435250403) (lf 9664503824)) (node (lf 12550660251) (lf 56630687948871) (lf 1990771) (lf 136351656640566)) (node (lf 3288670247) (lf 113813011087502) (lf 3350935) (lf 16913350762)) (node (lf 3288719377) (lf 53332287332377) (lf 3342667) (lf 3288719377))) (node (node (lf 1269911) (lf 32439015923739) (lf 1612345298024710182) (lf 128653061865496)) (node (lf 10551960965571011592206) (lf 14027399367) (lf 66528306159701) (lf 16241279043)) (node (lf 1400875) (lf 8265082710607389065360) (lf 3440927) (lf 1400875)) (node (lf 102816619602099) (lf 51133398212635) (lf 3244381) (lf 102816619602099))) (node (node (lf 47832447049751) (lf 4094124077) (lf 136904835915945) (lf 102265185058846)) (node (lf 123155772539024) (lf 129207314800843) (lf 1693419987324829752) (lf 16107880534)) (node (lf 4094009387) (lf 5973385299) (lf 3506479) (lf 4094009387)) (node (lf 4094074901) (lf 53332555702301) (lf 3178861) (lf 4094074901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae23a5c375074d 0xcf417d874d85ce 0xb7c19d474f867e 0xde41d34751867e) (w 0x1d4e17d82b9058e 0x16843aac6250ab5 0xea23acc0d90eaf 0x125c267875b810e)) (q (w 0x13a416382b905f6 0x1d761d7850f08aa 0x1d0c38d83c50cc1 0x1d8605980d88ebf) (w 0x169a3b1c05f04e5 0x15142d245a78a8e 0x1d7a3b2c563053e 0x149429185210eba))) (q (q (w 0x1d9e05282728ebb 0x168c3b4c6170c29 0x125a3b6c4fb0ed7 0x1d741d384cf0ea6) (w 0x13a42878455075e 0x1d7621f84648ea7 0x148c3b7c5250e35 0xf4e1e982b88ee3)) (q (w 0x1dce30a86170bc9 0x136a3bac41f0869 0x1dde1bc83ad00c2 0x147a3bcc7550bc5) (w 0x158c2a2877b8c5a 0x107c3bfc0dd0efb 0x1524311851e8f03 0x1a3a3c2c6130f07)))) (q (q (q (w 0x189430947818f02 0x9404887808f0f 0xe9c1d6874f00e2 0x11543b88777099e) (w 0x178a3a7c4e90a46 0x1de43ba47718c4a 0x178c31286228eeb 0x1e0621a87778a3e)) (q (w 0x15ba3c4c6250b2d 0x1e2e08585b10bc2 0x1e1427e478d855e 0x10643c8c23b0f1f) (w 0x13743a1870d0d7a 0x14441f585230a42 0x115416382b905f6 0x17ce2a185f28f27))) (q (q (w 0x53c115479588be 0x4640b881388f2f 0x1e66118822b029e 0x1e623bac77501b1) (w 0x126c16687930126 0xb1c15c82fb0a1e 0x133c268871b08aa 0xb1c15c82fb092e)) (q (w 0x148c22a87530e9e 0x13ac274850f0a4a 0x5c40f681368e9f 0x11b423281530232) (w 0x1e1c2c647538592 0x1e4e17f83ea8f0f 0x1d3e291874f0dfd 0x12123cdc2330455))))) (q (q (q (q (w 0xdd41f5479d82a6 0x1d3618a874c8f3f 0x148c39d47a1867a 0xae23a7c74f0f47) (w 0x8aa1a9c35306b2 0x8c23d2c08503da 0x1e9e0f684db08c6 0x15322b2c5470ac9)) (q (w 0x5d40db454d8bd2 0x148c29087428f53 0xfac26784968f57 0x1eb6288850f05fe) (w 0x19d23d7c1eb04e1 0x10c43d8c70d07f6 0x179438d841b076a 0x1d0c27d86150a82))) (q (q (w 0x4dc069822b0466 0x19c08c8171031e 0x11bc0a9806300ba 0x1d4c232846d09b6) (w 0x125c17d82b90592 0x148426e8455087e 0x144c28885250a46 0x143c3d684eb09d2)) (q (w 0x15042d1829e80bb 0x2140f68798831f 0x92411d86bd0cc2 0x174275852308aa) (w 0x1fc3b0405d8f56 0xa0433a45a38836 0x188c20d851e8ea7 0xed427e86130a92)))) (q (q (q (w 0x17626e805d0f56 0x188e0f780bf04e5 0x1494291805d0e35 0x1e6629186d280bb) (w 0x6cc30a81b9031d 0x4e427e8049031f 0x8c4115814f0466 0x1e4435e4615811e)) (q (w 0x106c3a183b50c2a 0x148c290871b09ba 0x21411546158a4a 0x13f40c781388f23) (w 0x8c41158233029e 0x36c35e8071004a 0xed420d85a301b2 0x1e4435e418f8166))) (q (q (w 0x8cc124823b0cc2 0x156c2a4861309fa 0x1c3434783b5031e 0x148c290871b0e86) (w 0x9c430a86d30a4a 0x17424c843f09a2 0x1d3c289852309ba 0x1763d187ad0a1e)) (q (w 0xfba0c7c0490369 0x2cc06d44d18182 0x168e3d0833e8ab7 0x4cc235815b0451) (w 0x1d3e0b381a28c2b 0x1e4637b82cd0e11 0x76c2b3861d0b09 0x8ec10d45858216)))))) (q (q (q (q (q (w 0xb8c23084828f43 0x1eae10684f28f47 0xb7c16883510571 0x1d9e13d87668f5b) (w 0x6923d9c7890b41 0x3742b085430afa 0x1ede09a84668f6b 0x13623dcc5230e41)) (q (w 0xa5413947bb89ca 0x179e2f485e68f7b 0x181c2e147bf8b4a 0x17162f485c48b87) (w 0x10ca2a0c5410b21 0x18942ec45918ef2 0x16623e0c5e30bb3 0xd5415c47c38c42))) (q (q (w 0x1f1e16683388f8b 0x147a3e2c4050f89 0xbe41f846298c52 0xf2c1e947c9881e) (w 0x150e2a1857c87a7 0x1c4a1a7c34f0571 0x16323e5c7210832 0x1dac27e47cd8c4a)) (q (w 0x1f3e2a285928ed7 0x174a3e8c563043e 0x1f4e2af85d38c2e 0x18942e847d5873e) (w 0x1f5e2a0855e8ba3 0x1f3e2b187cf0441 0xa743ecc7830b41 0x15f4303862a8fb7)))) (q (q (q (w 0x1f760d2857d8a3e 0x8c22c0c5470b01 0x103c15c47df826a 0x1acc1da86be8fc3) (w 0x15142b147e38d6e 0x15242cb82628a8b 0x8ec38f45498b42 0x94c11545638d6e)) (q (w 0x77429c85868b2f 0x16ac15745398ada 0x1f9639981188b0f 0x14fe085853f0ae1) (w 0x7ee15781fb0f15 0x15c613a806504e1 0x115426b478b82de 0x1fa63bb84328fcf))) (q (q (w 0x39a3f5c7bf0539 0xddc1d447ed8186 0x1fc60ba849a8fdf 0x12623f9c04901cd) (w 0x18942e047f5887e 0x18842ed45c18bc6 0x1fe621f84da8fef 0x1fee098847b08d5)) (q (w 0x19e23fec135036d 0x1d9406e47ff8502 0x200e21d87189003 0x2016227845509a9) (w 0x12b61a884ad0979 0xf2c403c36f0751 0x18b62f4862c9013 0x214405c1e90455))))) (q (q (q (q (w 0x203e0df829e901b 0x1822306c6170c19 0x7a413946098c4a 0x204606882968c4b) (w 0x204e30586210b1d 0x12ca40ac3410679 0x82413944b388a6 0x152414d48178406)) (q (w 0x9e40c681788a93 0x108c382481984e6 0x1874297481b8dce 0x42c0008567103b) (w 0x20860b18169103f 0x9ca411c3c509f9 0x1884305482584f6 0x209e0b381a68c17))) (q (q (w 0x14be298852f0001 0x17ba298c2df05a5 0x1e1c27f45ef8f86 0x14c419d4829843e) (w 0x62c0bd4531867e 0x8e411d86629057 0x20be3d98264905b 0x20c637a841d0e41)) (q (w 0x206c20c841d0dc9 0x20ce1ab82b89037 0x166a41ac1d704cd 0x8e432a45478a8e) (w 0x208e11f88228b37 0x117a41bc07101cd 0x113c2214839824a 0x20ee11d829e8887)))) (q (q (q (w 0x1522251c4a30931 0x5d40d945498502 0x15260eb8548907b 0x1f8241fc51b092d) (w 0xe4c27747e18816 0x210e06283ee9083 0x6ca2fec6070bf9 0x6ca303c18d0326)) (q (w 0x17bc41a4845829a 0x10ec092816708be 0x20d60eb82628bdf 0x6d22fdc6210bf5) (w 0x151c13048478396 0x212e06182789093 0x2fc36384190d91 0x1064384484d8182))) (q (q (w 0x18742dd47098e2e 0x1f1620187c48b77 0xfca412c0c31049 0xb8c0ae484f85fe) (w 0x6fc321415d85ca 0x17c2429c6ab10a3 0x1e5c09c45f18c2e 0x1e5e166833e8c2f)) (q (w 0xae2202c4050571 0x12419d48558722 0x216617083a890af 0x39a42dc31707dd) (w 0xf3415c485d8182 0xe441f743c7878e 0x744118485f8572 0x218e086825490c3))))))) (q (q (q (q (q (q (w 0x13f2432c4030809 0x4dc23348678776 0xd3e1aa834e90d3 0x4e21aac049067d) (w 0x185c1184139829e 0x440e85aa90d7 0x84427945ab855e 0x10e426b481d8a32)) (q (w 0x21be0f5823090db 0x1102438c1eb04f1 0xb841674441889e 0x1fae3f5843090e7) (w 0xfc243ac3750751 0x1352207c40f05fa 0xdc61b883ef072e 0xeb243bc2ff0671))) (q (q (w 0x14e4085485990b2 0x3643bc84308a73 0x216e42d83f290f3 0x21ee214807701b1) (w 0x110a43ec1eb09b5 0x784115487f88c6 0x220e310855c9103 0x189a3bbc7770861)) (q (w 0x147c1f088858fee 0xbbc17985aa910f 0xba416f846a85df 0x222621f84d485e7) (w 0x372445c30307d5 0xa6a446c21d0fae 0x30c139476b8ed6 0x123c12f84cc911f)))) (q (q (q (w 0x224e24a82789123 0x560ac82e50029 0x10d20acc8830bb5 0xc41a380db0ef2) (w 0x1de605380d88bb7 0x21ec03b83b70fa9 0xae41b583008fab 0x225616683ac9107)) (q (w 0x6da02ec05d09b1 0x149414b4845908a 0xf8c3e08430912f 0x14f42cf85be8f83) (w 0x125a2dfc00105ea 0x7ac26b48998952 0x1df63be80d89137 0x119a3ebc7d70439))) (q (q (w 0x10d244ec13308f6 0x2cc3be489f868a 0x147c31685d49143 0x147a451c39f0c5b) (w 0x16cc15746278c4e 0x229604983a88b67 0x1632453c0610751 0x18ac28f458d8ee2)) (q (w 0x17562f485d48c57 0x18ba3b8c07f1145 0x228e28f82670a8e 0x18bc2cac5a90b29) (w 0x8822d4c51f043a 0xb4c19c48a98b2a 0x22b603f80d89157 0x138c2d885e10c1d))))) (q (q (q (q (w 0x18c11548af855e 0x22ce09984669163 0x11922d7c5af055d 0x1e7423648b5859e) (w 0x1884313479d88ca 0x22de13285998b32 0x99a45cc21104e5 0x54c24048bb8166)) (q (w 0x22f605983e48903 0x13ca2d8c5b1055d 0x22fe26a84db040e 0x11da460c2490535) (w 0x50e22c845f0286 0x1ab635585230d59 0x8722eec5e90bb9 0x166413148c380fe))) (q (q (w 0x231629186aa8b33 0xf8a463c301092d 0xe9a442c51f110a 0xc406d48c9859a) (w 0x233615d832e9197 0x13c2277c45509dd 0x11443d144f188aa 0x1eae22a87aa8f47)) (q (w 0x12c2279c45509e5 0x114424244b188a6 0x12d622984b4890b 0x120a257c453095d) (w 0x1154420448388a2 0x20761cb881c9083 0x11d20b5c10302d5 0x113427144758892)))) (q (q (q (w 0xb1615082c489c7 0xbd217bc2a305ed 0x40c0b642f58546 0x11de224847682db) (w 0x76a0eec10503b9 0x4140ec41db820a 0x128622584a083b3 0xda21b3c2a506cd)) (q (w 0x4040964369854a 0x4ae080812a825b 0xb02161c2a10585 0x41c21e42c18542) (w 0x20260438808887b 0x156a3b0c4250ec1 0x4142c248cf883e 0x16fe15185be8b0b))) (q (q (w 0xbba410c1031041 0x10ac2ed42ef8546 0x1f5620f87d48bb7 0x1f023bac41f0ee9) (w 0x14ec00047c18832 0x14f629e80008a77 0x2299c5330001 0x14dc00045358a6a)) (q (w 0x14de2b3810a8003 0x42a2b3c5690215 0x15b408545698ad6 0x42e2b7810a8ad7) (w 0x147a157c5ad055d 0x18842ab451f8c5e 0x15462f485508aaf 0x16d22acc5e90ab1)))))) (q (q (q (q (q (w 0x18742b9456d8c3a 0x14ce30f85328adf 0xaba2b3c61f0acd 0x184429a42af8c3e) (w 0x15a630885688a6b 0x22b9c6110b5d 0x18142b540018c0a 0x152e2f0854a8ad7)) (q (w 0x14ea2d6c5e10b79 0x17842d8453b8bc2 0x162e2cf858a8b5f 0x10f229ec59f0a79) (w 0x111221ec447054e 0x54c3d14445889e 0x16c622a881c8b3f 0x1dc22dac4291159))) (q (q (w 0xa0414d45bd8852 0x17a617888868bc3 0x1e32302c06909ad 0x21aa308c47108e6) (w 0x19c40c461d80c6 0x188629d85888c3f 0x18be26b838f09b5 0x14f23b8c0b904e5)) (q (w 0xa7a3d1c0dd00fa 0x744436481d8fb2 0x7b4047822a90db 0x22b60e8879a910f) (w 0xa6a468c3790759 0x64425a48d38fb2 0xeaa46bc49d11ab 0x1e41ce48d980e2)))) (q (q (q (w 0x17d62fa847491b7 0x17c1d448dd8ace 0xb0a470c3ef11bf 0xfc2471c53d0b72) (w 0xd841d448e5814a 0x1876034861c91cf 0xea2474c2bb0759 0x14fc30148eb8116)) (q (w 0xeac03183a68c07 0xb2c23c846491db 0x22fa478c43f11df 0x10fc24b48f3887e) (w 0x13fc0fe84e291eb 0x13a41b684d483fb 0x7f60fe84f889c7 0x11aa47bc08d0755))) (q (q (w 0xc2c19548f98596 0x8540ec432b861e 0x15cc2ef840091f7 0x177e1b384c68803) (w 0x23f625282fd092d 0x238247fc0bd07dd 0x14fc2fc48e186ea 0xa6c3df84309203)) (q (w 0x11b417184669207 0x136428c8272920b 0x241e10884f28a33 0xa7a3b6c76d0535) (w 0x19c1f849098b42 0x243615f839a9217 0x239a30fc0690c3d 0xbb41f848e780e2))))) (q (q (q (q (w 0x19c18183f0921f 0x7ac114488b9116 0x104420682b89223 0x127419088d4881b) (w 0x15e40b54321892e 0x9446644118ad2 0x1d322b4c0e70756 0x129424b45798716)) (q (w 0xf441e482b88e9b 0x11f623e8464919b 0x50a1f5c90b07d5 0xbf444c41438bee) (w 0x8e01180588bef 0x166314860d098d 0x13c244cc1e90461 0xd9448648d58422))) (q (q (w 0x5cc138462d8c5a 0xdec26d490d83d6 0x245603a80d89227 0x239248bc31d0571) (w 0x7ac13948e587ea 0x139c0f284d89233 0x247606182749237 0xfaa302c60509a9)) (q (w 0xb34232491f8642 0x248e1c587929243 0xb0a492c2fb0571 0x14f42df85b90552) (w 0xf841f1800f003e 0x5da154c39d0736 0x159c2c143e18322 0x16ec17a45b9838a)))) (q (q (q (w 0xedc46d42f58b0e 0x236e17f891e8b77 0xb0a48fc40d07e1 0xb0e1ce839b001e) (w 0x232416680630755 0xaa61b282a8924f 0x248a476c2c711d9 0xb2419c49238722)) (q (w 0x1d3617d874c9253 0x242e17f890b0f25 0x116a3b9c7730861 0x372239c4730242) (w 0x11bc235492b80fe 0x22961bc88a4925b 0x24be1bd80c507e5 0x20ca498c2fb0671))) (q (q (w 0xde41d4435186a2 0x24ce18287c69067 0x9e249ac07f0ec1 0x1764154493783de) (w 0xaa621885e30ba2 0xfba49cc3b50869 0xdec47f493b86ee 0x232603188c891ff)) (q (w 0x24f6033805f1129 0x1e7623282eb0f39 0xae223ec2c908f9 0xd941ce431f863e) (w 0x25061b2839a927f 0x16ca4a1c1ef04e5 0x13fa0ecc1d90b16 0x1d4446458b8f0a)))))))) (q (q (q (q (q (q (q (w 0x25162ca821e8f0b 0x12d24a3c0ad07c5 0x143e28784f30226 0x1b044a4c5230d79) (w 0x1b0414a86689297 0xe1c0fd494d87f6 0x32c0a281850626 0x148c36040cb819a)) (q (w 0x61629586bc819b 0xfca0fdc2810fb5 0xc4e1bb83ad066e 0x92435f43878182) (w 0x25460ba8278929f 0x12724a9c2810539 0x57c0d94955887e 0x924481495784ca))) (q (q (w 0x6f429b4903878a 0x2c429d49598376 0x257618884a092b7 0x257e13e82410535) (w 0x25860dd81bd0215 0x258e13a820504f1 0x25961c9838b09a9 0x25924b3c17504e9)) (q (w 0x20c0734969887e 0x4ec0db496b8182 0x12fc43f496d908a 0x10161c8840492df) (w 0x20ae0da882b036d 0xcf24b8c13108cd 0xc5418249738092 0x126418c830092eb)))) (q (q (q (w 0x4ea4bcc49d12ef 0x10fc46b497b82a6 0x139c26b48d791ea 0x4c40d7497d83ca) (w 0x2a421280da92ff 0x260e16482b89303 0x148c34747c98f92 0x261e3f083ee930b)) (q (w 0x1a521abc3570671 0x46c4144989930a 0x20a6232846d08de 0x1c6a4c5c06109b1) (w 0x262420f898d8f72 0x2594453862e931f 0x2646293871a92cb 0xb8442fc85b10bd))) (q (q (w 0x21724c9c3ad0752 0x20bc14e485d8122 0x6dc0dc815f0502 0x81414b482f836a) (w 0x9ca4cbc193132b 0x266e073899980c2 0xfcc1f8838d122d 0x5ea16fc2df122f)) (q (w 0x20ac4b6813b021a 0x25d64ba833c933b 0x15e41d5499f86aa 0x136c38e4579867a) (w 0xea417082d09343 0x268e1bb82d1875a 0x207a4d2c37509b5 0x21744c7417f82fe))))) (q (q (q (q (w 0x263420d841d0dc6 0x261c41849a79036 0xb8420e86eb1036 0x3941bb83ad0752) (w 0x1b8c4c789a701c6 0x206c4c6841b083a 0x206c060898e8dc7 0x269e09a822e9063)) (q (w 0x1244d4c08f01cd 0x26b64c786e31357 0x26741e282c91051 0xbfc1398701088a) (w 0xfcc1f785170a42 0x1c42cd8703130e 0x18437e89ad0d66 0x39c041865500c6))) (q (q (w 0x106c4c786e30092 0x1444381459b931a 0x18c2cd84d907de 0x39c4c6841b00c2) (w 0x21744c786e30092 0x3044c786e30092 0x73c386459b931e 0x6cc11580a101fe)) (q (w 0xea449e806512da 0x106c37b80b700ce 0x39c4c684190b36 0x1bf64c786e30092) (w 0x3fc15b81130045 0x28400a83d904aa 0x56115812f0a16 0x25ec24984bd0e19)))) (q (q (q (w 0x1bf40d48015133a 0x2fc36380a5105e 0x2dc337893d00ca 0xea41d682c70666) (w 0x1b8c02480e700ce 0x10642cd86f7131e 0x1c3200ac98d0836 0x5442b80ff06ba)) (q (w 0x1b8c02480e7016e 0x166c4c68419131e 0x125c25b870c8047 0x140427941a98886) (w 0x6a426c805d0726 0x267409d8487021e 0xb3442b80bf0092 0x6a6033806506aa))) (q (q (w 0x6a411580a10045 0x19c33783a9105e 0x1b1c05280b700ca 0x1bdc02480e7017e) (w 0x166c20d898f002a 0x56371898d0832 0x52011c4db0e1d 0x166c20d86f70122)) (q (w 0x564c7898d0832 0x11942368153026d 0xb1e1ae863c8353 0x125a199c439091d) (w 0x11b21aac49d07c2 0xb7c19d4393859a 0xb2c15c42df867e 0x12de16681a887c3)))))) (q (q (q (q (q (w 0x207a2cdc3610999 0x268208fc127023e 0x1c2424385ef0882 0x1c72093c0150d52) (w 0x148402e85630a92 0x19c435b81270e42 0xaec00a886b014a 0x49e4c780e1075a)) (q (w 0x1c44387823b0a91 0x2943e5852100ba 0x1104011405d8832 0x1ad402e84870bde) (w 0x49c20c86a70cde 0x1c2443583ad0576 0x213405b806500ce 0x29400a80c1127a))) (q (q (w 0x263a00ac98f01c2 0x132a00ac01501ce 0x16040d040238c16 0x49e0eb821a80bb) (w 0x113c22889210e45 0x1e5c2bc88948a93 0x10643864579859a 0xbb424745ef8e36)) (q (w 0x1a9e166846a8cdf 0x564c780910029 0x1aa6375841d0e29 0x1b8e17582e30755) (w 0x544c7883101cd 0x268a00ac98f0122 0x206c00a898f01ca 0x1bf60cb84b48dd7)))) (q (q (q (w 0xeb41d482cb10bd 0x38c387c3770e13 0x206c37586a901ca 0xeaa354c98f002a) (w 0xde422246eb8596 0x148c18985ee8e3b 0x5435480e501c6 0x3941c340e3931e)) (q (w 0x1f2c4c780150d52 0x18c073401581c6 0x139426a40e38182 0xc4e030822881cb) (w 0x106c38d4387845e 0x1c82272c0150dfe 0x17be27285230836 0x1c0a354c06309b1))) (q (q (w 0x5427285230bde 0x139608d81a0802b 0x1daa2f7c11b10c1 0xc6424e472389ba) (w 0x10431943198932 0xbc31c476b8066 0xcba3b5c76b0d02 0x15f40d34797857e)) (q (w 0x206e020877e8f97 0xe723eec1250fb9 0x29c336482980fe 0x19d2417c6c30d02) (w 0x20c6369868f014e 0x2232426c4a70931 0xafc198485780fe 0x9d242fc6f10e6a))))) (q (q (q (q (w 0x1bf618c84990dfa 0x1eaa424c8490a3d 0x39a430c4d70c5e 0x2676041898f817e) (w 0xfca3b9c77309f9 0x241416749a180d2 0x26be21f846c935b 0x9c24d8c43f08cd)) (q (w 0x19c26c49b38412 0x5540a781ae936b 0x26e615d846c936f 0xc0a4ddc2930ae1) (w 0x26f61f9885b0092 0x26fe0db81711055 0x12ae0b884ab0931 0x9d24e0c7990db1))) (q (q (w 0x26ca4e1c16f0c0e 0xd1c37849b38406 0x271e1fd8678938b 0x19224e4c6cd0231) (w 0x195a4e5c677078a 0x120a4e6c711078a 0xfec33544838dc6 0xde4168466b8d92)) (q (w 0xfcc42d8302939f 0xddc4de885c8607 0x39a42ec1750186 0x274603089bd809e) (w 0x1ce24e3c9c70e25 0x112427086a50c22 0x25e60ba897893a7 0x1c824eac1750939)))) (q (q (q (w 0x26d44a149d7938e 0x21360b8884c936b 0x1616e80050021 0x604002854b0215) (w 0xd7a002c05500ae 0x7cc47d4011856e 0x15e17883e480ab 0x1d720c0c1670915)) (q (w 0x119a16ec2eb05c2 0x1214434435f88fe 0x21a608681710a97 0x23ee25284790571) (w 0x20724ecc2ff0675 0x1e5431549db8472 0xeec32747958876 0xba424249dd8d7e))) (q (q (w 0xed41dd865893bf 0x198c1db871e93c3 0xf1432a49e193c2 0x27864f087010df2) (w 0x6b24f1c2f10e7d 0x6d24f2c15f004a 0x1d424f3c15702a6 0x9ca4f4c2b1060a)) (q (w 0xd429e49eb83c6 0xf3420249ed8b66 0x10162288480879b 0x20a2240c4251179) (w 0x108449f48298852 0x232e21588ca917b 0x24aa212c4250ab5 0x107c3bd455b8852))))))) (q (q (q (q (q (q (w 0x114e22988fa9257 0xbd2402c805117d 0x108c31642a38546 0x47e080811e85eb) (w 0x274a308c4490c21 0x10a43d1462d89be 0xaa620c82a88f47 0x25022ddc41b0b75)) (q (w 0xf4447644218842 0x22fe0f789b487a3 0x267a2f4c4230bd1 0x64425848fb8092) (w 0x18bc27984d6927f 0x20de01288369283 0x116a4cfc3f507dd 0xd1c32349b58876))) (q (q (w 0xd1c33649d38dea 0x46c0da49ef8c62 0x81411549f1804a 0x8ac03482d093e7) (w 0x1bd415f873893eb 0x23c0f6823093ef 0x27ee4f482d293f3 0x241424248fb91f6)) (q (w 0x130422c49fd88ce 0x28060bb849893ff 0x280e24c83190969 0x11b2502c72f0231) (w 0xe3c1d449ad935a 0x28260b881ae940f 0x1362505c1eb10c1 0x131a506c1eb0c3e)))) (q (q (q (w 0x113c08c44c786ca 0x28460ef8118941f 0x16721c7c38f09e1 0x2774359456b8ad6) (w 0x3144d082728b3b 0x277603384da9343 0x14f2509c37509a9 0xa4413a407380e6)) (q (w 0x9e250ac2791422 0xb8442a4a1780be 0x8c242ac3a9075a 0x126250cc13500be) (w 0xfca50dca03032a 0x24c1154a1d85da 0x288609a8228943f 0x269a4cfc361133d))) (q (q (w 0x75c10e4a23812a 0x26cc4db8a0e944b 0x28a61478272944f 0xcc245cc8b91135) (w 0x8ba515c77b0b8a 0x1d432a4a2d825e 0x1dc359465580fe 0x147a32ac6550c9e)) (q (w 0x49439b405d80ba 0xdd44c946b38d7e 0xb8c175874a9327 0xae41cb898a85d7) (w 0xfbc42d899305d6 0x10419842eb86ea 0x1fc10f498b857e 0x68400c817e945f))))) (q (q (q (q (w 0x1fc3e74a31834a 0x116c26e886c8f9f 0x15042f884fb0f42 0x203432c44fb8ed2) (w 0x282c281889a90db 0x28d628184d89467 0x286a51bc2390535 0x8aa25cc4990972)) (q (w 0x1aa251cc1ed0d52 0x10406e46a980c2 0x207611d881c9477 0x229a51ec1eb09b1) (w 0x44c43148a780d2 0x280c0cb857090c7 0x21f2501c1750932 0xf0444f4a3f80c6))) (q (q (w 0xc4e18989a6913f 0x11ec4b84a41826a 0x27ae05d89ea9487 0x27f2522c00d0255) (w 0xc4a523c46713ce 0x1edc09a89fd02b6 0x29261bd88428627 0x1fa2337c15f0cdd)) (q (w 0x17f42454a4b87f6 0x1bfc29187028917 0x9e433783f0949b 0x4d404788988cdf) (w 0x29460f48278949f 0xd7a529c0af0a5d 0x107c469435f8262 0x129417e849a94ab)))) (q (q (q (w 0x295e01281b4894b 0x14ba0d6c11b0359 0x57c0d84a5980f6 0x251e1fd89468363) (w 0x11da52dc2850a6d 0x297622d845f05ae 0x1322424c1671091 0x17b4085843d09c2)) (q (w 0xec01a853a887b 0x6860b081a08bdb 0x1a0a52fc01b07cd 0x65424d46838caa) (w 0x59c13041958316 0x298621d84cc8937 0x28a459c15b1165 0x180c25040138026))) (q (q (w 0x189c2fd848e8c07 0x17e452e4a638876 0x814104822894bb 0x8a60208424840b) (w 0x244a532c5ed12c1 0x4bc1c3491383da 0x29a611d866894cf 0xa5a0eec62103b9)) (q (w 0x18861398279031a 0x2d629a85530169 0x1ab229ac53b12c1 0x46c0ce8553836a) (w 0x772535c1b9004a 0xd242d941dd820a 0xa7a536c3b30762 0x29c611b8a6f8386)))))) (q (q (q (q (q (w 0x1f5e03f87d70b69 0x2d2145c56b0515 0x9e205ac037007a 0x15ae0ba8275132a) (w 0x24e63a489d31271 0x21e24cac9c50c85 0x11fc23548798152 0x1e0c2d0880e938b)) (q (w 0x29d61a386e494e7 0x193a0e3c1c70365 0x192a4a7c82d129e 0x29de1cc865500f2) (w 0x125a53cc0771475 0x156c35e4497924a 0xc2401d89ec924b 0xf8c1f2898106fe))) (q (q (w 0x1ddc3fb82d90aca 0xfec31387e90a3e 0xfec43c437f8152 0x17541ee839c90f3) (w 0xf763bd87770efa 0xecc1d883ff0f19 0x191411d863493db 0xa7414d81bf14f7)) (q (w 0x29fe11d88d294fb 0x19d4540c0a90e19 0x2a162d789609507 0x1c34350872706fd) (w 0xdfe33a86dd0d1e 0x29fe33e8a7f0d25 0xe1a542c2431509 0x112427c4a878266)))) (q (q (q (w 0x9fc0854a89889a 0x2a2e2d78243048e 0xa7c08d8233045d 0x1fc35a4a8d834a) (w 0x15144c046f78dee 0x29b629f8a6c9303 0x1fa43fb830907c9 0x14d2547c3f90c4e)) (q (w 0x4b229ac7270dba 0x68a548c9590ade 0x10e422f416182c2 0x2a5615f845e9527) (w 0x19da54bc0190a75 0x8ec3794a6994d2 0x8ec3a44a998d62 0x1c9c36e878c9537))) (q (q (w 0xd8c2d5478d8d42 0x14f454785b28b57 0x2a7601a803b01ae 0x183c2d9847103f9) (w 0x1ddc2f6853d07ee 0x184c1da803b006a 0xfe43bb4a9f8f06 0x22ea54fc3b5153e)) (q (w 0x62c08c48bb82ce 0x26d609289b48317 0x1cf2550c0a701b5 0x1cea551c6d702ce) (w 0x1a52552c6d302ce 0xf72553c6d9084a 0x4621eec3b700ee 0xafc39a4aa98e52))))) (q (q (q (q (w 0x1b4c114870c9557 0x2ab61e286d68453 0x2abe33283c50e91 0x2ac621689d70eed) (w 0x10d2328caad0ca1 0xedc3814aad93a6 0x2abc5564ab38cca 0x2ad617f8354955b)) (q (w 0x37406c8041105d 0x2a9e5538712956f 0x1c4a55cc4630759 0xeaa55dc6d90166) (w 0xadc1ec4abd8f3a 0xb342a48abc957f 0x1b640b3873e957b 0x15243ce88c89583))) (q (q (w 0x2af2464c457059a 0x11442324abd88ae 0x2b1616683aa9587 0xea41d682e107b1) (w 0x19ae33586c687b3 0x13be4208a0709dd 0x172363c0851101 0xedc37f411f823e)) (q (w 0x114417548418cc2 0x220614689ea85d7 0x1e5a4f5c21314ed 0x10644a34797884e) (w 0x107e20f8778928f 0x262a3b1c0610ec5 0x77c45c498b884e 0x107620e889e9173)))) (q (q (q (w 0x215a44fc20913e5 0x109c53c44298852 0x180e2258602884f 0x206a20cc41910f1) (w 0x108c515442b8856 0x106e20d89389037 0x1242bc90d1419 0x108c02b40058206)) (q (w 0x108e1a3832c80af 0x1b6a008c2b30021 0xa8615086df0842 0x19e236dc54704c5) (w 0xed436446df815a 0x27dc3ca46c58d8a 0x1d1c381873f0e72 0x24e61da870290f3))) (q (q (w 0xaec46c49f38e42 0x272e4e5867091b3 0x98a464c8c91579 0x2a8434a4a07814e) (w 0x602506c6d90cf2 0x4fc2c284470896 0x9940d3818303ea 0x150c0b3874f1176)) (q (w 0x15742b087c30bf6 0xed438d45618166 0x1b5a2c2c7430dfe 0x17bc22f46c58d8a) (w 0xeac1b082bb099a 0x7a450f45ef8752 0x29de0b781189457 0x1fba53cc1ed143d))))))))) (q (q (q (q (q (q (q (q (w 0x22e44a04aa18126 0x7ac30b886e9173 0x11c4fd833c8c2f 0x2b26049886a958f) (w 0x4e444c4acb83d2 0x8c209cc085101a 0x3bc4ca4acd80d2 0x2b46216852c959f)) (q (w 0xfba569c04301fd 0x240c1fa87b10c3a 0x240c09c86609207 0x2b44312827b052a) (w 0x2ec05f837e9207 0xdfe3568903018a 0xebc1da83a91499 0x9fc29a811e9207))) (q (q (w 0x2a9445d826503ea 0x1c9c36e86a10e76 0x1b4c059851f0a8e 0x1984124880e823f) (w 0x99607580e90c86 0x251c3bb83611205 0x23c13286750f62 0x17743c185a10da6)) (q (w 0x27fa29ac70d0ef6 0x1e0427c81fd05aa 0xd8454e890308e2 0x16fc24083e707ee) (w 0x2a3c08f860f090e 0x1c401d80350bda 0x8a445088cf0166 0x1a8438685350d1e)))) (q (q (q (w 0x184c36987270dba 0x1dec2ee85450f06 0x198208fc6290be2 0x7ec460885101de) (w 0x168413286750502 0x2a9453142298f06 0xaec37888770e76 0x29343a0839b1316)) (q (w 0xbb41b0837706f6 0xd041fa83f107de 0x17542e287810eee 0xddc48142658ef6) (w 0x9943af8585010a 0x10b408f82290d1e 0x2dc3d8411f8da6 0xe6c04042298182))) (q (q (w 0x7f422c82490982 0x11c416a858b09f2 0x17242a7834d0556 0x17b429780010c1e) (w 0xbc020803b006a 0x8a4347877d01b6 0x15142ea85f1061e 0x18a43c087770c26)) (q (w 0x1b7435087830ef6 0x17c0338903014a 0xdfc3568213023e 0x1d844e640818e6a) (w 0x1c4046864b0ca2 0x7f61b684d8823f 0x2942132c0931131 0x104c1f742ab82ea))))) (q (q (q (q (w 0x116614a862486ff 0x17141d785690b09 0x1bc44ca877b0f02 0x23c07387f30086) (w 0x255a238c081085a 0x240c3bb44818a8e 0x11c402f80670452 0x162c13f86108453)) (q (w 0x168412488c112be 0x2a2c14f44718f06 0x1684029834b0fb6 0x3d432140538f06) (w 0x11c433080530a6b 0x19822dfc3f70a9f 0x21411345c981ea 0x8cc124812f0cc2))) (q (q (w 0xa3c1498a551552 0x2b4431281e904f6 0x233a040c68f0102 0x1a8438687b10b7e) (w 0x1dec2a287270dba 0x16fe3bb8781061e 0x9421d889101b5 0x1bc417f833d0e76)) (q (w 0x1d041cd82bb057e 0xd841bb837b0dfe 0x16fc1f583ef05da 0x1ddc3c083f50682) (w 0x17ec3bd85d50a8a 0xa8a2dfc6270c16 0xf9c00382ef0036 0x228405988cf151e)))) (q (q (q (w 0xd841bb843b0e1a 0x2143a089030bde 0xf043af8585114a 0x17c42df83af077a) (w 0x18a42a285dd0c16 0x1a84216877b0c4e 0xae2151c6d30e4e 0xbbe40483d311da)) (q (w 0x1a3c39a80810545 0xea42c240818452 0x1ec43bb42a3875e 0x36a2dfc0bb018a) (w 0x1e042a283f70a9e 0x31c3bd8a8f0eee 0x1c9c36e86a10e1a 0x1b4c05282290d1e))) (q (q (w 0x17c03382a30b7e 0x31e39a8081085a 0x153e0858007152d 0x90c123817d01b6) (w 0x7ec52a88b70a8a 0x19d4140877b0efa 0x16fc36980c7017a 0x10b402f80670546)) (q (w 0x1a3c39386dd0d42 0x20604080a50452 0x952063c27b0c49 0x1ac097820b013e) (w 0xde453c88a50462 0x1d0a04fc09303da 0x148c34a40818102 0x41408384cc8417)))))) (q (q (q (q (q (w 0xaf42d9853d0453 0xd9445e842100fa 0xaf629187128547 0x1dda2dfc5230e71) (w 0x17be21689d71272 0x133416a84e103b1 0x10ec1b2839b00b2 0x1cfc38187470e72)) (q (w 0xa8454483f707f2 0x1dec2ea87770f02 0x27cc314860d0ed2 0x183e1b28a6083b3) (w 0xb543ed8a850535 0x18941b2839b04f6 0xfe438187470d4a 0x1e041508a8907ee))) (q (q (w 0x1da43bd85d50eee 0x27cc3c185a10c52 0x20429186ad085a 0x10b40ec47619596) (w 0x95c155852303b3 0x1d8604087610426 0x18b414f81830535 0x16841fc87470dc2)) (q (w 0x1e0c3bb858b0f1e 0x1f64063829a8c5b 0x31e3b08a2b0466 0x5d422085231171) (w 0x1a523b0c1eb04f2 0x4e4047866507ba 0x185c5658523149a 0x31e04080c70ec2)))) (q (q (q (w 0x31c09cc2bd0101 0x6241ef88b6818f 0x10ec0c0848f0c06 0x1a9439c8243048e) (w 0x2b043a3862d0e7e 0xfe431385fb0db2 0x25408f41818eee 0xf761238a6e823f)) (q (w 0x2a9c1fb83f900a5 0x1b6435286e10c8e 0x1ddc3c085450e62 0x228c34c40538ef6) (w 0x2a9a1efc103020a 0x19940748695153e 0x1a9437089d708e2 0xfdc1da842d0db2))) (q (q (w 0x151425f852307f2 0x1ddc31487691512 0x1ab452683b50ef6 0x148c04045bf8b7e) (w 0x47c30e89028ec3 0xed41e28a4d023f 0x14fc01281608c3b 0xcf42d985af12c2)) (q (w 0xb544fb8243048e 0x1b84210862d0576 0x1d1c39886d90d4a 0x16041fb83f90682) (w 0x147c3bb87810baa 0x14a0b0c3b50ef6 0x275c3ecc0e901ea 0x1a942388665085a))))) (q (q (q (q (w 0x1ddc1fb83f90db2 0x47a404c7390dc2 0x584526877b0a8a 0x20241e286ad0a46) (w 0x47e04080c70a46 0x47c06385bf0101 0x47e08f81ed1592 0xcf44d5804700a5)) (q (w 0x1d1c21082bb13ee 0x1dec3c085d50682 0x31c08f8a4d076a 0x12b20b0c0810a46) (w 0xbbc08c8483039e 0x1b1c4fa8a6700a6 0x18b4332823301d2 0x1ccc35286e108e2))) (q (q (w 0xfdc1fc89d70e72 0x24c36c842d0eee 0x47c0b080810ec2 0x129c25e42ef818e) (w 0x92c36889c90392 0x1b5432887ad0f2a 0x120e15d86cd0d9e 0x60c12d8a8f0c21)) (q (w 0x132c0ea829f0536 0x117c27b8107054e 0x1e0c2d083bd08ba 0x1ce4314860d0be2) (w 0x24c1d783ab0576 0x120c29187470466 0x287c08d812f0b3e 0xd841b78069159a)))) (q (q (q (w 0xbbc1d789030756 0x47c06381610126 0x148c36c41618102 0x1992177c081054f) (w 0xfe44eb84710fb2 0x1ce435286e107ee 0x204291842d0eee 0x29341da80c705de)) (q (w 0x27e08f8161013e 0x31e0e6812f035d 0xe6a04fc09f0271 0x17ec337411f93ee) (w 0x189c0f4843b07ea 0x1ce43a3873f0eee 0xbfc08f4139813e 0x17541f783f106c2))) (q (q (w 0x1c0c3bb877b07ea 0x4e604f8139023f 0x5863bb83f51275 0x27ca09cc139013e) (w 0xebc04f842d1542 0x4e604085230272 0x293208fc161023d 0x5861d783b51542)) (q (w 0x59414d82470c05 0x123c24484e104b2 0xd841768059099a 0xfd418783ef07e2) (w 0x10ec2d0860d0bf6 0x18a431387770f02 0x1d1c36c873f0f06 0x16608f87390d4a))))))) (q (q (q (q (q (q (w 0x16208fc0691161 0x27c0b0809f0272 0x28a02cc0810a46 0xfba09cc2e105ca) (w 0x16604f805906f6 0xfd404f81610eed 0xe5c3d5405980b2 0x27e0f6888709b2)) (q (w 0x2ac20b2c3510671 0x2ec2f742e58176 0x1c4a177c0591596 0x1dec2a2861d0302) (w 0x1c4a0c0c2ef0d5a 0x1620ecc25703b2 0x237c0ec42ef85ca 0xbbc1d780590426))) (q (q (w 0x21e20ecc05900ce 0x1e040298341158e 0x89c08d8ab1016e 0x1940c0862d0466) (w 0x14e02c81d900be 0x14c0c0c233143d 0x16403287130c5a 0x17c033890280a7)) (q (w 0x14e02c805303b3 0x1b643ff8ac1116d 0x6cc0128a0c844f 0x1f6c45b81b902be) (w 0x1dec36c85450ffe 0x30405e82270d5a 0x2952113c0c5014a 0x89c02942ef8466)))) (q (q (q (w 0xcdc0d9405380b2 0x19c25c849d075a 0x2b2c0ba897900be 0x89c4f982e4844f) (w 0x1642218053085a 0x297a113c059018a 0x1ce43a382a306ca 0x36c38983f70542)) (q (w 0xc3c54480b70d2a 0x17542ee860d13ae 0x1ddc3c086130a8a 0x10b43c1877b0c52) (w 0xa8602c8a4d014a 0xa8403281810c59 0x1640ec871300b2 0x1a542f68a0c8303))) (q (q (w 0x42c2c181c50dc2 0x5f40f982470ace 0x1f6c2cc829b00a2 0x1e4c3ff89d3116e) (w 0x184c2a283f51512 0x1ddc3c086d90b42 0x2f41ef87830ef6 0x58405280670182)) (q (w 0x16402982270302 0x58653a863a80a7 0x14e040852300a5 0x1e3a0c0c06513b9) (w 0x137402f89030f36 0x164032806709b2 0xd7419e405380a6 0x716291874880b3))))) (q (q (q (q (w 0x264a0ecc0530102 0x245c43b42278126 0xbfc16f42a185fe 0xb960f586148547) (w 0x136a0fec4e903f9 0x268a1efc1ed06f2 0x2b0c3ce445d8126 0x11c604988d088bf)) (q (w 0x2a1a241c3771085 0x27ac34144ad9166 0x13de0e987a089d3 0x542b3c52b0e89) (w 0x1d0a00ac0150a4a 0x49439a45838a56 0x1d122cfc6bd0f42 0x24441945bf8a4a))) (q (q (w 0x18561bd84d08bdf 0x1d2a2cfc59f0d55 0xc1419f43e187c2 0x1bd402b8712860b) (w 0x1b7c389461d8e7e 0x19be00a8a7e8c5b 0x10ca341c0310c8d 0x1d43ac4433802a)) (q (w 0x1f2a355c015146e 0x232a363c015024a 0x164600a83470b22 0x1fa2366c2f10e75) (w 0x543bb46cf802a 0x1b5600a87828da3 0x36236fc1cf0369 0x14da399c0150fa2)))) (q (q (q (w 0x1b4438d474b8486 0x10c600a84308eb3 0x234a3b0c0150fb5 0x49431a4777802a) (w 0x79453b47838c82 0x15f600a857c83cb 0x79613a81e504e5 0x271213bc15f04ed)) (q (w 0x2ec4a1479b8262 0x5436683308f3b 0x14e00a80528d9b 0x1eb614d827b0ae1) (w 0x1af227dc23b09f5 0x18a23e5c735024a 0x5440e4629802a 0x1f6614a879c8fa3))) (q (q (w 0x22123edc6d50bc5 0x2b4c07347e9802a 0x54040871a9013 0x1dce00a8772903b) (w 0x362419c0930461 0x5406e40d9802a 0xe6e00a839a81bb 0x36a21ac0150869)) (q (w 0x5406f40db802a 0xf9600a83e481bf 0x10ba1f1c01507c5 0x541cf442f802a) (w 0xe8600a83a0873f 0xf9a1cec0150739 0x5419643e7802a 0xcbe00a832e865b)))))) (q (q (q (q (q (w 0x1dfa198c0150661 0x543da477f802a 0x200600a88008f6b 0x1faa43cc0151119) (w 0x543bc47eb802a 0x16a600a85a88ef3 0x147a3c7c0150f1d 0x54313451f802a)) (q (w 0x1dee00a877a8c4f 0x228a315c0150c55 0x543be4885802a 0xcae00a832a8efb) (w 0xb0a2b4c0150ad1 0x5442f42c3802a 0x1e0600a878090bf 0x276a3cac0150f29))) (q (q (w 0x5448a488d802a 0x166600a85989147 0x292a424c0151091 0x5453148b1802a) (w 0x17600a805c9167 0x2a3a3eec0150fb9 0x5445b48b9802a 0x7ee00a81fa916f)) (q (w 0x108a3c2c0150f09 0x545564423802a 0x162e00a858a9183 0x29ca467c015156d) (w 0x5404048d1802a 0x228600a88a08103 0x762469c0151475 0x26043bd4015802a)))) (q (q (q (w 0x237e2ee877a83b3 0x19f2476c5d5073d 0x462274c65509d2 0xe8232ac60509ce) (w 0x25ec0d747d38fa6 0x245e01880dc922b 0xcba49cc2f90f8d 0xf0c2d948d991b2)) (q (w 0x1efc21a493b877e 0xd0c1fc8432928f 0xea4103838e92af 0x36a103c5210456) (w 0x5040bf438f814e 0x6940d1801d001a 0x15942c080dd01b6 0xddc44a417f83f2))) (q (q (w 0x17062e0843283f3 0xa724a3c947101d 0x5fe2d3829f02fe 0x2a324bdc54501b1) (w 0x14324c0c5a70b02 0x10141174207840e 0x94c1d5820705c6 0x179c217420787aa)) (q (w 0x147a171c3b50ef6 0x37e06f84058aca 0x2212217c1b90ec1 0x9ec3b0498b82ce) (w 0x157c2a08a2e9347 0xb9c1708876938b 0xb9e30484cc85c3 0xcfa304c1e9142d))))) (q (q (q (q (w 0xb9c2f1497592ea 0x2726128822a85cf 0x27f24edc13508d9 0x277623389e70976) (w 0x129e24c84a70df9 0x108237ec3650fd1 0xd941f349eb8baa 0x198c07d864493eb)) (q (w 0x27fe21d873c93ef 0x190a506c15907cd 0x9c43694a1781f6 0x28ee0eb86d2946f) (w 0x1092525c1c10a7d 0x2422506c0b3141a 0xbc06d49098daa 0x29861b283e294bf))) (q (q (w 0x2422531c07f0efd 0x17843384a6f8466 0x183431446718d92 0x29d60ba87ac94e7) (w 0x29de1dd80770739 0x164a53fc5d50ef5 0x5c40e3497b92f6 0x2a1653f83a0838f)) (q (w 0x36a543c07f0ef9 0x104545c77b0a8a 0x8e0118626951b 0x18aa547c0671235) (w 0x4ec0d74a978bfa 0xcf417c89828277 0x13a24c1c3530676 0x7d429c4a9d81f6)))) (q (q (q (w 0x128e0ba84a28a73 0x1e3a46ec14911b9 0x8ec3bb4a9f847e 0x2ac613d8776955b) (w 0x2ade148828d0231 0x2b061b282f107cd 0x2b0e35a86b10d76 0x1a143468ac10d21)) (q (w 0x2a940d346918d02 0xec41d985b29583 0x2b260308950958f 0x22da568c0251515) (w 0x1dea569c0ad0502 0x2b5615f88ed91da 0xc0c181ff103d 0x26c14f8099028e))) (q (q (w 0x70c3a5400381ba 0x26614e829b0382 0x26e1a4834b0b0d 0x20720a3c43b0e69) (w 0x7fe09a85210a4a 0xd2614782931551 0x2aa20ffc1ff0e89 0x8240d789b70326)) (q (w 0x92c1278aa895af 0x7fe0ff889895b3 0x15142d080030535 0x1b543be80170aa2) (w 0x1b74347877f0ef6 0x7fa001c7270d42 0x20cc37f4551811e 0x8cc03880030776)))))))) (q (q (q (q (q (q (q (w 0x1d0c0ff8223044a 0x154656c86610aa2 0x154412682511551 0x5bc56b82708aa3) (w 0x7fc11282230aa2 0x18c220887c8447 0x8960ba8911026a 0x1bfc1dd82490005)) (q (w 0x1c40428a2b0cc2 0x7fc111808f0e86 0x7fe29087448007 0x2a5c24740038006) (w 0xe7c37b86848447 0x8ec36b448f8842 0x1c3405986d28aa3 0x9244368562952f))) (q (q (w 0x264414d871f0466 0x18402f827304f6 0x21b6364851f0b4e 0x2212454c8a90a3d) (w 0x374347488583ae 0x2b5e0e6897e9323 0x42a1f3c36107cd 0x1014212410b84fa)) (q (w 0x86c12c829a95b7 0xc0a56ec13f028a 0x1d4256fc0c50c3e 0x5343d44ae185fe) (w 0x9d2571c1750366 0x25e2572c2950172 0x72c023897f0886 0x1e12573cae302ea)))) (q (q (q (w 0xa543b847858472 0x2ba602083308ee3 0x156a472c2ed11c9 0x4623e9c07f0fa6) (w 0x31c0d78aeb8392 0x200c38b41df83be 0x1b444cf839c9007 0x21044cfc6290ba6)) (q (w 0x2106420871a95db 0x1bc2577c8530ec1 0x2bc6356868f0856 0x1c6a4cac9950e35) (w 0x6e44844af38d9e 0x2bde0ba849895eb 0x1b6433c838f0d29 0x1eac4e4865495f3))) (q (q (w 0x18bc22a8063023e 0x11560f5889b10fa 0x226e0a788170231 0xe7a57dc1351359) (w 0x4cc44c4afd80f2 0xcfc18a833c95ff 0xcfe1da86d0862b 0x1bd2580c3610735)) (q (w 0xed43a44b038a46 0x148c1d788a5149a 0x1dcc3a44b058a4e 0x271c51e823309ba) (w 0x31405d80670456 0x1c8a583c1eb00be 0x1f7c48886a90466 0x246413d81eb026a))))) (q (q (q (q (w 0x206421f84548e47 0x24640c681eb0e46 0xb34238445590e2 0x2c1c22a874888e3) (w 0x115658285270a46 0x1154391c0530e91 0x148c39085270a46 0x28e444d823088ab)) (q (w 0x21c40c681eb0d52 0x28e651e80671232 0x1d8a22ac52b08a9 0x1bc251ec609031a) (w 0x283c3f34b0588aa 0x21c40c6889b0fcf 0x826104814f03d6 0x7ac26b85131465))) (q (q (w 0x1fe423183049467 0x283c26786070c2e 0x824062814f041a 0x144c3d582b70462) (w 0x8ac2278a390a06 0x36c34a430583d6 0x9414d85a10eaa 0x29405f8305099f)) (q (w 0x8cc13d82090a26 0x8c4115844f1472 0x36c347430583d6 0x940d3857f0a8a) (w 0x1ab430b846312ea 0x243405280c502be 0x24643d7878b0c46 0x28e41068a0f060a)))) (q (q (q (w 0x8ac0a7811b089e 0x2462182c1eb0462 0x8ac1828a330302 0x15144c8430583d6) (w 0x14c401281a70afe 0x4cc3568179092a 0x1c448882250236 0x18240af808f0126)) (q (w 0x28e41088a3d141e 0xc143b18a3f089e 0x22ac1ad804a8aff 0x5e421f84950a62) (w 0x13cc29682b30006 0x844289857f0a06 0x28e4304808f147a 0x1d8c51f844f0126))) (q (q (w 0xc1622a8b05060a 0x8ac11882091231 0x26ec258420983d6 0xed4218435b927e) (w 0x12c61da843488ab 0x1102281c7e70231 0x14c64d283751572 0x10422bfc0d5119d)) (q (w 0x112446e44118206 0xd6e1ad84ae8c2f 0x123a257c04911f5 0xa942d5448f8732) (w 0x14e27a8052854b 0x129a046c08d040d 0x16d4526420782ea 0x16ae07a8646894f)))))) (q (q (q (q (q (w 0x283a3c5c1970965 0x19f23d5c293051e 0x1efc22a47e78476 0x233e5358a2e9157) (w 0xcea46ec1b914ad 0x1e3a18fc751063e 0x1a0c34a475189ba 0x23ee55987808d07)) (q (w 0x1e0249fc1bf0c79 0x8e43bb499193a6 0xf8c0ac80da9467 0x199441186c082b3) (w 0x25fa1f1c7210e92 0x1b0a411c97102ae 0x1a0634086e50166 0x1b961bc81ef09b5))) (q (q (w 0x1b3a4f1c9e30e25 0x7cc0ee4a39868e 0x7ce2a886ae83bb 0x154635e823b0e85) (w 0x28f635e87d10e85 0x1a3c51fc0410de1 0x1ffe3ff86d894af 0xe6a535c1cd15d5)) (q (w 0x75c3a34ab3857e 0x2aac378426784ce 0x2ae601283309557 0x1de2575c3d50751) (w 0x5f42084b0580fe 0x10461318261003a 0x2c1e32582490d25 0x1eba065c2d90195)))) (q (q (q (w 0x20ec39e417982f2 0x237c02b46bb8d76 0x1ebe178832c80af 0x18d241dc2810cd9) (w 0x1fc2a286b11196 0x7ea46fc77d0ef6 0x59c45b4b09837e 0x1b74428817e9617)) (q (w 0x3ec586c6a10e4e 0xa6a587c4270cc2 0x32c2184b118aa2 0x178c14e829b0866) (w 0x15743aa85570b42 0xfec0b045578502 0x586368878113de 0x14da324c2490c91))) (q (q (w 0x8d411b89590342 0xc2418884888343 0xc460f68a188613 0x2592244c43f0301) (w 0xed43c0496586da 0x248c17082b893df 0x28662e2833085c3 0x2542589c57b02d9)) (q (w 0x943e94b1583de 0x22a608d88a88fa7 0x117e232850708bd 0xb764b482dd0571) (w 0x13324b4c3470f01 0xbc0bf4a7394e6 0xd94389417f837e 0x1cac26386fa962f))))) (q (q (q (q (w 0x131e22684470e0e 0x1a3a37dc9f50e25 0x2842395c643005e 0x1144117823102b6) (w 0x28464298908845f 0x147a1aac2fb06a9 0x17541ce417f82fe 0x19c03182089633)) (q (w 0x314528487d90fa 0x2bfe57f844294a3 0x142e53c850b1149 0x2a1253cc3d50fdd) (w 0x1ffc3bb4b1b80fe 0x1f4e15d87d2963b 0x201258fc4bb08cd 0xdc426a83ef0a22))) (q (q (w 0x27f21b8c18106f6 0x156a0adc46702b6 0x15942ca829f119e 0x1e9c1d644d58b4e) (w 0x148c33c451186f2 0x1142bc47a78cea 0x233e2808888900b 0x23aa590c3150571)) (q (w 0x152459048eb87aa 0x9441e4549859a 0x1c6402b86e69643 0x3640158a5280af) (w 0x148c3a0402b81ba 0xfdc1a285b28e83 0x255c49d86d10f02 0x242249dc77b0bce)))) (q (q (q (w 0x251a122c1bd048a 0x207a4a3c249078a 0x1704196481f846e 0xfcc1f782ed07ea) (w 0x2c8e11f821e8b83 0x36a57ec3bb15f9 0x1d842b281b91642 0x80c3ef4b218a3e)) (q (w 0x2c9e4d38052964b 0x2262594c2db0c2d 0x4d40294b2b826a 0x1d063a08746965b) (w 0x11aa1abc2c906ad 0x6ba0a6c157029a 0x1d1e501817510fe 0x16a243fc193144d))) (q (q (w 0x96e3be877704b6 0x9c2597c0491359 0x4d40d78a2110fe 0x5ec042886290ff) (w 0xfc4176889082f7 0x2941bf841306c2 0x128429785fe9123 0x17400d800b030e)) (q (w 0xc3428f8581034e 0x19820c3c43b0446 0x236448b44a18a56 0x26bc3a045ff8062) (w 0x6860d0812691b3 0x26be1fb83f90b0d 0x23824d2c9a50e81 0x171c19748e185ba))))))) (q (q (q (q (q (q (w 0x171e42789d0865f 0x274633080790d79 0xd9432b83bb0e21 0x12821cfc39f0742) (w 0x2a4399465780ea 0x2cc620383ee8e67 0x1d0226dc4db0e81 0x25043a047bb8f76)) (q (w 0x1e5403388e89283 0x28aa474c1750e7a 0x23a40d981b914de 0xc143a082650236) (w 0x23a649e8737064a 0x1a4c2b8827b1641 0x27a447482d294df 0x36c012896d12ea))) (q (q (w 0x294537877b0a8a 0x2fc34980c500be 0x2a1c35f42d388ae 0x1cdc49e87df0e02) (w 0x19405f869305a6 0x1a4a169c0a500be 0x23a6012804901ba 0x94024877f0d25)) (q (w 0x27a621781b292db 0xb4c13a827b12da 0x6e44d1857092db 0xa5433b49a3835e) (w 0x216c38881d90e92 0x1c0433180a307a6 0x1a4397807f00ea 0x151447440a380b6)))) (q (q (q (w 0x18405182210b26 0x26dc2b8827903a2 0x46c0248693004a 0x1afc42282d302a2) (w 0x25b2051c9a3025e 0x4ec44a870100fe 0x1afc3f981930d26 0x7a40308069140a)) (q (w 0xb4c2b8827912c6 0x1c0416880a38146 0x1cdc03480610c1e 0x18a430689370e82) (w 0xc0c388412f83a2 0x28c034873d025e 0x120c28d8748825f 0x9419882bf0e02))) (q (q (w 0xbb40cb8a0515c6 0x4bc4ea897915ee 0x1cdc379877b0b8a 0x78c49b84430146) (w 0x2812051c2790ae2 0x1d244b182750526 0x28c217897e825f 0x39a051c27504f6)) (q (w 0x5d409741518086 0x2b42051c1750146 0x28c05f8693014a 0x4be0e287428147) (w 0x1d020cbc9370e81 0x144c48341d9939e 0x135c31789430527 0x10c2169c1ef0302))))) (q (q (q (q (w 0x1d4c3b043319206 0x2a3437a44d78da6 0x198e1468a0e8a37 0x13b647984ed1111) (w 0x5140eb82350821 0x1c060e48a088823 0x1d02397c7f50e81 0x79c3a0437586ea)) (q (w 0x139e273874083cf 0x1d02275c4eb0e81 0x10fc3a044d989b2 0x13c625f84f0887f) (w 0x11120f7c1ef0e81 0x134c3a04445897e 0xdb61b6874089a7 0x1d021bdc37b0e81))) (q (q (w 0x7ac3a0437986f2 0x7c625f81f083d7 0x1d020f6c1ed0e81 0x12fc22146238c46) (w 0x1fd643787408887 0x1d02437c8f30e81 0x23c43a044e389c6 0x1d763ae874091d3)) (q (w 0x1d02443c8870e81 0x23d43a0462f8c5e 0x1816302874091e3 0x1d02452c8a50e81) (w 0x14643a048f3925e 0x23d647f87408a33 0x1d0246bc8d70e81 0x12fc46a48ff92fa)))) (q (q (q (w 0x241e4a1874091ab 0x1d0245fc8bf0e81 0x282c3a0486190c2 0x24de5098740925f) (w 0x1d02488c9110e81 0x246c3a0485790ae 0x243648687409237 0x1d0243ac8750e81)) (q (w 0x264c3a042eb85d6 0x1aa635487409287 0x1d024aac9550e81 0x1e943a0496d9492) (w 0x13be25f84ee8f4b 0x1d02444c8890e81 0xf7c3a0409f813e 0x244e489874087bf))) (q (q (w 0x1d020fec1fd0e81 0x6043a04227844e 0x1e763ce87408303 0x1d023cfc79f0e81) (w 0xf843a041e583ca 0x13ee27d874087c3 0x1d022f7c5ef0e81 0x21c43a046158c2a)) (q (w 0x23625f808c90e3 0x1d024beca350e81 0x3943a046558caa 0x264e547874081cb) (w 0x1d024d1c4bf15cd 0x26c43a04225844a 0x246648c87409363 0x1d02348c4bf0d21)))))) (q (q (q (q (q (w 0x140c3a04305860a 0x82610487408a07 0x1d02298c5310e81 0xb943a0447188e2) (w 0x1f663ec874085cb 0x99a0bcc1790e81 0x1b943a04267897e 0x122624487408dcb)) (q (w 0x1d02288c5110e81 0x12fc26342dd85ba 0x26de25f8afe898f 0x1d024e7cb150e81) (w 0xc443a0496592ca 0x142e28587408623 0x1d0243ec87d0e81 0x233c3a0437186e2))) (q (q (w 0x27564fc8740919f 0x1d0225fc4bf0e8d 0x23843a047478ff2 0xb4e16987408ff3) (w 0x1b4a276c4ed0e81 0xf5c00947418ea6 0xf5e55787208027 0x12fa470c3750605)) (q (w 0x28c29383ad0a42 0x1ddc14e823b0372 0x1b542d080bf01ce 0x1a42b8827b0122) (w 0x197a051c0bf04f2 0x8ec11c873d11d6 0x9ec03480a30eee 0x28e05f857104f2)))) (q (q (q (w 0xeb452182bb0d99 0x1714377802505a2 0x24407387f30ef6 0x21743858445017e) (w 0x1c940b781e30232 0x3fa25fc0a302ea 0x33c44b83a9013a 0x9cc32fc06b041e)) (q (w 0x39c0b78043097e 0x12fe05180bf0122 0x8ec39e85270e75 0x1a4139827b0eee) (w 0x2fc0518175097e 0xde40b7865e8147 0x28c0cb81ef120e 0x2fc04880e70086))) (q (q (w 0x33c107806e8147 0xea4035809d072a 0x1bc43d7870c80d7 0xebc286406f932a) (w 0x265438d88d50f02 0x4bc29385210a52 0x9ec3bb82330476 0xde41b7806904e6)) (q (w 0x1ae0358272813b 0x3fc3c08715156d 0xebc29383d5132a 0x1f342d087ac819f) (w 0x33c09787a10476 0x25c408d81ab0ae2 0x7440f7844508ce 0xb441d4843700d6))))) (q (q (q (q (w 0x121c02187f3013a 0x2fc04880e70146 0x1dec2e2806e80d7 0x2ab409785270a52) (w 0xddc034827304f6 0x39c02180250fe6 0x162a037c0bf0122 0xebc283812f0476)) (q (w 0x1ac037846f0752 0x9ba035c0910146 0x226411981ab1562 0x39c4a58a2b03d2) (w 0x1ae05f806b0122 0x17aa037c0c10e1d 0x1fac21881b90902 0x28e4a78908813b))) (q (q (w 0x16a2067c2390cc1 0x10ec245420f83ae 0xed4388426f8c56 0x1b4069436f8e0a) (w 0x1c43ef86f680db 0x126c1008022872b 0x10de28f854703aa 0x1b42240c0251029)) (q (w 0x83a245c6c90cd6 0x126e33086bd0472 0x88a25fc1d71315 0xac455f450782be) (w 0x19ae53f88bc8cbf 0x2c406d801b13e9 0x1b4416a89af0a5e 0x1514335807d0f02)))) (q (q (q (w 0x1362377c77b0bba 0x253c468470b83a2 0x1c5617e879e8e1f 0x4ea392c23b0535) (w 0x19c209dc10d02de 0x8ec3b646718ac6 0x1ebe0548a8c8edb 0x205610e8a450435)) (q (w 0x250a42ec1231041 0x225e4d2818100c2 0xb0a385c4dd0e15 0x279c08c489986ca) (w 0x275c4ca8af291d7 0xad422888b493cf 0x22d642086d0856b 0x27e603c866b0e25))) (q (q (w 0xad2504c7a90889 0x1c44c042b5889e 0x282e22289ac889f 0x22d64eb88b50e35) (w 0x291a2ddc3650b75 0x289c09c4a13965e 0x1eac0a68809059e 0x2b94024806100b6)) (q (w 0x1ea44a88967035e 0x2fc509844502ea 0x231429085250a46 0x2fc4b18aa88273) (w 0x266c1478aa88f57 0x4c405f87ab0356 0x4e646285230272 0x2fc2b881ab1335)))))))))) (q (q (q (q (q (q (w 0x119c25d8744851f 0x12ee2228049036a 0x16841cf88250535 0x87c2c987cd0baa) (w 0x78c4ce8071129e 0x1afc05f8a0501ce 0xebc476439f8092 0x188440b82110a1a)) (q (w 0x1eac1468aa88f57 0x2fc0988527051e 0x2fc073807100c2 0xe7c23082bb0092) (w 0x12ec098811b0576 0x39c47d886c873f 0x267407188430806 0xd0415c8975017e))) (q (q (w 0x25cc18a845105d2 0x95c222839f08ca 0x2fc4b143158092 0x2b8c25c8a0f073f) (w 0x12418a8175107a 0x1244ee81b4862b 0x16843924403888a 0x266c10f827b0f9a)) (q (w 0x253c201811b1296 0x2b2403884f5133a 0xc5402480bf01ce 0x282a18aca4f149a) (w 0x13c4286440382ea 0x21cc167852d0566 0x29ac0ab814d01da 0x289c4b1856b141e)))) (q (q (q (w 0xad44d68445017e 0x100c09c81af062a 0x4620a6c139062a 0x6ac15a8157873e) (w 0x4e418a814d0262 0x1ddc4ce894e829b 0xa3c3d4439f84f6 0x11464dc88ec8807)) (q (w 0x1114526899d13c2 0x38413944618806 0x11442ce85a903a2 0x11840788a4d129e) (w 0x1c42070c403088a 0x1f4437d86f505e2 0x2940618ac30d76 0x169c31387f701ce))) (q (q (w 0x1c407042f18a3e 0x6e42018a4d05e2 0xc541cf828f036a 0x26b2070c139029a) (w 0x22d2178c445062a 0x14a414689e701de 0x18c1818527051e 0x464178898f017e)) (q (w 0xc5415a844506be 0x5d45718156851b 0xc5407082b5051a 0x2bea070c14d0272) (w 0x53407081351412 0x3863568139062a 0x1f9209cc8ab0e49 0x148c08b81150222))))) (q (q (q (q (w 0x214c14e41118e52 0x45e4f98748822b 0x168a0abc8310ef9 0xa3608883a30796) (w 0x1b02147c11709fd 0xae215ac66513f2 0x4441e942b98222 0xc5608887e085e3)) (q (w 0xf1a1a7c111069d 0x444441439f8222 0xf1e088886e8747 0x233208cc1110231) (w 0x44420643d38222 0x103608885788807 0x261a16fc11105bd 0x44438444518222))) (q (q (w 0x119608887c888c3 0xd4225cc1110f89 0x44450a43518222 0x13c608888548977) (w 0x125a27ac1111285 0x44448f44978222 0x59608881648af3 0xa82113c111044d)) (q (w 0x4440f242a18222 0xf8608883e083cb 0x19522cec11110c9 0x44455b45a38222) (w 0x62e088818a8cab 0x77a1a9c11106a5 0x44444d41df8222 0xc7e088831e8d77)))) (q (q (q (w 0x260a37dc11114d5 0x44415147098222 0xb7608882dc8547 0xb82394c1111009) (w 0x4443fc42e18222 0x13b608884ec8f57 0x225a037c11100dd 0x4441e647c58222)) (q (w 0x44608888ea879b 0x2124297828314b5 0x48c25f81d70156 0x1e459140ab823a) (w 0x48e10b8908823b 0x1b823e4c3d3124d 0x1d3416e46e18a46 0x248c0b247e1887e))) (q (q (w 0xae41cb87aa82cb 0x10fc47488fd126e 0x249c16681648f57 0x1b8436e416585fe) (w 0x1b862908a028dbb 0x1fcc03180610e8d 0x1fe606182088e8f 0x952402c1cd0369)) (q (w 0x289c49748098142 0x21561408a06904b 0x18c06c80a5109d 0xe8c1f7486580e2) (w 0x237406e43a385fa 0x21be2d38565053e 0xcf2439c0c50555 0xc0428784990356)))))) (q (q (q (q (q (w 0xac415988d70c0a 0x14a4292848513be 0x23643ae81530a56 0x25020a9c43f0352) (w 0x5dc0f681130a4a 0x54c09a843f10fa 0x18ba089c52911b2 0x143c302448583da)) (q (w 0x44c397831908a6 0x1d740a984850a52 0xb241804113887e 0x10fc18c89550572) (w 0x4342a541538226 0x14ac25a8a1b0366 0x1cbc0f68301066e 0xacc089831912aa))) (q (q (w 0x14a421f81530c5e 0xbec15c41538a4a 0xde416743018592 0xac4229c529078e) (w 0x44c21f8301118e 0x25c2180c8f10a4a 0x21a40bb81190222 0x7bc29481ed03ce)) (q (w 0x18bc463852b066e 0x23c418082b3056e 0x4460a98113087e 0xadc0bbc52b11ad) (w 0x54c08884930a4a 0x149422981128603 0xac40bb41138602 0x54c08884930a4a)))) (q (q (q (w 0x43c29484f282ef 0x6ac1aa887d026e 0x10fc30282b90a4a 0x124c0bb8113063e) (w 0x4de18081530222 0xd56087847f09e5 0x119c1aa85a313f9 0x44c3a681370c0a)) (q (w 0x64418081770572 0x10fc0a985250222 0xdc05880da8223 0x1ce36e80728163) (w 0x792089c1311009 0x1d5c14d41378cc6 0x1d9406d415381b2 0x64600186d282ef))) (q (q (w 0x13fc27e84e10c2d 0xd561f484f08603 0x2b8c4e189630231 0xe34278445382ea) (w 0x5c0ee438d882a 0x16d42ad8221145e 0x77636e85650b2a 0x22ba20ac7d10d81)) (q (w 0x121636e83f907ee 0xaec16685bd1499 0x7e604981f88927 0x3ac4de4499896e) (w 0x14fa279c08f016e 0x1ddc12281bb03ea 0x8e4446893b0b52 0x17dc16e450f8dba))))) (q (q (q (w 0x1baa2a5c43f10ea 0xea22d1c2b905ba 0x4c408c45bd86f2 0x181629188691402) (w 0x198e3828ad30d91 0x1bae36883fb0e19 0x1cbe158852310d1 0x1c342f383fb0661)) (q (w 0x198c3a184f90c32 0x11ec28980d30f4e 0x26c4237872f0232 0x79c02d84dd0c0a) (w 0x1b941ef84db1112 0x16f41d7818106f2 0x23c418d83170a42 0xac418c84a902be))) (w 0x138c2a585a30222 0x181887e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(1,131953946189999),(2,3033037474736217297269997036726999103628779534),(8,1008923428546789520),(9,75263048690874751508447377),(10,136354878382177),(17,63779392602162),(21,963203791195364248658964037649),(41,126456119107681),(42,1378133375638200343),(43,70730425516595134570651674),(44,1085481322938507406),(46,26391433527334),(53,118210050777247),(54,8117414168678488031372),(55,1040451924875534486),(57,15089589791725851959306),(64,1117024664419754081),(70,75264487744112170787610739),(76,117277610963816738579562513),(77,117269494288329120636485649),(78,433321934195562145398305284122),(79,76171477216193176596111474),(81,136351656902704),(85,19109822904843713711790809726998298653),(88,1288079526508879883),(90,1825612478804273427332050008104975),(99,1085468127255675049),(101,3166841946426044148030950735741819418986127386),(102,16174727222),(103,131951596347447),(108,157232243359766),(109,157232243359758),(110,157232243326990),(111,17044175241230),(112,69823362131476081516896302),(113,120410684514446),(114,1139547610090717298),(133,122105197404644304371384354),(136,1058472921126355058),(137,1085494515534733454),(138,1441283833832013884),(139,1135043460573347929),(140,12081004712),(142,11437526309087280939033),(143,14161477815),(145,30239791308823),(147,11437499272096421175334),(149,10847144907794660253702),(150,10847144912192706764806),(151,2031736),(155,562081301574764766021884788850),(156,4464548965584940269623),(157,8486344547104082747565),(161,1000363755031125274863698772038),(163,1080990362124509283),(166,4685766513304089212805740812460078),(168,788217356300238993),(169,270246766048395286),(171,8855274911783163518998),(172,3394610782210705539086),(173,9150666051479267647654),(174,7416487435123968778406),(176,8043708243432174264408),(178,8892389116448727556303),(181,10994736874783114616842),(182,10994736881380184383498),(187,252227969492402190),(188,70729097265501268822294642),(189,74962034730104752700743831),(191,3689646078158121984017),(192,9335110974217487827058),(194,15100985398),(195,19109863487005264571729814155086315554),(197,98967926169768),(199,932341891634348191),(200,131953677688890),(202,129206173704365),(203,102815746965618),(208,64473846090296095888964230058988584994),(212,1040455772025569454),(214,792729753094307879),(216,792729752825872427),(226,16644972664),(227,1058442131310518414),(236,1035946125620854898),(237,1378164161762459699),(238,8782565635006407006921443971874822),(239,72844680538322124993282214),(242,6936818041063652671602),(243,12148170866),(245,102816619585650),(246,12282388594),(247,12550824050),(248,837769598330101875),(249,1116994974383554617),(252,1040451924875927735),(253,3959816221),(254,1139528917520367730),(255,2040048),(258,103916131229862),(259,76170997623352613364146330),(260,842273745968218226),(261,16174530590),(263,517946396499173398),(273,58830449360938),(274,56524071293057989585592434),(275,986406528176308338),(276,203417369329699),(279,8597025012095827361942),(290,3154452505),(301,265743168031678486),(306,118210050842790),(307,94909974516707936260407322),(311,517973337956999210),(315,846779546229489707),(325,247606446115881701997610811420),(326,8006855315719552426126),(327,931007081019835672894481694776),(329,136355885252797),(336,8670956116774760267930),(337,1058466322848104590),(338,2332724718724998253256490438705158),(339,16174759994),(340,156547503123621811077211596800599509188642),(341,1058448729051619482),(343,14499591248083033849922),(346,76170370235876478154375255),(348,14228750536),(350,16175022170),(352,12027664488512367419398),(353,846849518089030855946956030024),(354,12027736550504451858438),(355,8892339564757392293904),(360,1035946125889749142),(361,136354609979506),(366,1058472920589369458),(367,986402131404865678),(368,1058466323519627468),(369,544988887400505424),(370,8523287577596651708530),(371,1589833896957722674),(373,1049459124130234482),(375,101711335620639),(376,119311441690777),(377,127007620407462),(378,4243215057748501389391),(379,12175328519691929477130),(384,62476170258210127769589112657001414690),(385,1053962723422486682),(386,102816619053134),(388,1630361895557537869),(392,1040432130981847154),(393,9150666051479267631279),(394,139103053766856),(399,1067469673812541582),(400,9298240006267967611082),(405,1504253408134668358),(406,1504246261309063182),(407,1945599024791339022),(409,1630427866859126826),(415,66526963794007),(420,1139542659805175976),(423,123709286916303),(424,132505379938511),(425,116562259992721),(426,8154447287109207810198),(427,1085494517682487497),(429,1080994218401956027),(431,1121523315976298665),(435,1522266157846528083),(436,1522279351986061395),(438,118211795902578),(439,9150593986729276547159),(440,136354610241650),(442,120410953375858),(444,14430134386),(445,14698569842),(447,1139531116342124698),(451,12349530278),(454,76170591772482038731997334),(455,1288061931101593614),(457,1040455773166624934),(458,571994192503022884788084400151),(461,1540279456911474758),(462,1540279456911474710),(463,123709622509772),(464,1540278906820018198),(465,581898317464849825275187888282),(483,76171477279255118197964914),(486,1013431426891849943),(488,136903627759817),(489,136903762043084),(491,1135043460572840025),(492,74961665925842512922214550),(494,175929980952593),(496,69823546729544850863652978),(497,113648325319804157141647476),(498,1558296054712582170),(499,1558361475654434842),(501,14765744330),(512,247616118703174372530829410332),(513,121510733349021),(514,287),(518,1040449725315334286),(519,1139539913039519898),(520,52174531574135881641439197620817240110),(522,138550679904304),(524,3579078226246335963158),(525,106394770402106483938173015),(526,1585333595798102089),(527,10551974491763392094230),(528,12618090910408166268998),(529,12322861933837510909966),(530,1288079525166702606),(531,10551929466763308425241),(532,3209985700644520189966),(533,43433863667734),(535,1450044),(536,193520556802136),(537,193520556802128),(538,193520556769360),(539,4243233067197262110767),(542,549957784193497929607120731413282958934050),(543,129208120270962),(544,15705358563),(545,15436898419),(546,15705333875),(551,15975704552955713871886),(552,1139531116342476954),(553,1058448728514576526),(554,1585333595798208599),(556,1139513522344140954),(558,1035948325248549047),(559,1080990919330308294),(560,8523382168583801094294),(562,76473081472792229632860314),(568,1040449725315604594),(569,13208413748962376736809),(570,1621353597059530792),(571,1621361843598065704),(574,1121523315976560841),(576,113812741693455),(577,120960977658043),(578,289712427268423716297037643828),(580,129208119681138),(581,8265123232005696979002),(583,846816880043695580120248672326),(585,8523328116583991533599),(587,8707921672962383143112),(588,8523413695980551921838),(589,8855256894083367919638),(592,15100739608),(593,9335137998015013806255),(594,1085496717511073962),(595,1288147144863375386),(597,1139539913509036205),(598,127008761110697),(599,70730646931632093517963423),(600,1585333595798167632),(601,1135037413930401964),(602,1135039063399170220),(603,8523413693780991590574),(604,1013431426891784399),(605,6899906535768945041562),(607,4243233054552609906714),(611,1666451723256750181),(615,9297870660509846929434),(616,120960977617055),(617,124808731189362),(618,1950106471165779999),(619,131953878859824),(620,134154512908402),(621,124258908258418),(625,1139534964968824946),(626,1360178899908419626),(627,136905640812658),(628,963870386419859479),(629,139104664068210),(630,76171477279255118063509618),(631,9150688560678224183411),(632,995413729243398294),(633,927842140230508701),(634,986406526230118514),(635,11437526324480443850790),(637,127243907139973097386860582),(641,810745801005662322),(643,94015425626186),(645,136903627563122),(647,2028481148238765635688335702958102),(648,1040449723704721522),(652,76472712497364612953620594),(653,1135020358949396506),(655,432),(663,1751936541212622854),(664,70730241089731879131857010),(665,1769950939722104838),(666,131951932678160),(667,14315123789751604543522),(668,282280554353321082217820389410),(669,1823994135250550790),(670,1842008533760032774),(671,15089887040847405711394),(672,3449143),(673,3481903),(674,3514655),(675,3547451),(676,69823399137573463825432678),(678,3514641),(679,2028404384168011874736454016098319),(680,136355549462585),(681,96768164479022),(683,5821299173575732111562174269464602),(684,3514653),(685,1288077325875011598),(688,5821333838919109726230351664373774),(689,1117015865104793657),(690,3547423),(691,2064609),(692,827009236169709322316370542671),(693,76170997447705630625464474),(694,3187015),(695,3186983),(696,12617998506),(697,14647165200672710262850),(700,986399382491603098),(702,303),(703,86445796998759650079006742),(704,3547439),(705,16644841592),(706,1117024664017354841),(707,14315123807345938333762),(709,66527433523256),(710,2892087),(712,3579082724898160984081),(714,3547447),(715,1121496924475826326),(716,32989308665882),(717,1666447868322136114),(718,123709890977992),(719,93700606493217123155779634),(723,3547457),(724,30790016974870),(725,138549002444816),(726,3318091),(727,14942313105852063088706),(728,136355885326525),(729,15052993570294320398402),(730,1288077325875011610),(732,247603725700719154157431570448),(733,103367400765086945107173401),(734,118761685434482),(735,1966305),(736,66196436950019579625201678),(737,3481935),(738,3514703),(739,581898014901191381109397733520),(740,131951932612632),(744,3383639),(745,3449175),(746,3514711),(748,3383643),(749,3579064710499651502097),(750,3514715),(751,916177787583101432530488442964),(752,175925820325917),(755,3514721),(756,481935743771099215),(758,14942159963120948469775),(759,118761685508210),(760,3449191),(761,3481959),(762,1765468785135386664),(763,1139539913509396685),(765,3416427),(766,3481963),(767,827030392408698227366784393233),(769,4021732510230617849890),(771,103915594293390),(772,102816619511959),(773,3416435),(774,3449203),(775,111829881547431942942285874),(776,2454431560583041301546289728946210),(778,120960977199218),(779,31738066224962816346259490),(782,104581381609640746623402010),(783,128657021952174),(784,9298001285247925452954),(785,103366643671154),(786,103366643867802),(787,416),(788,420),(789,424),(790,1135026963334258715),(791,124259109585010),(804,702645112874147868),(808,9150422813660022513722),(810,103916399558813),(811,1013393482733314071),(815,1117015867454496920),(821,517963990832963606),(823,1116992773749702686),(824,96723216163139477241561184),(832,8043708259925788049435),(833,1134993977180282895),(840,7018293144695921463842028973703194),(851,1044962121573064870),(852,16375799922),(853,270246216292581401),(854,1425454),(857,9150620988537844391975),(861,842274846687944858),(866,9150593984536695742522),(867,463901001343385614),(870,100954161428869262558674958),(871,6510313552),(872,6510313560),(874,413),(877,1950091627960090650),(878,67),(879,1085463728604979342),(880,9187559541825710022831),(881,128107534688406),(882,124259243876466),(885,1080983763846627357),(887,19109680920556404770813436538367787039),(891,8043744286519219970071),(893,132503232192687),(894,517964540790104090),(896,1085496714558021798),(900,8523382166934332252302),(901,115456573587507),(903,1116992773346942993),(906,8670960626972464095346),(910,128658095923411),(913,1135043460975747169),(914,175929981108279),(916,8523364149783822516369),(917,1080950781651574799),(921,27505128679287941501263894),(928,131953878859837),(931,71032915230462858631528562),(933,117270269065076169429549090),(934,1085496717980852429),(935,11142315338119512449038),(936,134698295296056),(937,131951864815675),(938,3383583),(940,131956428472408),(941,118761685926041),(942,1058473471284658290),(943,1117024664016846937),(944,491568),(945,12617998487),(947,102816283074587),(948,3449209),(949,927828394320977935),(950,544999333566054455),(951,16980508768),(952,1139513522008613021),(953,4464634536726975152184),(954,3579064711049407315990),(955,491576),(956,1288061931101593622),(957,428),(958,2080587798),(959,2080555022),(960,6510280784),(961,8486322008206566809616),(962,247725469376651278),(963,3088695),(964,3383611),(965,1135037413930401981),(966,72538648572195291275821096),(967,66528238829624),(968,8043712770668483002454),(969,1058466873409683663),(970,517972787932479526),(971,12322888959833724805134),(972,16980066362),(973,1121523314097250473),(974,103366643654770),(975,990912328974811250),(976,1396182408629731366),(977,1012721393541574235948121702410),(978,101167351930994),(979,1277980),(980,1058448728514674830),(981,8892389116448727556210),(982,175934411194424),(983,409870999954382877),(984,1080983767806124125),(985,2629947),(986,1771099121151404851214),(987,1044962122311065775),(988,16175071328),(989,1139547609016713330),(990,1139513522008596634),(991,2892097),(992,3579082731499056414746),(993,3416379),(994,124259512541298),(995,1040449725382910154),(996,1121523315238363340),(997,1080990366620311591),(998,3383607),(999,10588822941716789379103),(1000,8120623152),(1001,7342448203917374709791),(1002,3579060201952221806617),(1003,3209985700644520189978),(1004,139100771557490),(1005,353),(1006,463901001410535438),(1007,1040432131183337622),(1008,8892389116448593272946),(1009,9150593984536427307062),(1010,138550546104488),(1011,819742001720664094),(1012,50583642456090),(1013,436899747295887408),(1014,986391133402873998),(1015,120411020517526),(1016,1062978718233223343),(1017,932341340804694166),(1018,842273746773524594),(1019,3416411),(1020,8080516178031087370354),(1021,1085494517078286505),(1022,1040432130981970062),(1023,138550948626493),(1024,252227969492369422),(1025,8634112177563386011744),(1027,118761685950614),(1028,1117012017016111272),(1029,102816686727318),(1030,102816686727321),(1031,175925618925585),(1032,1135028614817284268),(1033,3039543),(1034,767611684168065468537604784168),(1035,102816753819802),(1036,1053945129088696474),(1037,409871001766641678),(1038,1117024664420090039),(1039,2028404385679575018158957764100102),(1040,264949393987766175309473579014),(1041,1040455770481967273),(1042,5111781294903814681997194361651314),(1043,11142315338119445266446),(1044,12617969311018801094687),(1045,1053944579131490446),(1046,136349642858551),(1047,7600896314770914394139),(1048,1080966175754780699),(1049,118209782366374),(1050,11585073225236054728730),(1051,87421509361679),(1052,13208332681418425950255),(1053,927827290380279867),(1054,1058448728581857422),(1055,9335110971469111836861),(1056,1080987070233772121),(1057,120960977617083),(1058,96218677321870),(1059,788222854663643278),(1060,481918149437308975),(1061,986391134678106271),(1062,1085496717980590253),(1063,1058466323049865370),(1064,131951059410991),(1065,131953073455153),(1066,1414162721943052317),(1067,73751411814537841759068274),(1068,118211594494102),(1069,120410617782426),(1070,2170465435547891211119847178305575),(1071,100954161410918086504693774),(1072,9298276030114432434290),(1073,136351858401432),(1074,10552596076484711604255),(1075,13872496542762007986201),(1077,1035928531555958934),(1078,123155436535866),(1079,15975668589030484992022),(1080,842273747041992818),(1081,1058466321506164911),(1082,986407080079573106),(1083,1058466322915647686),(1084,2066283061724846407694),(1085,1288077324264357913),(1087,69823841746828046554751146),(1088,12550840477),(1090,517946396431958042),(1091,101167351980146),(1092,1099007517198532722),(1093,1053963273782280396),(1094,3691380761),(1095,986391685037965471),(1096,61484137663792735386316477421599547419),(1097,8670992143371883397274),(1098,1040449725517127830),(1100,6937391256114866212516770131591240),(1102,1085494518957400233),(1103,103916131229846),(1104,50031738740758),(1105,1288059732078313497),(1106,118761685704818),(1107,14497276083),(1108,91812912316438),(1110,100615380738099),(1112,53332421509149),(1113,517972787932512298),(1115,32989308600346),(1116,53332421484570),(1117,94904624852840169098043423),(1118,12618090910408166268950),(1119,134153036587122),(1120,106394770402106484475428961),(1121,11437373169657520209951),(1124,9150666051479267893455),(1125,1288072926217846801),(1127,9187537021627946123378),(1128,3758481425),(1129,1288072927291629590),(1130,1135041810500395123),(1133,9298240006267967594703),(1135,7600878292671192621082),(1136,8634062633025789968498),(1137,252563344724350999822212349958),(1138,120402764980251),(1139,118761684885527),(1142,48384350666774),(1143,1085494518957662409),(1145,120410080764018),(1146,120960977182834),(1147,972895730301067417),(1148,1044962121573015718),(1150,1085496717980950733),(1151,1121520564580032626),(1152,13318999609771288756258),(1153,945838393240854617),(1154,127008761258150),(1155,103366643630194),(1156,458800),(1157,129207382008015),(1158,8670816494190054449266),(1159,120960977158219),(1160,842274297670320242),(1161,124259512279154),(1162,8597218666330316988586),(1163,1288072926217814033),(1164,846779546565034098),(1165,1121511768487010418),(1166,986391685037899935),(1168,1044962122311327951),(1170,10552618574133829296142),(1171,127008090284239),(1172,1040445877025063113),(1173,28723388447),(1174,127006881923177),(1175,76171477238698530483658866),(1176,1058460275534569670),(1177,70730683825120790760251596),(1178,10551947485560669921311),(1180,8523382168583667310797),(1181,123314123386406114666496025),(1182,127008023109787),(1183,1008885487811043375),(1186,1950089428668301334),(1187,4464548958985185861649),(1188,16980033590),(1189,1490998),(1190,57128644878783260614418486),(1191,136351656902713),(1192,1058448728716075162),(1193,175925820260381),(1194,1058472919582457970),(1195,1585320401255915597),(1196,14315123789751940145186),(1197,122407096840658888262115334),(1198,200118431785004),(1199,175925820301337),(1200,14905419600110645796898),(1201,102816485294234),(1202,124259244089458),(1203,1058449279075868826),(1204,53332220174353),(1205,120407194804366),(1206,120960977428594),(1207,124807925784691),(1208,1044962122311000233),(1210,1053962173465280654),(1211,8670987648019868508330),(1212,8670987648019868377263),(1213,170976138706966),(1214,1121511768352768114),(1215,1040428282691272873),(1216,15975704609030874193934),(1218,16979836958),(1220,1294366),(1221,481917599077490714),(1222,1835104),(1224,1135020365459497048),(1225,1121499123700424818),(1226,1080987069696835665),(1227,1135011021960126620),(1228,103366643630231),(1229,846779544954421390),(1230,102815008759950),(1231,8080367511959618904086),(1232,120410080772283),(1233,71032435525044950306791539),(1234,1017933926738837618),(1235,1040432681274695830),(1236,100615985512590),(1237,932345739924988058),(1238,1040455773099507878),(1239,117269494288334069109948482),(1241,102816753819818),(1242,108203104088588605979025455),(1243,8375664083211111284851),(1245,139100771688618),(1247,837765749569536142),(1248,1523770),(1249,842269349196808334),(1250,10588822942266880737311),(1251,1135026963334570077),(1252,1121496924475957398),(1253,9150593952648576835612),(1254,9150566928848098377817),(1255,1058448728514576498),(1256,1080963976328306711),(1257,1135020365459497041),(1258,100616455315570),(1259,1135030266030686301),(1260,1058466322915647630),(1261,1040455772025577647),(1264,1117015867252736089),(1265,1135035763588194379),(1266,792729752825061391),(1268,96218677100604),(1269,15827824379233628250182),(1270,136129065544308750253478729796626371854365),(1271,66526963753040),(1272,96768767614991),(1273,1135030265761964121),(1274,12765664862997775466522),(1275,1117016410699268112),(1277,70730646931632093518160014),(1278,9150666051479267508390),(1279,9150638968851158327395),(1281,9298240006267967332527),(1285,8634116675671562698867),(1286,3357676757270472679438),(1287,124806650757288),(1288,131953073455160),(1291,131956496080912),(1292,1932087675817869326),(1294,120410617364555),(1295,118209849516210),(1296,1040432681274720431),(1297,8523364137141049614495),(1298,11437499272096421175318),(1299,8375664084311025746090),(1300,1139513522210095258),(1301,118210050850999),(1302,828762948495548566),(1304,411077715929231053555777641852316439298054),(1305,4026982425),(1307,1080967276608700474),(1308,53332488609809),(1309,1080966172868272179),(1310,136355549462576),(1311,1080977163420950543),(1312,127005942538415),(1313,1085494518957334697),(1315,74962256293718159898493070),(1317,123616354638624696366809105),(1318,1753174),(1320,120409074098346),(1321,117570471193471488694116358),(1322,53330340937759),(1323,1080977170870165519),(1324,117570471175457090184601610),(1326,123323642009937538569273382),(1327,1288055334031802385),(1328,12765664863547799822362),(1329,47832447049742),(1330,247607957051781782249547227151),(1331,101167352111273),(1332,1116992773615460380),(1334,136129065463174158265326177157794008154129),(1336,175925551767569),(1337,63228495937586),(1338,1441281085925613624),(1339,12618117929806504124441),(1340,1121516718168154262),(1341,1116992772810154000),(1342,11807033199946923212847),(1344,1080983759416959003),(1345,1080983767805583387),(1346,47834259308566),(1347,47832447049754),(1348,206716307021912),(1349,2080587790),(1350,43433863667738),(1352,16949685320931284633034605010952142854),(1353,1612413468081176614),(1354,13208332681419566997542),(1355,1080983769818849307),(1356,1117005969499996217),(1357,138555108565047),(1358,8301998703555718029335),(1359,544999332492271641),(1360,120411020517559),(1361,9150639005135377129515),(1362,1080992565912002603),(1363,10552672637127211859982),(1364,131953476337832),(1365,1080990368231252039),(1366,8120664119),(1367,1135043455740551257),(1368,1548344),(1369,12618036865563303231567),(1370,8670987648569691291822),(1372,1504280895925338182),(1373,1135026965347295259),(1374,74962256293718162583183510),(1376,91282754872004453815599118),(1377,7018293144695921571928420030791706),(1378,1040450275608486038),(1379,123314123386405015691821122),(1381,1035946124346056878),(1382,116010759012502),(1383,8855364984325265956945),(1386,463919145969901590),(1387,1085494515534741673),(1388,1080965627676819609),(1389,50031738740750),(1390,96725502816238651771805737),(1391,1053962723153895598),(1392,1058466322848489614),(1393,1058448728514699406),(1396,12322780866295170981919),(1397,1121514518809354390),(1398,594277415441506534358591922198),(1399,131953073455164),(1400,1080977171944816662),(1402,1450040),(1403,1062978719843836079),(1404,10552672619533146750990),(1405,8523413693231168676015),(1406,12618117929805699014681),(1408,1540347076943732806),(1409,16174923854),(1410,10551929455768729018397),(1411,1116979579207491614),(1412,32438747373585),(1413,481918149437284378),(1414,15975961310911032188942),(1415,8782991532627495134653923331399694),(1416,1441288236308021308),(1417,14905446625006609326090),(1419,1135026960583024723),(1420,1932092624492707862),(1421,391858252256043039),(1422,138550948626488),(1423,1085494518957351078),(1426,8523229028602338467990),(1427,6789226074074258546785),(1428,31738066265495212992593954),(1429,1040434330542137494),(1430,824254950284402785),(1432,1139534415481421978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc1bc8965078d 0x16f41bc88ce862f 0x2c420c0c181062e 0x14ba18bc6d50b42) (w 0xe636e803f0072 0xfe0af8259146d 0x7d44ac8039034e 0x154410d87d103a2)) (q (w 0x1a8435e87cb0e86 0x18a42a086f10e4e 0xc5c13d862b0a86 0x74413d803e8073) (w 0xf943d8871a807f 0x1d043f6870d01e6 0x14bc00d801701d6 0x11401f86c7000e))) (q (q (w 0x189c3fb8a110e6a 0x1f2c2a8821f00e2 0x15042cf81f512b2 0x1f4439383170c52) (w 0x1a843a186bd0332 0x7406d403f8dba 0x1a3c52c85ed034e 0x7d44ac8961007e)) (q (w 0x150c2a2859f043e 0x1dec18b87d10a82 0x6643e586290c56 0x1d0c35e86a10e4e) (w 0x1c7201fc6dd0aa2 0xe2c17883531262 0x2af43308ac5059a 0x1c403a8a4d112a)))) (q (q (q (w 0x151435e877f0ab6 0x7d429b43198ef6 0xd410f821b14b2 0x21440de8319033a) (w 0xc5c3e885410376 0x1af435087270c52 0x1b7401f85510e86 0xc66038840c807f)) (q (w 0x6740ee431b949a 0x1dfc28f89090076 0x2c47141dd80fe 0x1df454283b3002e) (w 0x1b741b2866b0efe 0x13b42758888802f 0x41c54a869e8663 0xedc21a41078202))) (q (q (w 0x2c452c89ae8767 0x1e043688545068a 0x12ca1dbc6dd0ef6 0x4340e684bd0a46) (w 0xf7e21d8506878f 0x16d401280a508a5 0x3c44ca44a98ab6 0x12ce378879713a2)) (q (w 0x1c6a275c97b0439 0x13b61fa840708aa 0x47c13c817315b1 0x23e227cc1e9018a) (w 0x1ec421845078dc6 0xa5454186aa8a27 0x5cc2b8454b84f6 0x268c026459f8522))))) (q (q (q (q (w 0x1d043bb45a395c6 0x18663a086aa8c0b 0x22dc2a2819b071d 0x1b4c347877b09ae) (w 0x294331c7410cea 0x1ab405e80c1018a 0xbfc46586f08d3f 0x6cc0e381950c86)) (q (w 0x16843aa838f004a 0x53c08c85e102e2 0x8ac1188233041a 0x244c22084d90d3e) (w 0x19c032805f014a 0x19d406286d30d1e 0xe3a0b8c0bd0182 0x7540be81450a9e))) (q (q (w 0x22dc30284d70a8a 0x1a843bd877d0b32 0x19d4369868f0e4e 0x5c40a2c6dd0e82) (w 0x2f406280c1014a 0x8f4575874282e3 0x14bc29b8121024e 0x16d403d80190dfe)) (q (w 0x228c330877d071e 0x15142a082850506 0x1dec3148599110a 0x29439386a103ae) (w 0x304347806700be 0x2f433a80c50da6 0x1b740b886bd0e6a 0x1e4c18e89d8832b)))) (q (q (q (w 0x21d40ec844105c2 0x19c032805f134a 0x71e54386fe8367 0x1a3c05280250366) (w 0x6540b886bd0182 0x30434780a51516 0x181410a859882e3 0x6563a086d30efa)) (q (w 0x29434f87df0d7a 0x1a3c062806500be 0x19606080bd02e2 0x1dca05ec0031031) (w 0x5c63a1871b0ebe 0x5c420488310c31 0x1d0c11f868f07ea 0x1eec3a241718cc2))) (q (q (w 0x18426c84dd02e2 0xfbc27a8091010e 0x2bb20b8c37b00ca 0x5c437f806513a2) (w 0x3943a241b38d7a 0x1ab455282230872 0x2b3c42787f30e76 0xfcc17680830d9e)) (q (w 0x1c6c0d983ef07ea 0x26a072c37b00ca 0x20c429a86dd0056 0x1b443be85450762) (w 0x1c9c350877b0d9e 0x1fc34786d307ea 0x1c6c0d980e50d1e 0x1bfc1bd806507de)))))) (q (q (q (q (q (w 0xae29486bd02e2 0x1d02072c37f0e89 0x1d1409c81b386fe 0xcfa09cc7430d7a) (w 0xdec03283ef07ea 0x5c438d87430dfe 0xfbc203802b0d7a 0xae3a2837b00ca)) (q (w 0x101c38d85850da1 0xfbc1fa87450f76 0xac0f68065044e 0x224c26d402b86f6) (w 0xdec1f9802b03de 0x5bc281417180ca 0x246c40c81970f36 0x13641cb82b90592))) (q (q (w 0x1104181885b07de 0x7bc1bd84db02e2 0x1e720b8c0650056 0x13641f781710b62) (w 0xdec01581ef00ca 0x5c428c841682e3 0x7bc26c839710b6 0xdec03283ef0056)) (q (w 0x5c659887448057 0xae032837b0056 0x1e020eac0f50ce9 0x21040ecc8ed0652) (w 0x1bfc33080770efe 0x20c42cc420d8e36 0x2652113c6d30e82 0x1dec2e2879701ee)))) (q (q (q (w 0x26fa141c6f10e6a 0x28b2141c283026a 0xc41418aa915b2 0x89c07a8643009a) (w 0x1bfc378806103a2 0x7520f0c68f03c2 0x147c3e18b0d10aa 0x7843568a570c4e)) (q (w 0x75636981d10d1e 0x9438d89950b81 0x75407380f101de 0x1bc4034806100ca) (w 0x942e086f083ab 0x3c4073871b132a 0x1c6c1fa859083c3 0x20c43a28b3107de))) (q (q (w 0x190c37881e10d1e 0x4e20f0c06501ca 0xfbc009871b07ea 0x7843a2845101f6) (w 0x1a4030805b00ca 0x75401581f10406 0x25a432140138dfe 0x10c209cc71b1082)) (q (w 0x5c40eac71b1082 0x178c0f0c3ef07ea 0x4c03480650daa 0x184230845c83e3) (w 0xb42101c06500d2 0x18403281f108c2 0x13c41f741f180d2 0x1a4032806110b6))))) (q (q (q (q (w 0x21540728674844f 0x1f0c35687f30d1e 0x1cd44598627154a 0x1cec369806103a2) (w 0xfcc176802b109e 0x56a141c06500d2 0x269c3db81350a12 0x2124072874082b7)) (q (w 0x1b4c0ad86ad050b 0x1b4a170c84f0e76 0x54a142c73b050a 0x14840d988310aa2) (w 0x1a3c03f874506fe 0x1af414286ad0fe6 0x1840e8828305c2 0x1940f8884f088a))) (q (q (w 0x89c37f802b00d2 0x13b426a85ea8367 0x21643a185510dfe 0x1a3c35e84510a42) (w 0x1fcc0f488430e8a 0x1a40d9806100ca 0x207c0c4876083e3 0x67c0ce848d046a)) (q (w 0x156c110803b006a 0x18ac2fe807f1186 0x62636e86290a82 0x68c0d2823510b9) (w 0x190c42888d114e2 0x1a3c3f68025008a 0x151439386a10312 0x150c36a85a10ef6)))) (q (q (q (w 0x1bfa0c4c6dd0c56 0x7c4356818909e2 0x1840e8884f0e76 0x7a435e885b1086) (w 0x1a40d983f305da 0x295c531418980ca 0x3bc420419f8d1e 0x1ab40cf86d10b8e)) (q (w 0x7a435e884307ea 0x1bfc03280690606 0x145c4b341f18e36 0x210c3a28b3103e2) (w 0x19403481890606 0xe820d9c2270366 0x24120f8c7950432 0x16141a7833d0356))) (q (q (w 0xe8415c82bb08fa 0x1fc1b083731052 0x1d12113c2f90dfe 0x10cc38d428388a2) (w 0x21dc142c341069e 0xc543a242e18592 0xb861b983f505c2 0x2ac33a84130e89)) (q (w 0x1cec3158543104e 0xfa416f802505c2 0x1b4c03287270d42 0xca636e86ad0056) (w 0xac42784450351 0xcfe03283f3066e 0x1b4c1d8c1e90179 0xcfc236811b104e))))))) (q (q (q (q (q (q (w 0xfcc3568025066e 0x18ac2a184450e76 0xcfe0158065109e 0x1392205c40b0e89) (w 0xae4384890510a6 0x2a9431585430816 0xfbc42d86ad067e 0x213c1d8802b088a)) (q (w 0x20c40a2440b80ca 0x26ac26bc0e5028b 0x10ec1118aa50d5a 0x194427873b0e6a) (w 0xcdc41544e58056 0x102c276c9db026a 0xfcc17683b109ca 0xac032884f088a))) (q (q (w 0xd3c171871a8817 0x11f419e87430682 0xcfc14182b30592 0x1bfc03283ef07ea) (w 0x14743a242838932 0x1374176848d093e 0xd84194802307e2 0x9ec2f185fd0506)) (q (w 0x2a9442486d50c56 0x75c032873b088a 0xa0e356802b0da6 0xd84170843905cd) (w 0xa0c485884f156a 0xac36981d700ca 0xb8623487348507 0xb82171c3e905bd)))) (q (q (q (w 0xcf421d811b05d2 0x150415d84cd0442 0x189c3148a850c16 0xddc37f836100fe) (w 0x1cec03187f30d1e 0xac03282a3088a 0x1cd421d8a7285c3 0xd8417086bd02b6)) (q (w 0xa8c222873b00c6 0xbe415c802b00ca 0x9644f442e186e6 0x64439a88b302be) (w 0x111439d806302b6 0xbb401580650546 0x10d20adc02505c2 0xd3c2f1871b0b0a))) (q (q (w 0x89c19e85d10682 0x22cc39a847d0592 0x75c369827902be 0xae4170815b0d7a) (w 0xdcc1bb82ed05f2 0x18c3f9868f00d2 0x9415184450e76 0xb8c1f8802b00ca)) (q (w 0x1d120adc065004a 0x17f430580db1122 0x18ac31381450a8a 0x1cd4347843b0ef6) (w 0x1c6c2ab838e844f 0x104c20386751062 0x242c17f832107ea 0x64422182270e76))))) (q (q (q (q (w 0x1c9c35087df0006 0x1fcc34780690056 0x1b740ad806300ca 0x1fc0ad877e844f) (w 0x1fcc34782270d7a 0xddc37f806300ca 0x12c151861e82b7 0x2bba113c15b00ca)) (q (w 0x89c447827b02b6 0x1f4c43b422780d2 0x9661b0861f0546 0xc82170c0450fd9) (w 0x63455489b7107e 0x227c17f8a511216 0xac03280bd0c4a 0x1a3a05ec06900c6))) (q (q (w 0x1941a982e104b2 0xddc37f837300c6 0x89c05e86bd02b6 0xa0c3ee8734817b) (w 0x89e05e815b0d5a 0x1ab401280e30e55 0x15f43a7425982b6 0xa12170c6ad0e76)) (q (w 0x8cc43b880f0f7e 0x1af4118822b08c6 0x242c113844307ea 0x18c42882e1156a) (w 0x56c356806906e6 0x190c01580bd0da6 0x1f4529422784b2 0x1a8434780dd01b6)))) (q (q (q (w 0x1b743bd85450da6 0x96602280e281bb 0x150c4138a6500b9 0x256202ec6dd0c56) (w 0x8cc484819d01ba 0x1a3c02e811b045a 0x18c39386a104b2 0x89c1bb86ff00d2)) (q (w 0xd8439d8437154a 0x2f40ad86d30d5a 0x51c26640dd8056 0x37435e81d70506) (w 0xd8439d86270c16 0xac05e86d302b6 0x110c232874481bb 0xd4c06e8ab510ee))) (q (q (w 0xdcc0ad80bd044e 0x102c05ec02b00ca 0x51e072883081bb 0x39603280bd01c9) (w 0x2ac41388370441 0x12fc0a380e50cea 0x150406e86bd03ae 0x1ab431586290a86)) (q (w 0x1cec01587270d42 0x1b4c03280bd109e 0x22a441540ab8dba 0x213c3f9804900e2) (w 0x75c0558065017a 0x512055c02b0da6 0x2ae01580ab01ca 0x2ae05580dd0d79)))))) (q (q (q (q (q (w 0x1d1206ec08709e1 0x39642182730a2e 0x6240558065017a 0x2f6038842a8157) (w 0x51e03281b304e5 0x1982072c06501c9 0x67c21386bd09f2 0x1bc43bd85450dfe)) (q (w 0xddc4a886ad0d1e 0x56e03280ab01ca 0x6260a383490e89 0x943218131108d) (w 0x67c3bf89170d5a 0x1fc3bd85450de2 0xe8455581890d1e 0x56c1d886bd00fe))) (q (q (w 0xddc37f83610d1e 0x2ac3bd85d501ca 0x3b409c415b80ca 0x2a1209cc0eb01d2) (w 0x53439a8aab0966 0xac02781990006 0x17141bb86ff06c2 0x38c01280ab0ef6)) (q (w 0x56c425818d01ca 0x9143c6414d828e 0xff40dd824105aa 0xa6c1d983430736) (w 0x1c6c42081d50346 0x3bc07986ad0cc2 0x4e433a814d02a2 0x38c425802502be)))) (q (q (q (w 0x178c2ea854302b6 0x1b543bd862b0b42 0xd8403183770dfe 0x2ac378806501ca) (w 0x38e0d9814704f6 0x782072c43b0e75 0x1b5401185e306c2 0x51e07b81448047)) (q (w 0x13140a1c53b0285 0xeec2f980af007a 0x1df43bf8a850772 0x1cd45558ad50c56) (w 0x1dc37887270d42 0x13040a1414d8dba 0xeec2f980af007a 0x1dfc54280230772))) (q (q (w 0x53456a862b0efa 0x1c9c35087351556 0x1b4c05586f100ca 0x1bfc03b802b01c6) (w 0x8e36e868f0cc2 0x8c3ef806302e1 0x198403b842b0d5a 0x1a3c05586f100ca)) (q (w 0x38c0a386ff0366 0x1f0c42a40238056 0x1a3c33a87790aba 0x50e07186d301ee) (w 0x3e432180310f09 0x55c35e81d70de2 0x75c03f81430cc2 0x1b4c05580230d7a))))) (q (q (q (q (w 0x1bfc347802b01c6 0x1a3c10686f08047 0xafc19586ce8287 0x15dc563812b0686) (w 0xf40ec853b0a7a 0x10ac3be877f015e 0x50436e877b0b8a 0x18a42d485410442)) (q (w 0x1c6c37887270d42 0x1b4c0eb80ab0046 0x1bfc03f802b01c6 0x3d458641418d1e) (w 0x2020a3c6ad14ae 0x51c0a6c7df0b2e 0x1af4042851f028a 0x8c38d81430282))) (q (q (w 0x1a3c01580e30156 0x19426b40238366 0x38c015802306ee 0x38c07486048047) (w 0x27b421941418046 0x26540fd81c10f02 0x190c39386a10e36 0x3bc33a80f10dba)) (q (w 0x50e11a823701d2 0x15440a18a790dfd 0x178c05582130282 0x20c07186d30daa) (w 0x80c00941418046 0x25ac38d804f029a 0x50435e80f101de 0x8c07180ab0106)))) (q (q (q (w 0x8cc27986048027 0x80c22e8a1f0fbe 0x8c04780e30156 0x6ec1a2878c8283) (w 0x7ec1d983fd07fe 0x3cc33a871b03aa 0x1ab402784f3048a 0x39c2f180ab0de2)) (q (w 0x8c4af808f00ca 0x38c36986d50b42 0x50437f80130cc2 0xbb408f83f28287) (w 0x18141198a4110be 0x38c3bd85c50156 0x50437f80e7004a 0x8c04780650286))) (q (q (w 0x1c6c4ca83b2828b 0x50c0a8814501da 0x19404781410dfe 0x1b542f180230156) (w 0x15a20a0c0130cc2 0x25a437f8143875e 0x1c6c4ca807113a2 0x3ac076849b0c86)) (q (w 0x5163bd85c50de2 0x19d20a3c8511119 0x1af411c85e1028a 0x168400986610282) (w 0x1b4c05580650daa 0x4e011802b01c6 0x1c6a015c5550195 0xa24536406581e2)))))))) (q (q (q (q (q (q (q (w 0x29c42188433046a 0x16842f1880f022a 0x190c35687270d42 0x1c6c3d886d50dba) (w 0x3bc07480f10cea 0x38e37f86bd0026 0x454027899d0e81 0x1b542d080ef01d2)) (q (w 0x26543d886ce822b 0x3bc07480f10e36 0x4c07181418fe6 0x4c0a040e38106) (w 0x45608a81418106 0x267429781a10da5 0x15040128029005a 0x18ac31487dd0a86))) (q (q (w 0x17bc56287350f96 0x1ab404187270d42 0x1ec2014c6dd0d7a 0x16942f3843101d2) (w 0xf5438d8551101e 0x214c01483af079e 0x1ab408a80ef0c86 0xa600980e30282)) (q (w 0x2843f58a2b0e81 0xb600987b1075e 0x2294562808d0101 0x1d02016c71b005a) (w 0x16143f5827b0c4a 0x7fc009871b0f62 0x20c3f98853005a 0xa407880e901de)))) (q (q (q (w 0x2b40e886da805b 0x6440a685eb0e82 0x265402784330006 0x1c6c33a87b1005a) (w 0x3c407480ef01ce 0x20c009870d0052 0x4c3d880648053 0x22c2016c029016e)) (q (w 0x1b5430281fb0056 0x3c438d87410da2 0x2dc3698675005a 0x1a8401480a5017e) (w 0x1b74009870d0e4e 0xae09a89d48053 0x203a016c0910301 0x22b42cc40658472))) (q (q (w 0x1d04046c0ad0bc2 0x1b542d082570cea 0x1ab4012898081c7 0x3ac3f980e710a6) (w 0x1c3428f80e3016e 0x8e42f041158026 0x1b542d086750283 0xa433081150d7a)) (q (w 0x1ab40758146828b 0x1af40a280b70fe6 0x4560148661022a 0xa7c35681b9031d) (w 0x46c075864300ca 0x8e40a0821f0cea 0x168403880290cc2 0x1af428f85950daa))))) (q (q (q (q (w 0x24ea032c115011e 0x2234538895f1496 0x3ac07686430e36 0x1c9c35086d50b42) (w 0x4c38680290cc2 0x45636e80650de2 0x4e603281390de1 0x265438d81430f01)) (q (w 0x171409c80eb01da 0x45435e808f0ef6 0x19603286f1016e 0x1c34032808f01c5) (w 0x16840a040e38026 0x19d401486610daa 0x19607186bd00ca 0xd0c14382890f19))) (q (q (w 0x91451983bf0786 0x19d43d886d10d9e 0x1984378804f01d6 0x2fc07380130052) (w 0x1b4c03586ad0122 0x1140a340e380ca 0x1c6c014866101c6 0x1ab404880bf01ce)) (q (w 0x38e03286d300d6 0x160413d8277034d 0x8cc08d851f0eee 0x1af40f48a2b04ca) (w 0x39c356802501c6 0x1b4c05f809100d6 0x1dc43d840e380ca 0x7a408ac6d10e8a)))) (q (q (q (w 0x1c6c03286d30026 0x4e601480e31082 0x274433581ef0229 0x38c37f88410272) (w 0xa4009870d0e36 0x1d0a071c0650da6 0x1af4124808f1392 0x9ec1a48a330eee)) (q (w 0x2fc014866104e6 0x4563a280650da6 0x1ab44e8806b0dfd 0x3cc11c81470b52) (w 0x4540e881e90d7a 0x19436980290cc2 0x2ec22c402981c6 0x214c395817680cb))) (q (q (w 0x13aa071c68f0d5a 0x4563698a9703ae 0x1a3c0f682ef0455 0x2142df871b0052) (w 0x2140f685968273 0xa407a80e28283 0x7b40a687a50466 0x38e04285bf0e36)) (q (w 0x19c42b89030ea1 0x824001823315b2 0x9ec0718741101a 0x2140a087430272) (w 0x1062071c5bf0e36 0x1c6c37f884100ee 0x142c1ec41398cc2 0x1cc2e7836906fa)))))) (q (q (q (q (q (w 0x176406d83e50036 0x1f042f585e30aca 0x22941d785130832 0x4e41cc83790126) (w 0x1c3435086750f62 0x1c6c014868f0026 0x6e07186610b7e 0x142c1ec81fd0e89)) (q (w 0x16fc0f683790126 0xb5c242407381c6 0x92443387d509fe 0x157c3b487270e86) (w 0x21ec3aa85e30862 0x1b4c4af85210dfe 0x1d542d0874500ca 0x1cc37f884110f6))) (q (q (w 0x1c3407186610036 0x1c6c014868f0026 0x71c35e401b8b7e 0xa4347801b00cb) (w 0x7dc16d848480e7 0x178c27e84ff0862 0x13ac2af87550ed2 0x1b4a071c0d90eea)) (q (w 0x7440f7820104c6 0x137416d84d9090a 0x178c27e84ff086a 0x157c3aa87c30ed2) (w 0x1cc1bc87270aba 0x1c342df871b0e86 0x9c1a641398026 0x15cc52c85cb0162)))) (q (q (q (w 0x50636e83f7135e 0x10d40a082db0b15 0xc1c38687270d42 0xbc409c80db0fb6) (w 0x19841bc80710752 0x1c6c3a180e300ea 0x1c9c009870d0b7e 0x6c35e80290d1e)) (q (w 0x16fc3ac413980e6 0x5042a881388283 0x1d6c3af401b8036 0xde42df801b075e) (w 0x208200dc1ff00e6 0x1b7400040738dba 0x4e636e853a8003 0x1e8a0a0c6dd0a79))) (q (q (w 0x1b7420041438dba 0x51e36e85ae828b 0x16ca0a6c6dd0b0d 0x1b7415741578dba) (w 0x5c636e852e82b7 0x256a0c4c6dd0a65 0x1b74154418d8dba 0x64636e8610831f)) (q (w 0x17b20cfc6dd1461 0x1b7452c41a18dba 0x71e36e8a528367 0x2b1a05ac6dd0169) (w 0x1b7404d41d58dba 0x32e36e80ca8137 0x61a0bfc6dd02fd 0x1b744d741878dba))))) (q (q (q (q (w 0x7de36e86ee83c3 0x147a0fec3f50da1 0x1af435687cb128a 0x19d43ec87448407) (w 0x16fc38d80130dd6 0x1102106c5bd075e 0x83402f86e5139e 0x136c15d8a92844f)) (q (w 0x8841ea81d1074e 0x15442a085f10cc2 0x80c3e586290472 0x1c439a82270d5a) (w 0xc1435e820d00c6 0xfc3474203864a 0xc1410683d50116 0x89e1018927064a))) (q (q (w 0x1a9c54f85050e85 0x87c26c811b09ba 0x18a42d4854103a2 0x198411c8927075e) (w 0x18c03886ad044e 0xc9418286bd041a 0x140435442278406 0x1d8c2a5852c845b)) (q (w 0x1a3c35e86610b7e 0x89c035822d010e 0xc941828203124e 0x16a2101c20d0026) (w 0x1dda113c78f0e16 0x16a40e880d90ece 0x1ac347820d00e2 0x83206cc77b0a8a)))) (q (q (q (w 0x1af406c80cf010e 0x1984045868e819f 0x16fc38d850f0856 0x4c38686a10e4e) (w 0x1ab435e820d00e2 0x22e10186f1019e 0x22c001809515e1 0x22e10680710406)) (q (w 0x81a067c0930a21 0x2fc22940d98956 0xa7412e81a28407 0x169c2c080db040f) (w 0x8363bd851f0a8a 0x185a116c07f0d79 0x24241a282010306 0x27bc3c7858b14aa))) (q (q (w 0x8ec38186a5046f 0xdd41f742418d82 0x6fc01981a284b3 0x8240528a8c84bb) (w 0x2f636c8305017a 0x26cc0ba82638d5a 0x10418242778db2 0x36c012883d0d5a)) (q (w 0xa6c2d087550507 0x1f94486827b0326 0x1fd40a7823304ee 0x9de36c8209014a) (w 0xa161198ab11219 0x92c154caaf0da1 0x2e44eb82850fca 0x53c13b86950ff2))))))) (q (q (q (q (q (q (w 0x10b436c82090fea 0x53e55881788173 0x23c3ef41798466 0x9de05f82088497) (w 0x92c0bc88630112 0x5e6497844103d6 0x7ac131816f10fd 0x5e434a892f0882)) (q (w 0x21bc28f424b8db2 0x7ac09a87df00e2 0x1a54125814f0882 0x1b64497823302f2) (w 0x2942678606829f 0x9c44a8882504f6 0x35405e86ad02ea 0x53c11986d903d6))) (q (q (w 0x2e42b38720817b 0x53c05e8695011e 0x2f605f88708173 0x1d5405e82830d29) (w 0x64c052829b0b42 0x5cc486887104f6 0x53e1198776817b 0x18220bcc25704c5)) (q (w 0x5e40f5822b044a 0x1c4c4f183e68327 0x1f7c381853105a2 0x1c403b85d90fea) (w 0x29414d81530b42 0x2f4138887104f6 0x9443f2866502de 0x8cc05c824d04a6)))) (q (q (q (w 0x7ac12b83250326 0x1a5205cc30502f2 0x1a5404780b904ee 0x130c58c40b98172) (w 0x1e454f85a90ef6 0x130c10e4079847e 0x189205ec23b09fa 0xa2436c86790176)) (q (w 0x1b7a0bcc27b04fe 0x18ca0c9c135008e 0x20c433141eb81f2 0x9f40b88536843b) (w 0x89635087270da6 0x8562cc82150ef9 0x92e11c80750229 0x75c08a87d70635))) (q (q (w 0x9ba129ca970da6 0x28643bd4187830e 0x2440374263857e 0x9de51d86bc80df) (w 0x1c92141cb25134d 0x782142c8350f66 0x179c058841d0366 0xabe35287310a8a)) (q (w 0x29543b085590195 0xb8649586d10d9e 0xebc36842e38152 0xcb418586ce85cf) (w 0xba63bd85c50686 0x1c32177ca410d59 0xef40a643078d9a 0x151405881b3076e))))) (q (q (q (q (w 0x4fc2dc414d8ef6 0x1f443d0827d04fe 0x2a34356430b8e4a 0x79c27384d88643) (w 0xcfe0c485b68653 0xa36206828d124d 0x1c521a1c2cb0571 0x5540c543498806)) (q (w 0x249a0aac1b5036e 0x244403418b875e 0x11e02386ac836b 0x6de3be88e70fd1) (w 0x178c45089570299 0x2944cf434d8daa 0xddc04883a8869f 0x24005879486a7))) (q (q (w 0x7400f82228013 0xda60e486ac8017 0x1ab20b7c16f0d59 0x1e6c35643739386) (w 0xe3e45e871086fb 0x1ab20ecc1d90efd 0x114c35643b18952 0x4dc14881e48767)) (q (w 0x174c05e839c826f 0x27aa05ec7690a82 0x36a0fbc92b03ee 0x29d4356400b8016) (w 0x22642b681e0873b 0x1e042ea842105aa 0x98a0f0c77b0da2 0xa9401b80db003e)))) (q (q (q (w 0x170c19583451566 0x1e0403e85650ba6 0x147c314862b0da2 0x2bd2131c2bf15aa) (w 0x4e42bb42a58466 0x289414c84108657 0xdc05780de8533 0x8f409585750312)) (q (w 0x16540eb8a250442 0x2f41c740df8a3e 0x1e1c093412b8ba6 0x50211ec46f09fe) (w 0x5c45c81d500fa 0x72409d434583c2 0x7260bf86388277 0x1c4c36089350db1))) (q (q (w 0x40c08081a6871f 0xee62da8ac28207 0x269a1dfc1b90539 0x8ec12d43c382aa) (w 0x1fc11d80e287cf 0xfa60f687de81c7 0x1fc4a5417b82f6 0xffe1da81d887fb)) (q (w 0x1cb2200c9c50ab5 0xa0c1e1440b9512 0xc9c1f243c3826a 0x9242f043278d9e) (w 0x1c401283c28823 0x1dec2a2877d01b6 0x106405982a68833 0x75c1854421857a)))))) (q (q (q (q (q (w 0x1d2415786c0884f 0x151406d877d064e 0x148c55d87210ef6 0xabe21086270fee) (w 0x206a193c3af0bfd 0x1db40964421801e 0x15d423a84df04fa 0x6242fc815712b2)) (q (w 0x6f4006814102e2 0xbdc0078ae882af 0x97c21e85ad0272 0x1844304189834e) (w 0x2414167843f0302 0x10fc09a8a4113b6 0x1ab40208aa684bf 0x148c3bd8545055e))) (q (q (w 0xabe29582bd01aa 0x148c0d7825f02f5 0x5ee0e781351482 0xcea12fc0250631) (w 0x8a41768345058e 0x2934263836513ea 0x9401a802f081a 0x2b6c3fb860b00e2)) (q (w 0x2cc22b86271142 0x106428d86ac858f 0xabc06a868105ef 0x10ce55d84188633) (w 0x10cc35682c70db1 0xb1e2918319055e 0xb1a0c5c18b1499 0x97c56d42c78a56)))) (q (q (q (w 0x293212fc6d91142 0x151437a825f071e 0xabc29182c70ef6 0xb1e2d3829c84bf) (w 0x2641ee827f0215 0x24c204cc1710272 0x19941e582f106a2 0x76c0d085888217)) (q (w 0xabc37a417183ea 0x11e43ae41db8a46 0x7b431782b90592 0x76a0fac43f0e9a) (w 0xfa2157c25f08e2 0xc6609a886f00e2 0x12140ad81090be9 0x12c41fb83f90696))) (q (q (w 0x1c8427e84ff0862 0x14ac3988749022e 0xc6432385eb0c36 0x115c0c98a410466) (w 0x15842124109949a 0x262c0b88b0a82b7 0x84c0ad80b30d4a 0xabc08486ad0e7e)) (q (w 0x148c0ed81f5054e 0x21c44a410984be 0xbb40128a0d06c2 0x24cc3e3833d0cbe) (w 0x1c820adc2cd124e 0xdb444a80710eea 0xebc0ad834106a2 0x14ac05989270fc2))))) (q (q (q (q (w 0x76c291825f0db2 0x1c8407186c082b7 0x2cc3a48731022e 0x42452685230a56) (w 0x38e12f815b054e 0xcf408d8025104d 0x38c15e410988da 0xebc08d823c81c7)) (q (w 0x56e49383931242 0x2cc19080b30831 0x64e03887de82e3 0x1ab20b8c1710de1) (w 0x1c320edca8d0832 0x8f607186d302e2 0xeda12fc1b30a6d 0x154408a834d0782))) (q (q (w 0x1d0c35e86a10e4e 0x8f436986f101c6 0x1c34071871b01c6 0x38c369411581c6) (w 0x5c60718171047b 0xa1433080f70ea5 0x1b4c05986bd0496 0x1d0c071811502e2)) (q (w 0x456071870d01c6 0xd420683451499 0x5c63568071004a 0x92e1d789270d89) (w 0x1032157c4950ff9 0x10640b840938126 0xc9422b8adb1142 0x1c6c35087270166)))) (q (q (q (w 0xed44938a4c82e3 0x38c0b842bd875e 0x1c320b8c23d022a 0x1caa0b8c17101c6) (w 0x1064356821d01f2 0x5c405980d515b6 0x38c38680e3047a 0x94c0128ada82e3)) (q (w 0x38c35e86d30aa2 0x38c3868171022a 0x5c650b8656822b 0x162210ec3c30d59) (w 0x10fc189423d8272 0x38c54b801a84a7 0x239421140e3822a 0x18dc0ed80311472))) (q (q (w 0x1dec2e286c30d92 0x13602683c28063 0x1c44378233070d 0x147c06a8135009a) (w 0x2bc0ab8188809b 0x40c3bf877b0b8a 0x6ec0de851f0b02 0x45620e82e9151a)) (q (w 0x18f431c86450c7e 0x1ab43b5820d037e 0x178c3058031009a 0x115c06a86d50c4e) (w 0xc6071848707b6 0x16e4141813d0fc9 0x1a94398827d00e2 0xa7c14d886f02f2))))))))) (q (q (q (q (q (q (q (q (w 0x148c52087010466 0x169c0288199026a 0x1bd43988114809b 0x169c10386d50bc6) (w 0x1bd208ac51f0b02 0x45439041798082 0x148c17b811582f2 0xa9c0e2804d0d5a)) (q (w 0xc428f86270c16 0x121c07183db08ae 0x13620a87488063 0x5ac0c4c1390af5) (w 0x15942e2832682d7 0xbde28f877b0f02 0x15dc21e88131029 0x176c1d787ee8633))) (q (q (w 0x1ec18c8139015e 0x10a443c8a4d00e2 0x75c11d81c10386 0x1b0435287310c8e) (w 0x1343a480e308ae 0x121c01882a70a46 0x1bd429180d50d06 0x5fc322404d8a46)) (q (w 0x4520e1c72d0d46 0x45654686270c16 0x454374869b0391 0x148c390804d0386) (w 0x38c1ed8457054e 0xe8c2bc404d890e 0x5dc4f282668387 0x141c20181c3014a)))) (q (q (q (w 0x46c0388a4d0cf2 0x1e8451288c310aa 0xa7c2d087cd0f12 0x2aba0bbc23b03ae) (w 0x184c20e830101ea 0x49c2c987cd0bce 0x9fc13e85b9027e 0x1a9411d805108ae)) (q (w 0x3d605386790e62 0x4fc0be81390631 0x1e845128261001a 0x1c942d087cd0f12) (w 0x121c22b80af01ea 0x1cc4352823b03ae 0x99c01b816a81eb 0x163c2a287c301b6))) (q (q (w 0x16e409f81270b26 0x13ac13f827d00f6 0x1cc40bb80f5050a 0x73c02884870d4a) (w 0x1b0411d81d70d5a 0x1d2424383db022a 0xc402682a70a46 0x148c37a845701c6)) (q (w 0xc4a018c5230e42 0x9402086ad055e 0x13600980e2806f 0x10fc48940318062) (w 0x3d605281da80a3 0x40c11b81c70e95 0x6ec30985810816 0x1b5428f807d037a))))) (q (q (q (q (w 0x1040ec8a8d041a 0x144071416b876a 0xffc3a440518062 0x1eac526805107fa) (w 0x14601880e30a46 0x29320bbc4e307c1 0x17dc16e817702d6 0x1ab4071843f08ae)) (q (w 0xc43a1852d04a6 0x1d0a0bbc0511382 0x1f1452683fd07fe 0x10fc071805102ee) (w 0x158c3bb40318062 0x1c6c01887b880a3 0x1844d240318062 0x1bc20bbc43f0302))) (q (q (w 0xfaa018c0311606 0x59452683b503fa 0x714291872105fe 0x38c009803101c6) (w 0x59603f80bc8063 0x1b620c0c5830061 0x3d41f841c3880e 0x54a07ac6c30386)) (q (w 0x29c25080710492 0x1e9c3ff88f70756 0x102420383cd0596 0x3d41f580e30b3a) (w 0x54e07180310302 0x54c17e839f1541 0xc20a9c0e30062 0x29c0ed41818a56)))) (q (q (q (w 0x38c20486f10f4e 0xc40c080f507d6 0x60436940f581c6 0x6bc15283868387) (w 0x7261898135092a 0x1dc42985c90ce9 0x2a34215820d014e 0x293401b81c90d5a)) (q (w 0x70c07a818102a6 0x1fba01bc1810de2 0x83c0388657079e 0x38c01881850476) (w 0xdc0c087430386 0x1dfc06480b480ef 0x1fc2928b1d0efa 0x1a6436186af03e6))) (q (q (w 0x1fc1f340b587b6 0x2d40a9c6bd01eb 0x6043a18077149a 0x1de01880e3006e) (w 0x1b4c3a183e70309 0x1f1452683fd0a56 0x38c03b8037087e 0x12e449440378062)) (q (w 0xbfc48580778b3a 0xc60718031006e 0xce201bc03d01bd 0x1b1201ec2c906b2) (w 0x1b64368831511de 0x2d61fa84450d92 0x1ab437a804115f1 0x1ddc2a282331482)))))) (q (q (q (q (q (w 0x148c3ff80d50ef6 0x35441881da81bf 0x20bc41d82e08303 0x1ba434d86e70cda) (w 0x37c36980d50302 0x2c1433b40df87ea 0x19c436884550fc6 0x1dec2d085e30a8a)) (q (w 0x1b020c0ca4d0daa 0x151c53480a7106a 0xc543ff851f0eee 0x2d40c088ef0387) (w 0x38c1fa8031088a 0xdc33440b581be 0x15fc11486770cda 0x1c41b0841f0efe))) (q (q (w 0x1dec2a283ab074e 0x70a01bc6290c1a 0x10c41d780370596 0x6042d085e30ce2) (w 0x37c05a86d30daa 0xde1fa80e308ae 0x1d2405ac4550e41 0x23bc52686d50bc6)) (q (w 0x100c3a28031088a 0xfd407180370826 0x37e1d28acc806f 0x276c59680a507de) (w 0x4b20c0c4450832 0x40c09f800d0656 0x10ac41380af0e9e 0x115c08a81db0082)))) (q (q (q (w 0x1bd428f85810426 0xbb455c882a822b 0xaec06f86e707da 0x276c09a8181014a) (w 0x1d2408a86ad0832 0xdc222852307b6 0xc43bd85c501c6 0x1ab416789da8303)) (q (w 0xf6c0c08749022a 0xc415384450a46 0xac4445411581c6 0xdc01880e3022a) (w 0x4561a382f6806f 0x1b043528731084d 0x111c15685de8303 0x40ab85cd089a))) (q (q (w 0x40c174800d015e 0x1042158827151a 0x168420e81150302 0x18342a086d50bc6) (w 0xe6428f85810c52 0x1d2436c8721082a 0x115c29186f50e7e 0xc401b80e307b6)) (q (w 0x27bc1a381808003 0x150436a85a102d6 0x1d2436c87210c52 0x452685230dea) (w 0x209a000c457006e 0x2bc393873b02ae 0x1074106810305d2 0x115c02081db0856))))) (q (q (q (q (w 0x1b542f1851f0b02 0x1d0c369871b0de2 0xc422283130d5a 0x2a3440a40378002) (w 0x4fc29b856f038e 0x49c13f827d00f6 0x9dc3e8872504b6 0x1a8439386bd0aa2)) (q (w 0x150436a85a10de2 0xdc3a186d30c52 0x83a000c4570002 0x4b201bc56300fe) (w 0xec0d0819f0aee 0xfb208ac20d0ec2 0x13b415d80a51602 0x1dec2ea89db0832))) (q (q (w 0x454548805c82af 0x1760b382470486 0xa3c08ac2db0289 0x1720cfc30f0bc2) (w 0xd8c0cf81a18d4a 0xaec476839b00fa 0x1cfc0ab86ad0212 0x102c1a083f50a46)) (q (w 0x115c1da89ef08aa 0x147c2c085a707b6 0x175436a86130bc6 0x71415382130ef6) (w 0x111400081f9149a 0x67e3dc80e30062 0x162c0c184e11651 0x1e043e887250f1e)))) (q (q (q (w 0x1b2412586af03e6 0x56a0e1c4570d32 0x3320adc94b0476 0x293431483b502ca) (w 0x1ada066c44502b6 0x56c52680cd006e 0x147c2d3819f0386 0x40188445038a)) (q (w 0x8542f04001809a 0x1b542d080a70502 0x33600080ce806f 0x5ec29189d313dd) (w 0x148c0b586f4819f 0x422b80cf0d5a 0x4bc0668a4d1382 0x134c0c940cd8f72))) (q (q (w 0xfd405283ef133e 0x23d2067c6d10832 0x334026415b8826 0xebc30b858a819b) (w 0x21d437a86a5083a 0x60c038827d0bce 0x105412d8a551256 0x148c0b2c94b0476)) (q (w 0x90437a416b88ae 0x29341da80cd08ae 0x5ac291817b825e 0x4bc00080e3054e) (w 0x13d4526416b819a 0x5960b2817a8327 0x1b4c0b5c16b0f71 0x2940ad819482f7))))))) (q (q (q (q (q (q (w 0x8ec12d807109ea 0x54c526415b9296 0x4071817b02b6 0x54e0b580cd025e) (w 0x115c0a981650da5 0x334097800101c6 0x3360b5871b02d6 0x1cfa0a9c34f0ef9)) (q (w 0x8cc52086ad0342 0x147c2c0821308ae 0x17841c4811482b7 0x148c0ad878f0b16) (w 0xc3c205815300fa 0x27bc36885a10c26 0xa9c1da83db0daa 0x38c0fc8a4d0062))) (q (q (w 0x45609780cd0f72 0x1b441fa80cf02ad 0x55e594858a819f 0x147c2c0805d1212) (w 0x17452a827d04fe 0x33c356873b0d42 0x160403e840b0da6 0x1b5428f81530c26)) (q (w 0x7e452683b513de 0x84c071803108ae 0x4540978001019a 0x89a018c1150e36) (w 0xebc11d889500e2 0x176493894b06ea 0xed40a9807f0d81 0x4291805d149a)))) (q (q (q (w 0xc4066812f01c6 0x17407a8a4c819f 0x33c02ec6c90d6e 0x40978031019a) (w 0x163410f40cf81c6 0x1a9c1fa811b0862 0x1c449e82eb04b2 0xdd41d7823b112a)) (q (w 0x1af207ac9271296 0x54a067c031019e 0x2934067807f076a 0x4bc01880cd01ea) (w 0x33402e80e30002 0x38c000812f0062 0x71c4ac40018a56 0xc606d82070206))) (q (q (w 0x1c12000c0010099 0x6c4356404d80ae 0x22ec442802500af 0x151c0eb80b315b6) (w 0x6b4356405d8a3e 0x71c3838536819b 0x67402b40b38166 0x2cc06d8885004a)) (q (w 0x46c080800d027e 0x6e412d827d04fe 0x1f4411d87250f42 0x1d0c02986bd03ae) (w 0x1dec2a286d50b42 0x1c6c00086290a82 0x892006c7990a46 0x1ec09088cb015e))))) (q (q (q (q (w 0x96c093830b04fe 0x1af42a882770e4a 0x1c9c39a80530072 0x1b542d086f10d42) (w 0x18a42a0877b0a8a 0x1e6429187430002 0x1c6c291800d0156 0x15e36c800d8a46)) (q (w 0x16e429b81c71195 0x9fc094813f024a 0x75c39287a104fa 0x1ce436087310d4a) (w 0x1c8c37a8749082a 0x151436a85a100ae 0x3431485410ef6 0x15e00687210002))) (q (q (w 0x9fc00c8add04bd 0x1b04392826704fa 0x2a9c4508053082a 0x1c4c55d87310d4a) (w 0x151436a85a101aa 0x151c31485410ef6 0x71c29b40198a3e 0xf740e0827d00f6)) (q (w 0x604392829904ce 0x57c39886a50d82 0x14c0cc849d082a 0x1b6400c8ab505fe) (w 0x168424384430e92 0x151c31485410daa 0x3439080010a3e 0x173c1b3401980ae)))) (q (q (q (w 0x46c1c1853f00ba 0x1334264827d04fe 0x49c23981b91186 0x10540eb823b0e4a) (w 0x17c430680530d82 0x10ec31485a70b2a 0x1cc4352873f0a3e 0x6436c87390e92)) (q (w 0x343908001001a 0x3200cc52b001b 0x3600c87450a4a 0x25741de81470c01) (w 0x1b3c368830905b2 0x2aec2918a968033 0x1b4406e83d680af 0xdd412c885b07ea))) (q (q (w 0x14c360405d885a 0x293408b899f00fe 0x176052842d00ba 0x9641b08a771499) (w 0x3dc204866507de 0x148c33c805d0e42 0x4bc3bd85d5014e 0x3402b80a51382)) (q (w 0xdfc33a405d8002 0x2c9c2a840ab86ea 0x8cc12180310d5a 0xb540a283890f1e) (w 0x1f41f783610736 0xfd4187807101ae 0x27bc22a840b133e 0xf6c0558a4d076a)))))) (q (q (q (q (q (w 0x184c2f185a1014e 0x1dec2ea85450daa 0x2704097851f0b02 0x1740068057014a) (w 0x1743a2805d0ede 0x1c403f81928063 0x197407d864080af 0x9c04c405d8e2e)) (q (w 0x1af40b8871a8133 0x148c006801a814f 0x14c39040ab8062 0x405587450a56) (w 0x16ac33240af825e 0xdc03a86790132 0x1c2d080af0d82 0x1c4c56d86d50efa))) (q (q (w 0x4bc05587310d4a 0xbc2003c9c10062 0x21d442c84410692 0x293433283750f8a) (w 0xdc03f80750cf2 0x1c405586d90d82 0x3400080af0efa 0x149c000c0070062)) (q (w 0x4a003c00103fe 0x754131400d8a4e 0xde1288a668063 0xb2c5748315121d) (w 0xdac1a140998576 0x1e02055c3a90756 0x124c057c77f0902 0x249c1e485488167)))) (q (q (q (w 0x24b42c540cf88ae 0xbc405540d58236 0x3761e786568157 0x38e224844708b5) (w 0x15043bf89f10441 0xe0436840f58c52 0xc60a18030822b 0x1fc03d833f0581)) (q (w 0xec0e980728243 0x18a42a0877f0442 0x5f409c8b128077 0x35c36387dd003a) (w 0xe5c26c412780f6 0x1b4422a818a8253 0x185209fc77b0bce 0xc743cf414387ea))) (q (q (w 0x1d6a0a9c93905f2 0x1944245415b86ee 0x19942dd871282cb 0xd8450e822282d7) (w 0x5c6314860d099a 0x1e20bdcaaf1321 0x5d435640798776 0x13e0cc804e82eb)) (q (w 0x1ab2025c1990095 0x7343564181835e 0x4d609a86ac8317 0x1ab2021c0430d59) (w 0x12435641938356 0x4c609886ac8093 0x1ab20cac1cb0d59 0x2114356419f8c0e))))) (q (q (q (q (w 0x6ae0cc861e8343 0x1ab20d6c7fb0d59 0x66443541af8fe2 0x6a60cc81a88363) (w 0x1ab20e0c199096d 0x25e435641c392fe 0x71e42686ac838b 0x1ab20e4c7a90d59)) (q (w 0x1ff435641cb8fe6 0x73e25786ac839b 0x1ab20eaca230d59 0x290c35641d7944e) (w 0x7ce0cc8aca83b3 0x1ab20fcc1991569 0xaac35640c7818e 0x7960f286ac83fb))) (q (q (w 0x2062103c35f0d59 0x2454356420d8332 0x8564b386ac841f 0x1ab2112c9510d59) (w 0xc35640d981b2 0x89e57b86ac8007 0x2b7a114c4a30d59 0x2b5c35642418332)) (q (w 0x92e4b886ac848f 0x1ab2128ca210d59 0x1bec35641df83be 0x80e10186ac84a7) (w 0x284212cc8230d59 0x2bec356425b8332 0x98e36f86ac84c3 0x1ab2133c9cf0d59)))) (q (q (q (w 0x280c35642778622 0xa3e2b586ac850b 0x1ab214ccb2b0d59 0x54435642a590fe) (w 0xa9e38086ac82a3 0x1ab2155c3950d59 0x27435642ad948e 0x4ee09d86ac813b)) (q (w 0x1ab2035c06b0d59 0x1d1c35642af8dc2 0xb2e43986ac8583 0x1ab2089c1130d59) (w 0x6642794137826e 0xb661e386ac8333 0x1ab216dc5a30d59 0x554356402b8056))) (q (q (w 0xa0e14186ac82ab 0x1ab207ac0f50d59 0x29845264037806e 0x35615d80d485bb) (w 0x148c170c0010d1d 0xa4175c0010d2a 0x113422384c885ef 0xbf6023826285f3)) (q (w 0x28ca180c0ef0cc9 0x3c407686650ffe 0xc2e4288a3c8613 0x39c0c9897712a9) (w 0xb0419889ad00c6 0xb424483710232 0x71e21f81c703b2 0x71c29683710221)))))))) (q (q (q (q (q (w 0xaec54241c7887e 0x1e00389888583 0xc4e29383118052 0x1a52072c0e50e69) (w 0xe240c843198002 0x35457e431d861e 0xc86291831081ab 0xc4215cc2c90571)) (q (w 0x240423b42c98a56 0x1594013800a864f 0xc74368400b8a3e 0x2abc1f1858b0f02) (w 0x9fc3ff827d01d2 0x1ce43a4823b0e4a 0x168410986a50e42 0x270419086d50c26))) (q (q (w 0x9e1888527000e 0x9a184c3210611 0x55c3c040278592 0x1ffc13e80e9155e) (w 0x8ec392841504fe 0x84c35287210e92 0x1b542d0802708ae 0xc244e082eb0642)) (q (w 0x35408e402785d6 0x175428f8595047e 0xc4c01340d58ef6 0x1a1a08ec6bd004f) (w 0x207408e415780a6 0x9f6013894a847f 0x9f410ec08f0439 0x148411f82e10092)))) (q (q (q (w 0x1424177423f8e8a 0x33a13fc44508ce 0x8fa067c7c90562 0x1d22184c2e10a52) (w 0x128429287a70822 0x1b4c076851f0b4e 0x14a4184823f01e2 0x27ec4ba423f847e)) (q (w 0x876024821c8613 0x1c8218ec523047d 0x9f418e832b8e46 0x8fc293823f0a56) (w 0x8fc2918318863b 0x149c18e827d043a 0x7ec324421d847e 0x3cc369885104b6))) (q (q (w 0x20438d80ed01e2 0x1d0c170821d023a 0x2c1c46881ea81db 0x18ca078c00101ee) (w 0xa7432581bf01f6 0x3c433382810822 0x168433f8693043a 0x1a4c0ab80010daa)) (q (w 0x600080270cfa 0x3ac074870f0c69 0x32c21840f1804e 0x17841fd80ad1162) (w 0x179c2ac828103f6 0x47636a85a10ef6 0x104453e80ef0c9d 0x1abc07886690502))))) (q (q (q (q (w 0x1b542d080270d7e 0x19da000c001043a 0x543dc40f1823a 0x14ac00080ed02af) (w 0x6fc0d1400181da 0xcca076caa30c8a 0xb343e3810905da 0x118c566410982ce)) (q (w 0xd5c06082a1109e 0x8740fc82ff011e 0x1b20b3c2eb0002 0x218c12a8021113e) (w 0x24c4050838d01fe 0x47c03383510266 0x22541c58729159a 0x148c1668927012a))) (q (q (w 0x860b382eb0002 0x16842b685d10585 0x251c14f834b0136 0x191c33281bf0492) (w 0xfdc4eb80eb01d2 0x1cc4389818f06ca 0x115c10e83250d4a 0x59c1758523090e)) (q (w 0x415e8021149a 0x148c39082f704fa 0xbdc291874905ee 0x840fa80008043) (w 0x2b02010c2f704fa 0x3044d48581004a 0x8744fe851f0236 0x41758445095a)))) (q (q (q (w 0x26040df864680db 0x3044d48025008a 0x1b4291851f011e 0x9f41758021043a) (w 0x1c3420581e080db 0x232436a8a4d0c26 0x842228457064a 0x26e00082bd00da)) (q (w 0x8404d85230e7d 0x26e291809a8143 0x42452681e10e25 0xd04205809b0db2) (w 0x1e042c086130bf6 0x28428f86d50c4e 0x115c10e8325057a 0x26a204dc06d0002))) (q (q (w 0x2dc07580ed004a 0x47428f86770b02 0x1b5c39686a30e22 0x8410e806d0136) (w 0x864c6827d05d6 0xbac0108143027d 0x27c30a406d8002 0x1d0a04dc52306f6)) (q (w 0xbac04d871b00da 0x191a036c02104fa 0x3ac119809b91a2 0x148c09f89d7110e) (w 0x9f4000821d05ee 0x4bc036802105d6 0x14ac2df8001931a 0x8629080018002))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644694202),(1,131953946189870),(2,3033037474736217297269997036726999103628779534),(3,1523870),(4,517972787932028935),(5,481939038278918155),(6,2040027),(8,1008923428546789520),(9,1966299),(10,136354878382177),(11,2332729673507765141262236760924182),(12,7342531890958588393639694725513260),(13,16107061274),(16,16980238522),(17,16107921566),(19,1523767),(20,1966239),(21,1040432129907769390),(22,1058472920454783090),(24,3189163110394501667810622568855292361517940746),(27,136901479964718),(28,9150666050928169631791),(29,19109822904840388723010964683852341270),(30,1040445326933696657),(31,9150666038282174193695),(33,87420906364974),(35,113809185431598),(36,113810124955694),(37,86871083442223),(38,70730425570698803507068954),(39,113259362508847),(40,1117015865104793660),(41,126456119107681),(42,1378133375638200343),(43,8080367521303252688919),(44,1085481322938507406),(46,1035883995830878224),(50,1080981570527158298),(53,118210050646062),(55,127008291610783),(57,32342455257719094366240774),(59,8523409193480704614602),(60,544998782669348889),(64,1117024664419754081),(69,131955825270898),(70,96720817753091287584038941),(73,1040449725315604622),(76,55500400845644456337817044060641550367),(77,138548129234991),(78,351604291002770912147912638490),(81,136351656902704),(83,8855256863291404902416),(85,8523382168583398432918),(87,7637843812574193508374),(88,1288079526508879883),(89,69823103471688896651452438),(90,12987642858151044939863),(92,138551015956594),(94,127243907144467899847467030),(99,1085468126920122414),(101,386577386038335467288713041540026365878298),(102,792727002435403815),(103,1121523315238363278),(106,8522940745993075220505),(108,8670987630975223283758),(109,157232243359758),(110,8302012232489628852247),(111,968389931717550246),(112,69823362131476081516896302),(113,196819494412326),(114,1080992568865349731),(120,614065412020182577873229930530),(122,6493501639416145502230),(129,166029410197518),(131,1612415116274950179),(133,623994626251410553930956455960),(136,1058472921126355058),(137,1085494515131858990),(138,53332220223571),(139,1135043460573347929),(140,12081004712),(142,3689785713937504026653),(143,14161477815),(144,193140409412957761349448032266),(145,30239791308823),(147,2150190451166623591223145204506647),(148,995412629731557490),(149,1042420474522404676952757035030),(150,10847144912192706764806),(151,2031736),(152,127004935774254),(154,127005875298350),(155,68613440102104832433602606),(156,222653386407942),(157,8892366574258851520558),(160,224852409663494),(162,30226576990133590396829724),(163,1824012830304206920),(166,164713282907300588285135744695686408691735),(167,1515580),(168,716157013214765102),(169,8523382168583600185458),(170,833264898251276334),(171,1117025214175903927),(172,3394610782210705539086),(173,120411020517529),(174,7416487435123968778406),(176,8043708243432174264408),(178,614085967375065207023912886330),(181,846827157241300856178161147959),(182,10994736881380184383498),(183,102815948431406),(184,66194370739048437453832234),(186,129205167022126),(187,1058472920723677298),(188,1135020358949396495),(189,9298276019117101285473),(191,450385803542257681),(192,96768433111086),(194,15100985398),(195,284758551601661215156275036194),(196,164379270135814),(197,132503030800430),(198,14942272545964605792262),(200,299613227610234533879222730786),(201,94019452526638),(202,97318121644078),(203,102815746965618),(204,927842139223859247),(207,103915459821614),(208,93469830922286),(212,1040455772025569327),(213,128657021952047),(214,1085494517078237230),(215,1062978718233223214),(216,1035928531555762223),(217,14351814606019314769930),(218,118761685950623),(219,7969961764346052993050),(224,8523413693780991590447),(225,1040428282355720238),(226,8670987648019868377134),(227,76171477279255114640408622),(228,1058448727910498350),(229,932332544376094766),(230,1040432130646196270),(231,70730646931632093517832238),(234,8523364137141049483310),(235,8375664084310824402990),(236,1085494518957285422),(237,1040432124538380314),(238,34457595853725325345546271),(239,72844680538322124657705006),(240,284757040333823350210204196942),(242,6936818037214422122542),(243,12148170866),(246,12282388594),(247,12550824050),(248,6936868843000473018281953585455155),(249,1035946124346056751),(251,284756435760206055206260326431),(253,3959816221),(254,1058448729051447342),(255,2040048),(257,1058448727440736302),(258,103916131229862),(259,1121523315976249390),(260,842273745968218226),(261,16174530590),(262,1053945129088532527),(263,8597218666330316947502),(266,1058449279075696686),(273,58830449360938),(274,1058448728715903022),(275,1062978719843835950),(276,9335137998015013806126),(278,1080963971965771799),(279,8597025012095827361942),(283,2454424131129564483342029243564063),(286,168777316646918),(288,1053962723153895471),(290,3154452505),(291,1085494515199189038),(293,1044962122310950958),(296,1040432681274720302),(297,132503232192558),(300,1040455770146414638),(302,1360130521329647633),(303,2028377149487147582856308617043978),(304,8523413693231168675886),(305,1085458779393343534),(306,118210050842790),(307,1058448727104962606),(311,517973337956999210),(315,1040432129639333934),(318,1523894),(319,75264266387669292573155374),(321,1040432131384459310),(322,9298240006267967332398),(325,247606446115881701997610811420),(326,1040449725315358862),(327,76170997447703980284264494),(329,136355885252797),(332,1040434330541932590),(337,1058466322848104590),(338,69823841746828046554710062),(339,1085496714423746606),(340,1135043455740551260),(341,571994192503022838055887429655),(342,74962256293718159294316590),(343,9187559541825710022702),(346,76170370235876478154375255),(348,1040448076048335047),(352,109407246106646),(354,12027736550504451858438),(355,29058629680),(356,1843386),(357,1058466321506164782),(360,1035946125889749142),(361,136354609979506),(364,72846414752957380297039918),(365,581897712522198550910600110126),(366,12766110732555360362522),(367,986402131404865678),(369,247617327702812479853590470685),(370,8523287577596651708530),(371,14563418204),(372,53331616178190),(375,127005942538286),(376,119311441690777),(377,127007620407462),(378,4243215057748501389391),(380,203417369485362),(382,1085481320791023662),(384,138549136597016),(385,1053962723422486682),(386,102816619053134),(387,100954161428939081547038734),(388,8634112174271495790734),(389,1117024661198209071),(392,1966266),(393,2039994),(394,139103053766856),(395,136355549462588),(397,1040445322906222615),(399,1067469673812541582),(400,2072762),(403,297137347420929252496962289698),(404,136903292002418),(405,1135043460976083127),(406,1504246261309063182),(407,1945599024791339022),(415,179772432924678),(418,156546838469059099109592730127791410069514),(425,120411020517535),(426,8154447287109207810198),(429,1080994218401956027),(436,132503030833198),(439,9150593986729276547159),(441,842268248410013742),(444,14430134386),(445,14698569842),(446,1121523314097201198),(451,12349530278),(457,1040455773166624934),(462,1441281085924638766),(464,1540278906820018198),(472,86446866914381592246206495),(473,1058448727105191982),(476,57494912166266088324436146942078345242),(479,21476286524),(488,136903627759817),(489,136903762043084),(491,1135043460572840025),(492,74961665925842512922214550),(494,175929980952593),(495,770178765380444234),(498,1558296054712582170),(501,14765744330),(512,3209985700643714883598),(514,287),(518,1040449725315334286),(519,1139539913039519898),(525,106394770402106483938173015),(526,1585333595798102089),(528,3357663246469174509575),(533,43433863667734),(535,1450044),(542,549957784193497929607120731413282958934050),(543,129208120270962),(544,15705358563),(545,15436898419),(546,15705333875),(551,15975704552955713871886),(552,1139531116342476954),(554,1585333595798208599),(559,1080990919330308294),(560,8523382168583801094294),(569,13208413748962376736809),(577,120960977658043),(583,846816880043695580120248672326),(587,8707921672962383143112),(594,1085496717511073962),(595,1288147144863375386),(602,1135039063399170220),(605,6899906535768945041562),(611,1666451723256750181),(616,120960977617055),(618,1950106471165779999),(620,134154512908402),(628,963870386419859479),(631,9150688560678224183411),(635,11437526324480443850790),(637,127243907139973097386860582),(647,2028481148238765635688335702958102),(653,1135020358949396506),(655,432),(668,282280554353321082217820389410),(672,3449143),(673,3481903),(674,3514655),(678,3514641),(680,136355549462585),(681,96768164479022),(685,1288077325875011598),(689,1117015865104793657),(690,3547423),(691,2064609),(692,827009236169709322316370542671),(695,3186983),(696,12617998506),(704,3547439),(709,66527433523256),(714,3547447),(715,1121496924475826326),(717,1666447868322136114),(719,129205167038621),(723,3547457),(730,1288077325875011610),(735,1966305),(737,3481935),(738,3514703),(745,3449175),(746,3514711),(750,3514715),(752,175925820325917),(755,3514721),(756,481935743771099215),(760,3449191),(761,3481959),(766,3481963),(769,4021732510230617849890),(774,3449203),(775,111829881547431942942285874),(782,104581381609640746623402010),(784,9298001285247925452954),(785,103366643671154),(786,103366643867802),(787,416),(788,420),(789,424),(790,1135026963334258715),(791,124259109585010),(810,103916399558813),(823,1116992773749702686),(840,7018293144695921463842028973703194),(852,16375799922),(857,9150620988537844391975),(861,842274846687944858),(867,463901001343385614),(871,6510313552),(872,6510313560),(874,413),(882,124259243876466),(885,1080983763846627357),(891,8043744286519219970071),(894,517964540790104090),(900,8523382166934332252302),(914,175929981108279),(917,1080950781651574799),(921,27505128679287941501263894),(934,1085496717980852429),(938,3383583),(944,491568),(945,12617998487),(949,927828394320977935),(953,4464634536726975152184),(955,491576),(957,428),(958,2080587798),(959,2080555022),(960,6510280784),(961,8486322008206566809616),(965,1135037413930401981),(967,66528238829624),(968,8043712770668483002454),(970,517972787932479526),(974,103366643654770),(976,1396182408629731366),(979,1277980),(982,175934411194424),(983,409870999954382877),(986,1771099121151404851214),(988,16175071328),(990,1139513522008596634),(999,10588822941716789379103),(1000,8120623152),(1006,463901001410535438),(1009,9150593984536427307062),(1011,819742001720664094),(1018,842273746773524594),(1019,3416411),(1023,138550948626493),(1024,252227969492369422),(1025,8634112177563386011744),(1028,1117012017016111272),(1029,102816686727318),(1030,102816686727321),(1032,1135028614817284268),(1035,102816753819802),(1038,1117024664420090039),(1046,136349642858551),(1049,118209782366374),(1052,13208332681418425950255),(1057,120960977617083),(1069,120410617782426),(1071,100954161410918086504693774),(1074,10552596076484711604255),(1078,123155436535866),(1080,842273747041992818),(1088,12550840477),(1091,101167351980146),(1094,3691380761),(1095,986391685037965471),(1098,1040449725517127830),(1102,1085494518957400233),(1103,103916131229846),(1107,14497276083),(1113,517972787932512298),(1119,134153036587122),(1120,106394770402106484475428961),(1124,9150666051479267893455),(1128,3758481425),(1129,1288072927291629590),(1130,1135041810500395123),(1133,9298240006267967594703),(1135,7600878292671192621082),(1136,8634062633025789968498),(1145,120410080764018),(1147,972895730301067417),(1150,1085496717980950733),(1151,1121520564580032626),(1153,945838393240854617),(1154,127008761258150),(1155,103366643630194),(1156,458800),(1160,842274297670320242),(1163,1288072926217814033),(1164,846779546565034098),(1166,986391685037899935),(1168,1044962122311327951),(1170,10552618574133829296142),(1171,127008090284239),(1175,76171477238698530483658866),(1182,127008023109787),(1183,1008885487811043375),(1188,16980033590),(1189,1490998),(1190,57128644878783260614418486),(1191,136351656902713),(1193,175925820260381),(1196,14315123789751940145186),(1200,14905419600110645796898),(1201,102816485294234),(1206,120960977428594),(1207,124807925784691),(1210,1053962173465280654),(1214,1121511768352768114),(1216,15975704609030874193934),(1218,16979836958),(1220,1294366),(1224,1135020365459497048),(1225,1121499123700424818),(1227,1135011021960126620),(1228,103366643630231),(1229,846779544954421390),(1230,102815008759950),(1231,8080367511959618904086),(1232,120410080772283),(1238,1040455773099507878),(1242,108203104088588605979025455),(1243,8375664083211111284851),(1245,139100771688618),(1251,1135026963334570077),(1253,9150593952648576835612),(1254,9150566928848098377817),(1256,1080963976328306711),(1257,1135020365459497041),(1259,1135030266030686301),(1264,1117015867252736089),(1265,1135035763588194379),(1271,66526963753040),(1273,1135030265761964121),(1275,1117016410699268112),(1279,9150638968851158327395),(1285,8634116675671562698867),(1287,124806650757288),(1300,1139513522210095258),(1301,118210050850999),(1305,4026982425),(1311,1080977163420950543),(1318,1753174),(1320,120409074098346),(1323,1080977170870165519),(1326,123323642009937538569273382),(1327,1288055334031802385),(1328,12765664863547799822362),(1329,47832447049742),(1341,1116992772810154000),(1344,1080983759416959003),(1345,1080983767805583387),(1347,47832447049754),(1350,43433863667738),(1356,1117005969499996217),(1357,138555108565047),(1358,8301998703555718029335),(1366,8120664119),(1368,1548344),(1374,74962256293718162583183510),(1382,116010759012502),(1392,1058466322848489614),(1396,12322780866295170981919),(1412,32438747373585),(1415,8782991532627495134653923331399694),(1416,1441288236308021308),(1419,1135026960583024723),(1421,391858252256043039),(1423,1085494518957351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d12000c5270001 0xf402540218042 0xbfc1f5831515c2 0xd1406b8016807b) (w 0x600080208097 0x512010c3790651 0x2604197406d870a 0x18c4140808c813f)) (q (w 0xc84195408d8c76 0x230439040a184fa 0x1205bc0010bc6 0x9740d287810486) (w 0x6fc1a388d107ba 0x1b2c36186370066 0x16843bd854d0002 0x1628f85810daa))) (q (q (w 0x3b631c8b090cd9 0x283c1f98495018d 0x3041418acd04c2 0x4153808f00de) (w 0x3fe09a80070622 0x754141880906a5 0x111444e8261012a 0x1c000827d01fe)) (q (w 0x27207fc3110142 0xf1414083fb015a 0x1afc35a864f0cd2 0x98c09a86af0d6e) (w 0x9c02180ef01d6 0xb3a021c0070622 0x12f400882f307b2 0x11ec127889d0922)))) (q (q (q (w 0x46412980c7035a 0xbbc0478283159a 0x1c1888001054e 0xa0c4044011826a) (w 0x2540ea80df0752 0x111444e846d04c2 0x10c13e81350022 0x284003800101fe)) (q (w 0x92418040118622 0x148c07587ff0eee 0x148c3a48311000e 0x107403640438622) (w 0xba44a987810d9e 0x6fc1a385a10bc6 0x1afc31a86d50066 0x1abc35c86b70d62))) (q (q (w 0x15a2013c001004e 0x29341d780c113a6 0x3a420d899101da 0x1b542f180010112) (w 0x5ec31585c30db2 0x148c1ed80270002 0x4402180070622 0x9e18885230e42)) (q (w 0x472021c0ef02c9 0x27344e5864d0cb6 0x18b4065406d878a 0x1b4436787310d4a) (w 0x271c3ff81fb0bc2 0x168418885230f4e 0x3ac02186d50aaa 0x1c42021c007004e))))) (q (q (q (q (w 0x25639686a301e2 0x10e18880430f71 0xc440748523016d 0x27636a8043000e) (w 0x1636b83c50009 0xcc0df8347013d 0x22447b808d0576 0x16841da806d149a)) (q (w 0x1407683af0daa 0x1404a800102c2 0x1c000809d02c2 0x10c13e80270022) (w 0xc4c16483110f72 0x1b5407480b68003 0x1c188852301d6 0x1c0008886800b))) (q (q (w 0x143ff87770466 0x14ac13e83110a46 0x95c000c3130622 0x417f88f2800b) (w 0xe0018000800f 0x180a008c2670001 0xa24111830d050e 0x394239826f0e4a)) (q (w 0x1cd43a186750e76 0x1b542d086bd0d42 0x1cf2013c62b0be6 0xbb41fa88b308aa) (w 0x44d080691086 0x16842a887ac8067 0xc0a021c0010daa 0x1b6000827900d2)))) (q (q (q (w 0x2046c1e30001 0x5d4000409582e6 0x27e0f78000813b 0x2050c0c50001) (w 0x9b400040ad8186 0x2fe05f8000816f 0x205dc0bb0001 0x9d400040c184e2)) (q (w 0x31613980008187 0x2063c2950001 0x140b640cb84f2 0x3b60b7800081bf) (w 0x2078c2690001 0x9ac00040ff8522 0x47640680008213 0x209fc8170001))) (q (q (w 0x6ac00041438fea 0x5860d78000828b 0x20b2c94d0001 0x65c00041679086) (w 0x5be2b8800082db 0x20b9c8ff0001 0x26740004175923a 0x63e0e2800082f7)) (q (w 0x1520cbc8bf0001 0x7240004055800a 0x6be1b980008357 0x20e2c92f0001) (w 0x12ec00041c99332 0x78e3b1800083ab 0x20f5c9110001 0x28a400041ef9342)))))) (q (q (q (q (q (w 0x75e0eb800083eb 0x20fcc8810001 0x1414541fb92da 0x7ce0f98000843b) (w 0x2111ca2b0001 0x7f4000423f8c4a 0x9263ce800083fb 0x2127c7ad0001)) (q (w 0x188400041e583ca 0x836106800084ab 0x212bc2650001 0x202c000425b90e2) (w 0x85610a800084bb 0x2112c2250001 0x264c00040d981b2 0x98e32a800084c3))) (q (q (w 0x2132c00510d9 0x8a40004227844e 0x99e48c80008453 0x2120c2410001) (w 0x120c000426986b6 0x9b6182800084d7 0x20efc1df0001 0x266c00042718d76)) (q (w 0x826104800084e7 0x213ac88f0001 0xb9400042799376 0xa061ce800084fb) (w 0x2141c6e50001 0x8bc00042038406 0xa1e4db8000845f 0x2144ca510001)))) (q (q (q (w 0xa3c0004285850a 0xa3e14c80008517 0x2148c2d30001 0x258c0004295854a) (w 0x4ee09d80008533 0x214ec9070001 0x384000406b80d6 0xa86157800081c3)) (q (w 0x2152c2cb0001 0x4dc00041e983d2 0xa9e1d98000826f 0x20eec00503b9) (w 0x167c00042af8762 0xb0e16d8000857b 0x205cc0b90001 0x188c000408b8116))) (q (q (w 0x63de80008593 0x14e2093c005024d 0x68408c4005800a 0x6be14c81af0343) (w 0x156c11080250199 0x1af42ca856500fe 0x88605080ca819b 0x16843608725025d)) (q (w 0x148c165c27b0daa 0xb6e00982d3818a 0xb6a170c5b50d29 0xcc39b42db8142) (w 0x1b5436885e3076a 0x2934034816707ea 0x3d603f80f48067 0x293401986b70d0e))))) (q (q (q (q (w 0x59c42d825306aa 0x184034808d03de 0x2dc0e8815f0026 0xce04e82db01e2) (w 0x5c2172c8b30e79 0x1cda0b8c7191006 0xcc04f42eb93fe 0x20440b3403385b6)) (q (w 0x28410a829900d2 0x4ec22182290442 0x8820b3c0330026 0x59e0198167013e) (w 0x216c107833505b1 0x94c08c81a107e6 0x1b414c80cb00d2 0x4c050806d8276))) (q (q (w 0x3600681670066 0x147c2b282e10d81 0x95c13882228067 0x2c03e823c82cf) (w 0x1be43bf877700aa 0x1c6440181710c7a 0x4bc02986870d3a 0x9b417e8553004a)) (q (w 0x992005c527064a 0x9744f08071133e 0x2c1388a4d023a 0x59c11f827b02be) (w 0x149c152828901da 0x9ec217800d0026 0x47a005c00d047e 0xc0c11f827b029e)))) (q (q (q (w 0x284006800b054a 0x85428a82268017 0x4013400d8886 0x34c013405382be) (w 0xfd428e82690646 0x13bc1d7871b0da2 0x234030805b114e 0x340af805301e2)) (q (w 0x1a3c012892480a7 0x15940298a4d0612 0x36005800d0a3e 0x10a029c551053d) (w 0x31c013400d801a 0x1af407a868e80ab 0x72403482d1149a 0x57c02a80c503a2))) (q (q (w 0x2c0068443031e 0x340dc8052801b 0x2c42006c51f0b4e 0x34029c0c304f6) (w 0x36296851f0b4e 0x1ad4334816505c5 0x1c9433786970d72 0x147c2d3827b018e)) (q (w 0x22c26a8a4c80ab 0x147c34786bd0aa2 0x2ec013400d801a 0x9e006809d02be) (w 0x1a3c35e808b094d 0x15602a816e80b7 0x1d0a060c09f0181 0x1d14005802700aa))))))) (q (q (q (q (q (q (w 0x147c2b2805a804f 0x1c6c00680a5004e 0x9e116877e801b 0x363a285210019) (w 0xa0202ac443031d 0x1d2428f823b0b4e 0x149c00685230d82 0x148c006405b801a)) (q (w 0x1e3c100821c818f 0xbe43d089030202 0x4640e88069027a 0x32405d81f9018a) (w 0x8ec314860d0b2a 0x9ec0f187d10306 0x32628f85a70e4a 0x10ec137844b0031))) (q (q (w 0x17f44e3873f0e72 0x1c940c180c90c56 0x147c2d3815f0fa2 0x8ec12740198276) (w 0x1d2428f85a70032 0x2c02d80c7001a 0x293200cc0c70d82 0x9244e3828308aa)) (q (w 0x147c2d3872504f6 0x11043a486d50bc6 0x64005805b018e 0x3429380c70d82) (w 0x360e880c48017 0x2e063800b0e41 0x6600a87b90005 0xed40fb405b8016)))) (q (q (q (w 0x4641268386818f 0x32601b80ed0326 0x2c02d85270005 0x1344068828a8017) (w 0x89c10a80690a2a 0x16e05680d9044a 0x1cda068c5230025 0x2f42f240d385ca)) (q (w 0x57c06983b508aa 0xfbc1fa852d00da 0x1c4031894b05da 0x293402481cb05be) (w 0x110c035805b015a 0x106a036c0d10016 0x1b5403185e302a2 0x2934068806d0606))) (q (q (w 0x110c035805b015a 0xbb41ef406d8016 0x14413d81ef02ea 0x16c03687170e32) (w 0x80a028c00b0886 0x1bf202ac0550092 0x1540e7405b87f6 0x1b6005806b00a2)) (q (w 0x1c3439a82f50de1 0x29342918743076a 0x3a40b540bd80d6 0x1b0439f85e913ae) (w 0x2f437a871306ca 0x15431485d3149a 0xd940f840bd80d6 0x1c6437382bf0c1e))))) (q (q (q (q (w 0x2f435b87170e0a 0x1b431485d30c1a 0x1ac0288055149a 0x2fc00840518016) (w 0xa42008c0510016 0x64008844100a2 0x4429380288023 0x9c347400b8016)) (q (w 0x156c0c24011804a 0x663bd8545149a 0x2c29585bf0015 0x9e2da81848017) (w 0x293446f8a9d0ef9 0x1561df855280a3 0xdbc3f183651635 0x1dec2ea8a4d091e))) (q (q (w 0x442d3805480db 0xc5a02aca4d0a3e 0x15205ec0c504f6 0x1b202ac27b0116) (w 0x241434782bb08a2 0x1114464852508da 0x4640988069013a 0x2c07680bd011a)) (q (w 0x9400c868e80db 0x27422288c9055a 0x464098806d0a5a 0x2c05e80ed011a) (w 0x162c1838a988033 0x9409782bb075e 0xab423688a708de 0x46409889ad0496)))) (q (q (q (w 0x2c034808d0606 0x1dec2e2844501da 0x27c05e8019013a 0xa6408c4019817a) (w 0x64029406d84f2 0x25d200cc51f0b4e 0x27416683930326 0x2f655686c080a7)) (q (w 0x1c82062c2d30031 0x1a54068c713018e 0x462069c6a50e62 0x6422281d9011a) (w 0x27406280ed0016 0x1b416580c281b3 0x8ec200406d848e 0x293406386b681d3))) (q (q (w 0x62078c6b90d2e 0x6606c800b00da 0x312036c78b0979 0x78200cc019013e) (w 0x1ae435a86b70fc6 0x115c2928a4d150e 0x1a3c22288c9064a 0x6404e80a1014a)) (q (w 0x2a1c35e40c58016 0x232452680c50d2a 0x29404e84450016 0x28400c40c58032) (w 0x1c6c06e877c81b3 0xebc4a586eb0d1e 0x2ec03387a70752 0x36400c80a500be)))))) (q (q (q (q (q (w 0x29341dc869081bb 0x15142ee80d901ba 0x6405280c50ef6 0x16c35b40c5813a) (w 0x1df403f82ab0cd2 0x148c062405b949a 0x1fdc530836e81bb 0x1fc2ae855f0256)) (q (w 0x3c435a40f58b6a 0x29344eb80f50d7e 0x2ec06e852b0d2a 0x64052800b00a6) (w 0x364062809d088a 0xea4173804c80a7 0x17c05d806713ae 0x27400c80a50a56))) (q (q (w 0x37402980d9018a 0x34e0698748818b 0x293406980510d29 0x36402980dd018a) (w 0x6a028c019014a 0x6e0288019014a 0x16d43aa85e30169 0x293436086950e92)) (q (w 0x924050893d13ae 0x29400d852b0a46 0x2c02880190212 0x64084824880a7) (w 0x8ec3b940b580a2 0x4bc4eb86c1009a 0x65c1d484dd075e 0x29405a805f00ce)))) (q (q (q (w 0x14c04e80190212 0x14400d85230a56 0xcc526404d81b2 0x29400d8523009a) (w 0x19c1d640198032 0x64021401b80be 0x9ec0b740438a46 0x6409786c1155a)) (q (w 0xa4c35440198086 0x46413e82cf0566 0x7ac0a18267027e 0x20cc076826d064a) (w 0x62021c13503da 0x8140f140038006 0x22742338119045e 0x4d404e80ed088a))) (q (q (w 0x13600580190006 0xda412881d7163d 0x4d4026818103be 0x13600580190006) (w 0x71414a82770085 0x148c02681ed05de 0xe00580190006 0x1c341d780a9036d)) (q (w 0x66347871b0dd6 0x1a3c00c8a8100b5 0x7e43d3802313ae 0x46404681f50a52) (w 0xc04e8445040e 0x284011c0ed0016 0x6402d86948087 0x10c05d87a713ae))))) (q (q (q (q (w 0x14a405b80a50a42 0x66001800b0046 0x1a423080111499 0x2c06581af00c2) (w 0x3fc06140118032 0xb341be80238232 0x123c16385d68087 0xadc46a850d075e)) (q (w 0xcdc0dc8161096a 0xdf423f81c30576 0xaf413d826303ae 0x148415082a7042a) (w 0x146066851e809b 0x111412c82630185 0xc0218a4d009a 0x10e00880190016))) (q (q (w 0x562026c7cf055d 0x13435a83650152 0x293408d804d8d1e 0x265c4eb88950302) (w 0x7440348061004a 0xa9c10a85290f4e 0x2c0018521044a 0x14e02180110032)) (q (w 0x2c49382cd08bd 0x265c028405b888a 0x32c061868f03a2 0xc02d8a4d0a42) (w 0xa6402180530032 0xb0c08c40438032 0x9640114051857a 0x640058051088a)))) (q (q (q (w 0x2932011c0430022 0x46c4b783ad009a 0x944cb89d70302 0x1a403085290f4e) (w 0x894153821503a2 0x640018521050a 0x36a021c0230022 0x4640cf80251506)) (q (w 0x136347877b0a8a 0x111412c80230186 0x4402180190016 0x1a52008c0190532) (w 0x1943424019804e 0x6452689d70dfa 0x24f4526877b0a8a 0xc29080bb0142))) (q (q (w 0x6600880a50016 0x940d5896f0035 0x2943bd854501b6 0x1fdc16e86f68037) (w 0x1a3c313877d0036 0x14a44eb8285014a 0x275c30e401b8a42 0x294294877b0bba)) (q (w 0x6405080bb0036 0x4600185210022 0x6602381950aa5 0x4c400880550539) (w 0x6e00580ed0232 0x1fc37a89170c8d 0x1a3c3bd86bd0a8a 0x4400d816c8047)))))))) (q (q (q (q (q (q (q (w 0x6412480fc8037 0x4409881090a52 0x57200cc00b0006 0x29341678023032a) (w 0x65c4be85010752 0x424290805f00ce 0x4c4001837d016e 0x46400880190016)) (q (w 0x30200cc01b01da 0x1340b74023852e 0x2ec011810d0142 0x6400d80030a42) (w 0x2a0401940198022 0x841bd8a4d0d1e 0x4dc3d383290a42 0xc00c8173021e))) (q (q (w 0xc00c82610022 0x4600185270022 0x89410a81d5132d 0x148401b818104fe) (w 0x9340aa80c904b6 0x2c0018135070e 0x17c14740038022 0xe00580110006)) (q (w 0xa008c0630395 0xa40014019817e 0x30c13d80bc8037 0x384076812f04f2) (w 0x2c00c852700d6 0xb22010c01b0006 0xb3c15882f300da 0x11ec0c581ad0092)))) (q (q (q (w 0x3b408c81310226 0x148c29381c700d6 0x6c001800b0042 0x8c05f816c8047) (w 0x106a011c0210006 0x1ddc4a7856301de 0x443bd85e704f6 0x14ac0f3821109b2)) (q (w 0x1ac526810f03ca 0x8429185270046 0xc05f801b0006 0x7f40248a0a8023) (w 0x3840768019039a 0x4409a800300d6 0xc008802b0016 0xfc01c40038016))) (q (q (w 0x36a005c0030d1e 0x2a008c77f024e 0x8d410d400b8a42 0x2c3a2401983a6) (w 0x256200dc5230017 0x6410f80350366 0x1cc411d87d10022 0x1dec2a287490d4a)) (q (w 0x4609286290a82 0x1f444ac81b3043d 0x2a64374869b0032 0xd402086290a82) (w 0x6c00880028043 0x8e00d8739090e 0x9ec2a0800d0f41 0x1f9c09287770c52))))) (q (q (q (q (w 0xc011868b0d26 0xea006c01b0d82 0x61c0b4816304be 0x1cfc21d879508e6) (w 0x18ac2f986a50e62 0x18a42a0812509ee 0x5a40a08a5c8047 0x1f74363807b0292)) (q (w 0x17cc092845b0efe 0x16437940278c56 0x191415d80250082 0x1cf40bf8839004e) (w 0x8c39686a305d6 0x1ce4011c62b0be6 0x3436086950006 0x191a006c01b0016))) (q (q (w 0x9e012833d06ba 0x1b1c0a48163064d 0x149c006402b8fba 0xb5c090400b8016) (w 0x18ac2a181a2801b 0x740c480de8067 0x121c2938010803b 0x1b0434a87390006)) (q (w 0xbec18f84968023 0x19c1d483d30792 0x1df4038803f07a2 0x16d452680db004a) (w 0xc052877b0a8a 0x29422180db14ae 0x443bd85450016 0x1af4008868f0006)))) (q (q (q (w 0x9401940118022 0xe6290803e806f 0x295c00180110a46 0x148c3bd854501b6) (w 0x4400580a50006 0x116a008c011130a 0x1a840728839001a 0x36092862b0be6)) (q (w 0x4439c85270045 0xd439c800d0006 0x294546877d01b6 0x443bd85450016) (w 0x19ca011c6950006 0x1e441f283fb0176 0xcec19e80a105da 0x190402e873506ba))) (q (q (w 0x1e5201dc0a50dda 0x148c0064043830e 0x1d401280350076 0x1df452f8a8d01b6) (w 0x147c2b280a50b6a 0x36001877b0bba 0x66c484814b00e5 0x18a42f889b50012)) (q (w 0x165409280190086 0x3c09c40098a3e 0x2584015823b043e 0x160400c8009034a) (w 0x10c0b4851f0b2a 0x18a42f889b505ae 0x1a2434681250f2a 0x8c006868b0cf6)))))) (q (q (q (q (q (w 0x2600880030016 0x26004801b0d81 0x1c4526840d0de1 0x104012877d0b6a) (w 0x1c6a005c51f0aca 0x1c34541801701f2 0x28fc01c8002801b 0x16d418d400f8006)) (q (w 0x4628f85650efa 0x1bcc010819d0fa1 0x67410f40178082 0x3e291800e8037) (w 0x2582010c1c10005 0x5a409c80190e4e 0x1ec2ca81a7034a 0x147c2c081030efe))) (q (q (w 0x26418340198006 0x1d0a011c0030576 0x11bc1d783d50b16 0x1984011846b0756) (w 0x6408d82170de2 0x1d4038877b0b8a 0x147c2b280db014a 0x1dfc03f8a4d0042)) (q (w 0x66291873b088a 0x62011c1230349 0x148c3478009001e 0x103c055400f9292) (w 0xba420e814d0e1a 0x1c9c3a18661014e 0x40c52681bf014a 0x1d403f8023151a)))) (q (q (q (w 0x1bc42f1858100e2 0xc36a851f0efe 0x148c4c28009001e 0x665318a4c801f) (w 0xc4c28017001d 0x148c01f400f8a42 0x148400789850006 0xae2ca801a801f)) (q (w 0xe6416851f0146 0x252201dc42b0005 0xfe3a2800f801e 0x6940d3817d0039) (w 0x69c10c84cc803b 0x216c21c815f06c2 0x147c2c088fd094a 0x1992021c6290c1a))) (q (q (w 0x1c400180430156 0x8740e9843c8087 0x1d243d7818d0e4a 0x10c37a87310e26) (w 0x40c05281bb037a 0x160430680db0046 0x1d403d85450b4e 0x1dfc3bd851f0c52)) (q (w 0x6424384570006 0xfc00780090a4e 0x295a011c00f0d2a 0x5c00180230a4e) (w 0x3c34a80230006 0x2ac1bb885a8047 0x10e03a866500e2 0x2c416a833f0589))))) (q (q (q (q (w 0x278c3898ae9065a 0x171422b8043008f 0x160400181030ab6 0x2943bf807b0a3e) (w 0x10e3bd854501b6 0x2932024c073034d 0x1dec2a2855b0086 0xfc29380170dea)) (q (w 0x8c001800f0012 0x5c0078694802f 0x133410c801c802f 0x8444a843906c2) (w 0x1ec06d86a1149a 0x1604306807100fe 0x147c314877f0a8a 0x7624380030ef6))) (q (q (w 0x7422280210031 0x33c14680388033 0x9400480170006 0x2934006872a803b) (w 0x35c35082a3003a 0x115c001800b014a 0x5c00c8025064a 0xd94160400d8012)) (q (w 0x35c009870d0352 0x1114010800b149a 0x5c0018019001a 0x42c493400b8012) (w 0x1d403f8a4d059a 0x3c00b800b0efe 0x2c5c1d0400d8012 0xa8c00e82bb149a)))) (q (q (q (w 0x175405280d7004e 0x5c005877b0022 0xbc0128009001e 0x1c82006c003001a) (w 0x293403f81170166 0x111429381c10023 0x3c005852b0006 0x1a540048017001a)) (q (w 0x2600786c1001e 0x19d405281e90001 0x1bc438687af03b6 0x600980090006) (w 0x1c6c3a180c70e19 0x600087448017 0x10428f844f0855 0x4cc04a8118801b))) (q (q (w 0x8ac11880cb027e 0x6000868e801f 0x400181f30011 0x36c00f80308027) (w 0x1bfc39a885f05d2 0x1c9c52b86f10e36 0x1dec2a285c50d42 0x600980010006)) (q (w 0x295c3788b0f0dfd 0xc3bd851f0a8a 0x634780010026 0x2009c2330445) (w 0x4b402440178a4e 0x660de89590ade 0x137c1de81150995 0xba420e843d028e))))))) (q (q (q (q (q (q (w 0x1dec2f387210e92 0x744314860d05f2 0x6ec0de8103001e 0x342c08071014a) (w 0x115c28f842b151a 0xc29184870082 0x1c4c2108046803b 0x115c120804113c6)) (q (w 0x1dec2e285450a46 0x147c2c081030856 0x741cc80030082 0x1f41218018803f) (w 0x1cfc38189f3046e 0x40c39887210e92 0x7c020851f0b02 0x84c00e842b001a))) (q (q (w 0x42918457002e 0x429580030012 0x3600085230dea 0x4004852b02ad) (w 0xa006c00d002e 0x148c000401783e6 0x1d12000c00d0d2a 0x12c386400d8a4e)) (q (w 0x148400640198e36 0x10e40e8859a801b 0x7655e800f112a 0xf41f580770a59) (w 0x2a00fc00305fe 0x7c26385bf0d42 0x36c052801d149a 0x1dfc2a2860d00e2)))) (q (q (q (w 0x24006877b0c52 0x16fc00c400b8002 0x7c30684c70d42 0xd40498a4d0c52) (w 0xc94001800b004a 0x40048457001a 0xc0f4820c8017 0x151406d80a5003b)) (q (w 0x28400e401f8ef6 0x293429280188043 0x131c01a86a1064a 0xc01086290c1a) (w 0x115c22288c9003e 0x24000800b0e8a 0x16fc38d400b801a 0x24006800b0102))) (q (q (w 0x7a449e800e8017 0x148c39080af00e2 0x249c1d782cd0a56 0x8c40508270801f) (w 0xa240f480950456 0x1a94068401990ca 0x64263801f8e92 0x1514306800f149a)) (q (w 0x14ac291877b0c52 0xebc009858a801f 0x24842378749124e 0x4e00784450a46) (w 0x1834263801f0e05 0x8400cc52b0c52 0x2400785230026 0x3e000800b001a))))) (q (q (q (q (w 0x7a400188650361 0x6629180188027 0x151400580170026 0x4006800f0ef6) (w 0x3c00b40018012 0x8400c400f8012 0x240058001001e 0x82c3478001801a)) (q (w 0x57c01b40018002 0x1d8413d80c304e6 0x2e01480008013 0x3e077804f02f5) (w 0x1b42009c5270015 0x230407589d707ae 0x148c00bc77b0bce 0x66291872100de))) (q (q (w 0x23f420b83910369 0x5e291801704d6 0x24400b814505a1 0x13c07580190886) (w 0x24407387b9001e 0x9ec0348274802f 0x169c1fa829b09a2 0x27844a7851f0da2)) (q (w 0x3c009800b002e 0xad200cc0030002 0x278452680190a46 0x3c009800b002e) (w 0x196200cc0030002 0x6438f86b700f2 0x4c0078017149a 0x3e00580010006)))) (q (q (q (w 0x95200bc5230015 0x23c0cc889f0a46 0x400181e9047e 0x2ac2007c00f0016) (w 0x6604181e3129e 0x39c0df80450c8d 0x5c00980190012 0x2600780010006)) (q (w 0x24fa009c08f0001 0xa1c44e8033002a 0x32c0af80950232 0x7a40128045113e) (w 0x149c00980e7047e 0x7400580010006 0x405f8009001e 0x400b85668003))) (q (q (w 0x2621f82828003 0x2e000843f0521 0x36c03880a50411 0x4136800311a6) (w 0x413680030082 0x1ac2009c405001f 0x1bc200ac6530472 0x22a00bc9890076)) (q (w 0x7629180198002 0xec358801503b9 0x400e8a4d09d2 0x1d433240158006) (w 0xc215801f8d82 0x564c480150dea 0x1dec2a2800f1309 0x15140078695002a)))))) (q (q (q (q (q (w 0x22a007c0150ef6 0x1c3200ac0010a56 0x2b44cf40218a1e 0x1c9c35089d10042) (w 0x1bc435e871b0cc2 0x7fc00c8a4d13c2 0x12010c00f0006 0x49410d810501c6)) (q (w 0x91451981bb0e72 0x40018239111a 0x18a42f8851f0b2a 0x9e29380208047) (w 0x1992014c0010059 0x252c29180290046 0xa605688e08047 0x230407589c70551))) (q (q (w 0xa439086d50bc6 0x9c01180010a46 0x1ce2011c00f0042 0xe2410081070322) (w 0x11540dd86f5061e 0x1c844f7878f0b16 0x178c3a487771212 0xc31485f10daa)) (q (w 0x1d2406a86648053 0x27844a585230052 0x9c4a78023149a 0x8e29480218042) (w 0xc01080f30615 0x842958023001e 0x1484005881c8043 0x832011c0210017)))) (q (q (q (w 0x7b40078003017e 0x1d1401180010042 0x148c00080b8801f 0x1494007c021001e) (w 0x14ac00740218e8a 0x774347400f8042 0x253c0018a4d0d7a 0xc94136801d0a42)) (q (w 0x762918001001e 0x772010c43f11b5 0x198400180010472 0x64526868f0d7a) (w 0x4007832504da 0x18bc15c40238a4e 0x9b4001809f0352 0x1dfa013c001064a))) (q (q (w 0xc28f89090056 0x8c4a7801d0d82 0x4007832504da 0xc94136801d003e) (w 0x7434a8001001e 0x1ddc13d82c8803b 0xc94136894f0002 0x3c00e800d0002)) (q (w 0x760008176801f 0x5a004c0010011 0x774526401780fe 0x22c35e801f8aa2) (w 0x7fc00180010d1e 0x165a005c00b0047 0x40f6800f010a 0x2e011800b0a5a))))) (q (q (q (q (w 0x149c00540238a46 0x1fc21586f48053 0x8c0018009149a 0x9a004c0230d82) (w 0x421f80090e9a 0x41400240098016 0x49427d87a10892 0x6ec0de8739000b)) (q (w 0x18a43e887770a82 0x400187490476 0xa400480230d82 0x2e2004c0230d2a) (w 0x2c00480238a46 0x2e29480098002 0x1af2013c5250011 0x29342958021002e))) (q (q (w 0x9c0048001003a 0x3c1e7815a802f 0x1ed40df89f6803b 0x1dac39c812501d2) (w 0x3c04b807f01f6 0x293400381850006 0x40138017003a 0x1aca003c00b0012)) (q (w 0x5e40087b50476 0x1e0c53d87330c61 0x6fc00b401d8c76 0x2200bc01d005e) (w 0x3ec0074015802a 0x3dc07d8016803b 0xc00a8a4d00fe 0x1c088800b001e)))) (q (q (q (w 0x240c280090002 0x1c0138694800f 0x14ac009868e800f 0x7a003c009000e) (w 0x3400080030032 0x21c1bc88948013 0x148c00486bc8017 0x2a6400d87d08013)) (q (w 0x1504215877f0de6 0x29428d40158c52 0x34000801500ae 0xbc200bc0090006) (w 0x400b892702a6 0x540014017801e 0xdec09481fa8033 0x43228709013e))) (q (q (w 0x6c11d81dc8037 0x1dfc012802f0032 0xc00b8a4d00fe 0x24360800d0002) (w 0x1ec2e18046802f 0x1bd431585430206 0x151400a839902f2 0x115c00680030ef6)) (q (w 0x2c0038009002e 0x52003c001001e 0x1c526807f0022 0x1b04004800d0006) (w 0x1400140078012 0x6f439c85410002 0x1d243e887250376 0x2431486d50b42))))))))) (q (q (w 0x1b0400680070006 0x4c002c9890012 0x4011868e800f 0xc2a002c005000e) (w 0x7400240078a56 0x1c29480048013 0x4c00280030012 0x3bc00740059312)) (q (w 0xc0ff830b000a 0x3bc54d809a800f 0x149c4a5800f0006 0xe00280070a46) (w 0xc04480bf0411 0x78001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1306 18),(R Z2354 u62 62),Z3816⟩,⟨(R Z536 u9 9),(R u32 Z1503 32),Z2696,Z3969⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u69 69) u97 97),(R u128 Z3109 128),Z4122⟩,⟨(R u18 Z1082 18),(R u34 Z2122 34),Z3543,(R u18 Z1082 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1367 u31 31) u59 59),(R u63 Z2394 63),Z3875⟩,⟨(R u80 Z610 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2779 u56 56) u62 62),(R Z4009 u56 56)⟩,⟨Z926,(R u98 Z1948 98),(R u128 (R u127 Z3291 127) 128),(R Z4140 u62 62)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2196 u59 59),Z3614,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u32 Z1406 32),(R (R Z2537 u81 81) u97 97),Z3912⟩,⟨(R u73 Z657 73),Z1768,Z2920,(R Z4049 u62 62)⟩,⟨(R u18 Z972 18),Z2011,Z3333,(R Z4162 u56 56)⟩,⟨(R u32 Z1196 32),Z2240,Z3680,(R u32 Z1196 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1469 u31 31) u61 61),Z2630,(R Z3936 u56 56)⟩,⟨(R u80 Z751 80),(R u98 Z1827 98),Z2969,(R Z4101 u62 62)⟩,⟨Z1025,Z2064,Z3464,Z1025⟩,⟨(R u73 Z1264 73),(R Z2297 u61 61),Z3756,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2359,Z3833⟩,⟨Z544,(R u32 Z1514 32),(R (R Z2721 u55 55) u61 61),Z3973⟩,⟨(R u18 Z891 18),(R u34 Z1906 34),(R u128 Z3115 128),Z4127⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3560,(R u18 Z1094 18)⟩⟩,⟨⟨Z303,(R (R Z1389 u95 95) u123 123),(R u63 Z2401 63),Z3883⟩,⟨Z622,(R u34 Z1719 34),Z2787,Z4025⟩,⟨Z937,Z1965,(R u128 (R u127 Z3296 127) 128),(R Z4146 u56 56)⟩,⟨Z1156,(R (R Z2219 u111 111) u123 123),Z3620,Z1156⟩⟩,⟨⟨Z346,(R u32 Z1413 32),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z671,Z1778,(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨(R u18 Z983 18),Z2026,Z3341,(R Z4167 u62 62)⟩,⟨Z1212,Z2252,Z3689,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1478,(R Z2643 u119 119),Z3944⟩,⟨(R u80 Z804 80),(R u98 Z1837 98),Z2997,Z4106⟩,⟨Z1039,(R Z2088 u9 9),Z3489,Z1039⟩,⟨(R u73 Z1273 73),Z2307,Z3763,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u82 Z1332 82),Z2364,Z3854⟩,⟨(R u73 Z551 73),Z1534,Z2733,Z3978⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R u128 Z3215 128),Z4131⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3575,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R (R Z2458 u16 16) u64 64),Z3896⟩,⟨Z633,(R u98 Z1735 98),Z2802,Z4038⟩,⟨Z950,(R Z1984 u55 55),Z3318,(R Z4151 u62 62)⟩,⟨(R Z1178 u119 119),Z2224,Z3639,(R Z1178 u119 119)⟩⟩,⟨⟨Z353,Z1429,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨(R u80 Z713 80),(R (R Z1795 u67 67) u97 97),Z2947,Z4060⟩,⟨(R u82 Z999 82),Z2040,Z3437,(R u82 Z999 82)⟩,⟨Z1235,Z2257,Z3716,Z1235⟩⟩,⟨⟨Z512,(R (R Z1495 u95 95) u125 125),Z2655,Z3952⟩,⟨(R u80 Z810 80),Z1866,Z3016,(R Z4110 u56 56)⟩,⟨Z1053,Z2096,Z3496,Z1053⟩,⟨(R Z1283 u81 81),(R (R Z2326 u111 111) u125 125),Z3787,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1355,(R u63 Z2385 63),Z3863⟩,⟨(R Z588 u16 16),(R u32 Z1617 32),(R (R Z2748 u119 119) u125 125),Z3985⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1937 98),Z3222,Z4136⟩,⟨Z1129,Z2170,Z3591,Z1129⟩⟩,⟨⟨Z316,(R u32 Z1400 32),Z2488,Z3906⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2900 128),Z4042⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3324,(R Z4157 u62 62)⟩,⟨Z1182,Z2232,Z3651,Z1182⟩⟩,⟨⟨Z402,Z1452,(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R Z4064 u62 62)⟩,⟨(R u82 Z1010 82),Z2044,Z3456,(R u82 Z1010 82)⟩,⟨(R Z1256 u9 9),Z2275,Z3733,(R Z1256 u9 9)⟩⟩,⟨⟨Z522,(R (R Z1499 u95 95) u125 125),Z2679,(R Z3960 u62 62)⟩,⟨(R u80 Z818 80),Z1880,(R (R Z3092 u59 59) u64 64),Z4115⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2106 73),Z3521,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),Z2331,Z3800,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2356,Z3817⟩,⟨(R u73 Z539 73),Z1506,Z2697,Z3970⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u69 69) u97 97),(R u128 Z3110 128),(R Z4123 u62 62)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3546,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1370,(R u63 Z2396 63),Z3880⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),Z2781,Z4013⟩,⟨Z934,(R u98 Z1950 98),(R u128 (R u127 Z3292 127) 128),Z4142⟩,⟨(R (R Z1153 u31 31) u55 55),Z2205,Z3616,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z334,(R u32 Z1407 32),(R (R Z2538 u81 81) u97 97),(R Z3914 u56 56)⟩,⟨Z660,Z1769,Z2922,Z4053⟩,⟨(R u18 Z974 18),Z2013,Z3335,(R Z4163 u56 56)⟩,⟨(R u32 Z1199 32),Z2241,Z3684,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1470 u31 31) u61 61),Z2636,Z3938⟩,⟨(R u80 Z752 80),(R u98 Z1828 98),(R Z2990 u62 62),Z4103⟩,⟨Z1027,Z2067,Z3465,Z1027⟩,⟨(R u73 Z1267 73),(R Z2299 u61 61),Z3758,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),Z2361,Z3835⟩,⟨Z545,(R Z1525 u62 62),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u128 Z3116 128),Z4128⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3561,(R u82 Z1103 82)⟩⟩,⟨⟨Z305,(R (R Z1390 u95 95) u123 123),(R u63 Z2402 63),Z3884⟩,⟨Z626,(R u34 Z1720 34),Z2788,(R Z4030 u56 56)⟩,⟨Z940,(R Z1979 u55 55),(R u128 (R u127 Z3298 127) 128),Z4147⟩,⟨Z1167,(R (R Z2221 u111 111) u123 123),Z3632,Z1167⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1423,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨(R Z694 u16 16),Z1780,(R (R Z2935 u59 59) u61 61),Z4057⟩,⟨(R u18 Z985 18),Z2029,Z3357,(R u18 Z985 18)⟩,⟨Z1214,Z2253,Z3691,Z1214⟩⟩,⟨⟨(R u73 Z455 73),Z1481,(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨(R u80 Z805 80),(R u98 Z1839 98),Z2998,Z4107⟩,⟨Z1046,Z2091,Z3491,Z1046⟩,⟨Z1274,(R (R Z2323 u111 111) u125 125),Z3764,Z1274⟩⟩⟩,⟨⟨⟨Z185,Z1341,Z2365,Z3858⟩,⟨(R u73 Z554 73),Z1535,Z2736,Z3979⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),(R u128 Z3216 128),(R Z4132 u62 62)⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3578,(R u82 Z1113 82)⟩⟩,⟨⟨Z310,Z1394,(R (R Z2459 u16 16) u64 64),Z3897⟩,⟨Z634,(R u98 Z1736 98),Z2804,Z4039⟩,⟨Z952,Z1985,Z3319,(R Z4152 u62 62)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2228,Z3641,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z363,Z1430,(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z722,(R (R Z1796 u67 67) u97 97),Z2958,(R Z4061 u56 56)⟩,⟨(R u82 Z1000 82),Z2041,Z3445,(R u82 Z1000 82)⟩,⟨Z1239,Z2258,Z3719,Z1239⟩⟩,⟨⟨Z517,(R (R Z1496 u95 95) u125 125),Z2656,Z3955⟩,⟨(R u80 Z812 80),Z1867,Z3017,Z4112⟩,⟨Z1058,(R u73 Z2097 73),Z3498,Z1058⟩,⟨(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3789,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),(R u63 Z2388 63),Z3864⟩,⟨(R Z590 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3993⟩,⟨Z917,(R u98 Z1938 98),Z3223,(R Z4137 u56 56)⟩,⟨Z1132,(R Z2191 u59 59),Z3596,Z1132⟩⟩,⟨⟨Z317,(R u32 Z1401 32),Z2499,Z3908⟩,⟨(R u73 Z650 73),Z1746,(R u128 Z2903 128),Z4045⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3325,(R Z4158 u56 56)⟩,⟨(R u32 Z1184 32),Z2233,Z3661,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1453,(R (R Z2616 u55 55) u59 59),Z3932⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z4081⟩,⟨(R u82 Z1011 82),Z2046,Z3460,(R u82 Z1011 82)⟩,⟨(R Z1259 u9 9),Z2276,Z3735,(R Z1259 u9 9)⟩⟩,⟨⟨Z529,Z1500,Z2680,Z3961⟩,⟨(R u80 Z821 80),Z1881,(R (R Z3093 u59 59) u64 64),Z4116⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2109 73),Z3524,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1302 18),Z2333,Z3803,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1319 82),Z2357,Z3823⟩,⟨(R u73 Z541 73),Z1508,Z2699,Z3971⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u69 69) u97 97),Z3111,Z4124⟩,⟨(R u18 Z1088 18),(R u34 Z2128 34),Z3553,(R u18 Z1088 18)⟩⟩,⟨⟨Z300,Z1375,(R u63 Z2398 63),Z3881⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2782,(R Z4015 u62 62)⟩,⟨Z935,Z1958,(R u128 (R u127 Z3293 127) 128),Z4144⟩,⟨(R (R Z1154 u31 31) u55 55),Z2211,Z3618,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z335,(R u32 Z1411 32),(R (R Z2539 u81 81) u97 97),Z3916⟩,⟨(R u73 Z663 73),Z1770,Z2932,Z4054⟩,⟨(R u18 Z981 18),Z2016,Z3337,(R (R Z4164 u56 56) u62 62)⟩,⟨(R Z1205 u56 56),Z2242,Z3686,(R Z1205 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3939 u62 62)⟩,⟨(R u80 Z755 80),(R u98 Z1829 98),Z2992,Z4104⟩,⟨Z1032,Z2076,Z3467,Z1032⟩,⟨Z1268,(R Z2300 u61 61),Z3760,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2362,Z3837⟩,⟨Z548,Z1532,(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R Z3121 u123 123),(R Z4129 u56 56)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3572,(R u82 Z1107 82)⟩⟩,⟨⟨Z306,(R Z1391 u123 123),Z2435,Z3885⟩,⟨Z628,(R u34 Z1726 34),Z2795,(R Z4033 u62 62)⟩,⟨Z941,(R Z1982 u55 55),(R u128 (R Z3316 u96 96) 128),Z4149⟩,⟨(R Z1176 u95 95),(R (R Z2222 u111 111) u123 123),Z3633,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1424,(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨(R Z695 u16 16),Z1789,(R (R Z2938 u59 59) u61 61),Z4058⟩,⟨(R u82 Z997 82),(R Z2034 u56 56),Z3397,(R u82 Z997 82)⟩,⟨Z1215,Z2254,Z3703,Z1215⟩⟩,⟨⟨(R u73 Z491 73),Z1490,(R (R Z2646 u119 119) u123 123),Z3949⟩,⟨(R u80 Z807 80),Z1852,Z3001,Z4108⟩,⟨Z1048,Z2093,Z3493,Z1048⟩,⟨(R u73 Z1277 73),(R Z2324 u111 111),Z3773,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1344,Z2376,Z3860⟩,⟨Z557,Z1536,Z2745,(R Z3980 u62 62)⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R u128 Z3218 128),Z4134⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3579,(R u82 Z1115 82)⟩⟩,⟨⟨Z314,(R u32 Z1395 32),(R (R Z2460 u16 16) u64 64),Z3901⟩,⟨(R Z643 u9 9),(R u98 Z1737 98),Z2805,Z4040⟩,⟨Z961,Z1988,Z3321,(R Z4154 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2229,Z3642,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z377 u16 16),(R Z1446 u96 96),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z724,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z4062⟩,⟨(R u82 Z1007 82),Z2042,Z3451,(R u82 Z1007 82)⟩,⟨Z1242,Z2259,Z3722,Z1242⟩⟩,⟨⟨Z518,(R (R Z1497 u95 95) u125 125),(R Z2670 u56 56),(R Z3957 u56 56)⟩,⟨(R u80 Z814 80),Z1875,Z3071,(R Z4113 u62 62)⟩,⟨Z1064,Z2102,Z3500,Z1064⟩,⟨(R u18 Z1293 18),Z2329,Z3794,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),(R u63 Z2390 63),Z3866⟩,⟨(R u80 Z604 80),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2752 u119 119) u125 125),Z3999⟩,⟨Z922,(R u98 Z1942 98),(R Z3228 u125 125),Z4138⟩,⟨Z1135,(R Z2193 u59 59),Z3602,Z1135⟩⟩,⟨⟨Z318,Z1403,Z2511,Z3909⟩,⟨(R u73 Z651 73),Z1754,(R Z2908 u119 119),(R Z4046 u56 56)⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z3327,Z4160⟩,⟨(R u32 Z1187 32),Z2235,Z3668,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1455,(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1814 34),Z2965,(R Z4095 u56 56)⟩,⟨Z1021,Z2047,Z3462,Z1021⟩,⟨(R Z1260 u9 9),Z2283,Z3739,(R Z1260 u9 9)⟩⟩,⟨⟨Z530,(R u32 Z1501 32),Z2681,Z3964⟩,⟨(R (R u80 Z827 80) u96 96),Z1886,(R (R Z3094 u59 59) u64 64),Z4117⟩,⟨(R u18 Z1077 18),Z2117,Z3540,(R u18 Z1077 18)⟩,⟨(R u18 Z1303 18),Z2342,Z3806,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2358,Z3830⟩,⟨(R u73 Z542 73),(R u32 Z1512 32),Z2700,Z3972⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R u128 Z3114 128),Z4125⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),Z3559,(R u18 Z1089 18)⟩⟩,⟨⟨Z302,(R Z1388 u95 95),(R u63 Z2399 63),Z3882⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),Z2783,Z4024⟩,⟨Z936,Z1962,(R u128 (R u127 Z3295 127) 128),(R Z4145 u56 56)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3619,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u32 Z1412 32),(R u34 (R u18 Z2551 18) 34),(R Z3917 u62 62)⟩,⟨(R Z668 u69 69),Z1777,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨(R u18 Z982 18),Z2020,Z3339,(R Z4166 u62 62)⟩,⟨Z1211,Z2250,Z3688,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),Z2995,Z4105⟩,⟨Z1038,(R Z2086 u9 9),Z3488,Z1038⟩,⟨(R u73 Z1271 73),(R Z2302 u61 61),Z3762,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),Z2363,Z3848⟩,⟨(R u73 Z550 73),Z1533,(R (R Z2726 u55 55) u61 61),(R Z3977 u56 56)⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u128 Z3214 128),Z4130⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3574,(R u82 Z1108 82)⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),(R Z2457 u16 16),Z3886⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),Z2800,Z4034⟩,⟨Z948,(R Z1983 u55 55),Z3317,Z4150⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3635,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1428,(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨(R u80 Z709 80),(R (R Z1794 u67 67) u97 97),Z2946,Z4059⟩,⟨(R u82 Z998 82),Z2039,Z3427,(R u82 Z998 82)⟩,⟨Z1218,Z2256,Z3706,Z1218⟩⟩,⟨⟨(R Z511 u66 66),(R Z1494 u95 95),Z2647,Z3951⟩,⟨(R u80 Z808 80),Z1854,Z3015,Z4109⟩,⟨Z1051,(R u73 Z2094 73),Z3495,Z1051⟩,⟨(R u73 Z1280 73),(R (R Z2325 u111 111) u125 125),Z3786,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1349,Z2381,Z3861⟩,⟨Z565,(R Z1552 u96 96),(R (R Z2747 u119 119) u125 125),Z3983⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u128 Z3219 128),Z4135⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3589,(R u82 Z1120 82)⟩⟩,⟨⟨Z315,(R u32 Z1399 32),(R u128 (R u80 Z2480 80) 128),Z3902⟩,⟨(R u73 Z645 73),(R u98 Z1739 98),(R u128 Z2899 128),Z4041⟩,⟨(R (R Z964 u67 67) u81 81),Z1997,Z3323,Z4156⟩,⟨(R (R Z1181 u95 95) u119 119),Z2230,Z3644,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z378 u16 16),Z1447,Z2594,Z3930⟩,⟨Z735,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4063⟩,⟨(R u82 Z1009 82),Z2043,Z3452,(R u82 Z1009 82)⟩,⟨Z1248,Z2269,Z3724,Z1248⟩⟩,⟨⟨Z519,(R Z1498 u125 125),(R Z2673 u56 56),Z3959⟩,⟨(R u80 Z816 80),Z1877,Z3085,Z4114⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2103 73),Z3505,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),Z2330,Z3799,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),(R u63 Z2392 63),Z3868⟩,⟨Z607,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2753,Z4005⟩,⟨Z924,(R u98 Z1943 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4139⟩,⟨Z1141,(R Z2195 u59 59),Z3613,Z1141⟩⟩,⟨⟨Z319,Z1404,Z2525,Z3910⟩,⟨(R u73 Z656 73),Z1763,Z2912,Z4048⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3328,(R Z4161 u62 62)⟩,⟨(R u32 Z1190 32),Z2236,Z3670,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1464,(R (R Z2620 u55 55) u59 59),Z3935⟩,⟨(R Z750 u31 31),(R u98 Z1826 98),Z2968,Z4097⟩,⟨Z1023,Z2059,Z3463,Z1023⟩,⟨Z1262,Z2285,Z3745,Z1262⟩⟩,⟨⟨Z531,(R u32 Z1502 32),Z2682,Z3965⟩,⟨(R (R u80 Z829 80) u96 96),Z1892,(R (R Z3096 u59 59) u64 64),(R Z4120 u56 56)⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),Z3542,(R u18 Z1081 18)⟩,⟨(R u18 Z1305 18),Z2344,Z3810,(R u18 Z1305 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
