import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 30239992635415) (lf 63229100089443) (lf 3375473)) (node (lf 3691192343) (lf 1745097) (lf 132507057873069) (lf 128653330300956)) (node (lf 15100813465) (lf 7584096333) (lf 1711438235534524524) (lf 15369453626)) (node (lf 8633913991695816810658) (lf 1008925627905638600) (lf 3522871) (lf 128658296356966))) (node (node (lf 4765048839) (lf 12416639145) (lf 1892455) (lf 3473785)) (node (lf 963870386017198226) (lf 118211393151111) (lf 16175136944) (lf 15033720928)) (node (lf 1482925) (lf 8929206034056162730178) (lf 3187075) (lf 15704342595)) (node (lf 20267261990) (lf 120410617757850) (lf 3162443) (lf 20267261990))) (node (node (lf 11476885643) (lf 1532077) (lf 7047274537) (lf 3539327)) (node (lf 6107144219) (lf 113813212455051) (lf 8389566579) (lf 113261375242286)) (node (lf 127005338443943) (lf 16443482325) (lf 3424537) (lf 138552290541646)) (node (lf 1080961229026328744) (lf 139103322218715) (lf 3359067) (lf 1080961229026328744))) (node (node (lf 10134659219) (lf 1450145) (lf 130307900137643) (lf 128653061865496)) (node (lf 981886983818403978) (lf 15906480331) (lf 1892535) (lf 119858981978166)) (node (lf 1400875) (lf 1777753) (lf 3326247) (lf 138553095848026)) (node (lf 8929043885775664726162) (lf 794719) (lf 3359079) (lf 8929043885775664726162)))) (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 133606435250403) (lf 3482023)) (node (lf 47832447000599) (lf 1876181) (lf 139104396091565) (lf 11677319203)) (node (lf 417827) (lf 50033618231379) (lf 16980549869) (lf 133053390143546)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3473723) (lf 131957099724906))) (node (node (lf 11208417415) (lf 833265998702641304) (lf 1612345848116297798) (lf 3375485)) (node (lf 48932092846103) (lf 14564270279) (lf 64329148424243) (lf 15704342563)) (node (lf 1368103) (lf 6241820755) (lf 3293443) (lf 16241279043)) (node (lf 96218744414351) (lf 68725718605909) (lf 3490127) (lf 96218744414351))) (node (node (lf 113811198697611) (lf 16980074677) (lf 132506789404841) (lf 95667712540696)) (node (lf 3959644179) (lf 120410416439435) (lf 8389566517) (lf 11677769774)) (node (lf 8486285992611741450374) (lf 48934106587207) (lf 3359007) (lf 15369683030)) (node (lf 63225878454323) (lf 139103053766861) (lf 3490139) (lf 63225878454323))) (node (node (lf 14161240211) (lf 614467) (lf 1062978719843958954) (lf 10469269532)) (node (lf 10805813403) (lf 5302214727) (lf 8658002009) (lf 126456051843126)) (node (lf 32438747488267) (lf 53332287348761) (lf 3359023) (lf 128657893703776)) (node (lf 3557187605) (lf 6376054863) (lf 3506535) (lf 3557187605)))) (node (node (node (lf 1597579) (lf 1515577) (lf 827491) (lf 3473779)) (node (lf 5838659591) (lf 47834057990151) (lf 1974385) (lf 12482723875)) (node (lf 1466531) (lf 63227757748243) (lf 1056863) (lf 14362894422)) (node (lf 15906218155) (lf 121510733439179) (lf 3547567) (lf 138554572243056))) (node (node (lf 335897) (lf 172627285393434) (lf 15638257891) (lf 3473789)) (node (lf 7969822190145161576596) (lf 1663051) (lf 1666395090623021106) (lf 16241279011)) (node (lf 30239724199943) (lf 7852466261) (lf 3449251) (lf 117661569302606)) (node (lf 96218677297294) (lf 53332555767837) (lf 3293523) (lf 96218677297294))) (node (node (lf 1204243) (lf 2072757) (lf 1080992018976014504) (lf 13087473688)) (node (lf 6107389979) (lf 8634004080183119200394) (lf 134706483601589) (lf 131953073193006)) (node (lf 7046897705) (lf 12617996333166656897046) (lf 3490079) (lf 133055269191766)) (node (lf 63225878437907) (lf 123709890928797) (lf 3408225) (lf 63225878437907))) (node (node (lf 10182981059645553156114) (lf 1663171) (lf 68727060930667) (lf 102265050841116)) (node (lf 157236471218198) (lf 13893189774) (lf 1693423836420964440) (lf 138550679928886)) (node (lf 90068884532266470469812234) (lf 6510288921) (lf 3506479) (lf 15436914790)) (node (lf 1482931) (lf 6510321753) (lf 3309929) (lf 1482931)))) (node (node (node (lf 1105927) (lf 3825639449) (lf 1876195) (lf 3375481)) (node (lf 118207768879251) (lf 118211393167559) (lf 16175169768) (lf 14362001443)) (node (lf 1384611) (lf 133605361361107) (lf 8658067553) (lf 1876035)) (node (lf 1433647) (lf 990912328639266970) (lf 3342661) (lf 1433647))) (node (node (lf 5033517067) (lf 12550824091) (lf 15504007367) (lf 3408255)) (node (lf 1269787) (lf 99739700883462732043010058) (lf 16309313715) (lf 100067235512366)) (node (lf 88858040197222780681601030) (lf 14832804051) (lf 3383707) (lf 126457662455886)) (node (lf 132503030849705) (lf 68725718556701) (lf 3424599) (lf 132503030849705))) (node (node (lf 5570224147) (lf 16980025501) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 120409073868947) (lf 761933) (lf 1990887) (lf 12214362166)) (node (lf 12416589993) (lf 14564384979) (lf 3309861) (lf 126458467762266)) (node (lf 102816619585683) (lf 9298154428528259072156) (lf 3539297) (lf 102816619585683))) (node (node (lf 1237015) (lf 1646787) (lf 68727060930637) (lf 119857237147676)) (node (lf 157236471218198) (lf 7583948877) (lf 1693423835615526968) (lf 117660227125306)) (node (lf 129205167055019) (lf 123709622509721) (lf 3359031) (lf 16108003440)) (node (lf 2007221) (lf 123709823844512) (lf 3457387) (lf 2007221))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 5838675991) (lf 1876169) (lf 139104127639757) (lf 131951865233436)) (node (lf 123156108116120) (lf 925773) (lf 1711438235534524508) (lf 126456320278586)) (node (lf 8633859947400709554314) (lf 977398781112287384) (lf 3211577) (lf 131956831289446))) (node (node (lf 10134610055) (lf 12416639129) (lf 57731273482279) (lf 3539321)) (node (lf 963870386017198214) (lf 127007486173319) (lf 132506990739632) (lf 1876003)) (node (lf 1876141) (lf 8929188018558074372242) (lf 3195139) (lf 15705071722)) (node (lf 166029410254886) (lf 1810525) (lf 3342667) (lf 166029410254886))) (node (node (lf 13624369291) (lf 1532061) (lf 7584161833) (lf 85772107743256)) (node (lf 32437539397643) (lf 129207314784459) (lf 7852679253) (lf 117659421818926)) (node (lf 100617059360903) (lf 14832803989) (lf 3490073) (lf 119861129461846)) (node (lf 1466419) (lf 123709890977949) (lf 3391835) (lf 1466419))) (node (node (lf 12013707411) (lf 12416589985) (lf 129207851638955) (lf 131951596797976)) (node (lf 1286173) (lf 15906611405) (lf 1761463) (lf 123157516910646)) (node (lf 32438747504683) (lf 53332287348821) (lf 3162411) (lf 15033213024)) (node (lf 8929061900174174208146) (lf 6376087639) (lf 3408231) (lf 8929061900174174208146)))) (node (node (node (lf 1597575) (lf 12416639143) (lf 8634112179769926238370) (lf 3359091)) (node (lf 3691175955) (lf 1026937276964864194) (lf 8855504637150434525356) (lf 11678277678)) (node (lf 811043) (lf 63227757764691) (lf 16980549853) (lf 138550948364346)) (node (lf 7315234859) (lf 12765570287955625000986) (lf 3506491) (lf 133056611369066))) (node (node (lf 13355901063) (lf 1531963) (lf 1612345848116297766) (lf 3391869)) (node (lf 10330573028832560988180) (lf 15638012103) (lf 1666395641519816786) (lf 15704809578)) (node (lf 30239724216359) (lf 7852433491) (lf 3326211) (lf 16241942642)) (node (lf 96768768688294) (lf 51133398294557) (lf 3162451) (lf 96768768688294))) (node (node (lf 113811198697607) (lf 16980074669) (lf 132506789159081) (lf 100065759117336)) (node (lf 6107127827) (lf 129206509461643) (lf 112434676543674628493180980) (lf 15369355310)) (node (lf 8486322021408760414342) (lf 48934106587159) (lf 3408159) (lf 126458199326806)) (node (lf 32439284424723) (lf 121510733389981) (lf 3539291) (lf 32439284424723))) (node (node (lf 14161436819) (lf 680003) (lf 129758144315562) (lf 10940022812)) (node (lf 14832345237) (lf 1504253957890457670) (lf 7852597337) (lf 128655075131446)) (node (lf 58827831894059) (lf 5973401625) (lf 3408175) (lf 131956428636256)) (node (lf 7852171315) (lf 778327) (lf 3539303) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 3825655861) (lf 860261) (lf 3506547)) (node (lf 5838921751) (lf 12027664488512300269574) (lf 7584194665) (lf 12483584058)) (node (lf 1859747) (lf 102157552558725185994768402) (lf 25636634718) (lf 14631329882)) (node (lf 1450157) (lf 121510733373595) (lf 3178821) (lf 138554706460786))) (node (node (lf 145138219417606) (lf 172627285327898) (lf 15638257863) (lf 3539325)) (node (lf 972878684850667668) (lf 58829979623499) (lf 16443662563) (lf 16241680498)) (node (lf 56628540203047) (lf 7852499029) (lf 3482023) (lf 119860592590926)) (node (lf 11879702701) (lf 68725987057741) (lf 3342675) (lf 11879702701))) (node (node (lf 1812111379) (lf 1417373) (lf 1925227) (lf 113259898847256)) (node (lf 120407060603027) (lf 8634058123378647646346) (lf 139104664330421) (lf 133052584837166)) (node (lf 11879653543) (lf 12617996333166656798742) (lf 3522847) (lf 138552827412566)) (node (lf 92484965266054652776169490) (lf 139103322218701) (lf 3440993) (lf 92484965266054652776169490))) (node (node (lf 86321931657363) (lf 1728707) (lf 62129722712109) (lf 13087506460)) (node (lf 157236471218198) (lf 13893157006) (lf 1693423836420964408) (lf 12482797626)) (node (lf 102816082665643) (lf 123709622509781) (lf 3522863) (lf 15704342629)) (node (lf 12148170901) (lf 12987084341976450695256) (lf 3359083) (lf 12148170901)))) (node (node (node (lf 319495) (lf 3825541145) (lf 1908965) (lf 3408249)) (node (lf 118207768879239) (lf 127007486189767) (lf 132506990739632) (lf 14362632278)) (node (lf 1417385) (lf 133605361377491) (lf 1056881) (lf 1876163)) (node (lf 166029410254886) (lf 120960977617050) (lf 3162439) (lf 166029410254886))) (node (node (lf 10403045515) (lf 12550758555) (lf 1044962122311188646) (lf 3441023)) (node (lf 1946378259) (lf 99740291179273090748661770) (lf 16309182643) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 16443416787) (lf 3326217) (lf 128656685744206)) (node (lf 16174686383) (lf 68725718491165) (lf 3473751) (lf 16174686383))) (node (node (lf 3422773267) (lf 1135009372759752860) (lf 1630361895557480490) (lf 10201374744)) (node (lf 120409073868939) (lf 893005) (lf 1990871) (lf 13087719478)) (node (lf 15637815465) (lf 14564384967) (lf 3326245) (lf 128657491050586)) (node (lf 133603213598867) (lf 9298167940976408625308) (lf 3162467) (lf 133603213598867))) (node (node (lf 1677910035) (lf 1679555) (lf 68727060930605) (lf 123155772080156)) (node (lf 10805813401) (lf 7584096335) (lf 2072701) (lf 119859250413626)) (node (lf 129204361715851) (lf 119311441666201) (lf 3408183) (lf 16241279077)) (node (lf 1499191) (lf 15101296800) (lf 3506539) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 106994141352965631956762658) (lf 3441009)) (node (lf 30238247673863) (lf 1745101) (lf 130307900154029) (lf 133051376877596)) (node (lf 319523) (lf 925793) (lf 1711438235534458972) (lf 128655343566906)) (node (lf 8633913990596238000266) (lf 1794139) (lf 3391803) (lf 133056342933606))) (node (node (lf 11208351879) (lf 12416622745) (lf 57731273252903) (lf 3187075)) (node (lf 1253401) (lf 7896134315035445444742) (lf 1990771) (lf 15435874339)) (node (lf 1876149) (lf 8929206032956583854226) (lf 3227907) (lf 16107044931)) (node (lf 97318524510351) (lf 68725987057755) (lf 3440975) (lf 97318524510351))) (node (node (lf 13624500363) (lf 2072763) (lf 13282160193960349040680) (lf 10200834072)) (node (lf 50029725442059) (lf 120410282221707) (lf 7852679221) (lf 119858445107246)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 3391773) (lf 123159664394326)) (node (lf 32439284441139) (lf 139103053766869) (lf 3440987) (lf 32439284441139))) (node (node (lf 12013723795) (lf 12349472928) (lf 129758144512202) (lf 133051108442136)) (node (lf 51129237069845) (lf 1062970472097464460) (lf 133056343752886) (lf 12214640694)) (node (lf 58827026571307) (lf 5973401685) (lf 3244331) (lf 15369764960)) (node (lf 1482805) (lf 6376087631) (lf 3424615) (lf 1482805)))) (node (node (node (lf 1204363) (lf 12282290327) (lf 8929260084949279064226) (lf 3391859)) (node (lf 5838659603) (lf 1630279) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 1368227) (lf 63228026216531) (lf 16980484317) (lf 13826023502)) (node (lf 11879686315) (lf 12765570287955624935450) (lf 3522875) (lf 138554169589866))) (node (node (lf 13356032135) (lf 32439015923739) (lf 1612345848116068390) (lf 3416479)) (node (lf 828750302635278484) (lf 15638143177) (lf 1666395641519816754) (lf 16107044899)) (node (lf 56628003282983) (lf 5704933397) (lf 3350935) (lf 16912449603)) (node (lf 96768768688270) (lf 68725718605853) (lf 3195219) (lf 96768768688270))) (node (node (lf 95667109314694) (lf 16980074653) (lf 1080992019110461608) (lf 102264782405656)) (node (lf 3959644171) (lf 129207314768011) (lf 139104664576213) (lf 126455514972206)) (node (lf 1384489) (lf 48934106488855) (lf 3440927) (lf 128657222615126)) (node (lf 63225878470707) (lf 139103053766813) (lf 3318163) (lf 63225878470707))) (node (node (lf 7748434236364146507923) (lf 811075) (lf 129207784521898) (lf 95667980976156)) (node (lf 6375563287) (lf 113813078204559) (lf 7852466233) (lf 131953610063926)) (node (lf 58827026554891) (lf 6510288981) (lf 3440943) (lf 133055940280416)) (node (lf 7852204085) (lf 778319) (lf 3178857) (lf 7852204085)))) (node (node (node (lf 1597587) (lf 3825655849) (lf 893029) (lf 3309941)) (node (lf 84023517546404981246148614) (lf 12027736546106338197510) (lf 1657395039200706664) (lf 1597603)) (node (lf 434221) (lf 102158438020455122562727954) (lf 1056893) (lf 15033172035)) (node (lf 15906250925) (lf 120410684874907) (lf 3195205) (lf 15906250925))) (node (node (lf 2885902347) (lf 1414162721943142426) (lf 15638257831) (lf 3359103)) (node (lf 972878685320454294) (lf 58829979639883) (lf 16443662547) (lf 16912449571)) (node (lf 56628003266567) (lf 6241820693) (lf 3514795) (lf 123159127523406)) (node (lf 132503030849709) (lf 53332555702301) (lf 3359063) (lf 132503030849709))) (node (node (lf 1812127763) (lf 2072749) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 120407060603019) (lf 1679437) (lf 1103514964915290292) (lf 138550143057966)) (node (lf 12416524455) (lf 12617996332616565440534) (lf 3178789) (lf 123159932829786)) (node (lf 92487031319405306755432466) (lf 123709890863261) (lf 3490145) (lf 92487031319405306755432466))) (node (node (lf 117108525703317) (lf 1859779) (lf 68726792478797) (lf 113260167282716)) (node (lf 19193905178) (lf 113813011087502) (lf 1693423836420833336) (lf 13087752250)) (node (lf 129204361732267) (lf 119311441764505) (lf 3277107) (lf 15705350250)) (node (lf 1515701) (lf 123709890961569) (lf 3391851) (lf 1515701)))) (node (node (node (lf 581639) (lf 11511025036863824265240) (lf 1941733) (lf 3424633)) (node (lf 819738705199775878) (lf 113812943986823) (lf 132506990739632) (lf 14631067738)) (node (lf 1482921) (lf 120410953375891) (lf 1056865) (lf 15435874371)) (node (lf 166029410254886) (lf 120960977551514) (lf 3211591) (lf 166029410254886))) (node (node (lf 11476787339) (lf 102816283967642) (lf 1908841) (lf 3473791)) (node (lf 1946378251) (lf 120410416455883) (lf 1099011914909499570) (lf 11677491246)) (node (lf 100617059377319) (lf 14832836821) (lf 3178773) (lf 131955220676686)) (node (lf 16174686381) (lf 123709890978005) (lf 3490135) (lf 16174686381))) (node (node (lf 5570256915) (lf 1515697) (lf 130307900334283) (lf 15369175064)) (node (lf 837755303000948874) (lf 7315628109) (lf 1990839) (lf 113261912113206)) (node (lf 15637881001) (lf 14430134471) (lf 3211559) (lf 131956025983066)) (node (lf 6863008549520194945170) (lf 6510338139) (lf 3309923) (lf 6863008549520194945170))) (node (node (lf 30238247673875) (lf 1745091) (lf 139104396091627) (lf 15369207836)) (node (lf 123705863938201) (lf 794703) (lf 68727329366109) (lf 123157785346106)) (node (lf 129205167022219) (lf 123709622493337) (lf 3424567) (lf 16242221170)) (node (lf 31339772796951) (lf 15101264032) (lf 3539307) (lf 31339772796951))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 47830433718279) (lf 1876173) (lf 139104396091597) (lf 138548935098396)) (node (lf 352291) (lf 1728595) (lf 139104664527069) (lf 131953878499386)) (node (lf 8633913991695749628042) (lf 50033349713947) (lf 3440955) (lf 138553901154406))) (node (node (lf 13355835527) (lf 12416524441) (lf 56631493189671) (lf 3219847)) (node (lf 3825410071) (lf 8486466154191170060422) (lf 64329148555315) (lf 15436374118)) (node (lf 1026919682631073954) (lf 5973385299) (lf 3260675) (lf 16107724912)) (node (lf 97318524477583) (lf 53332555816989) (lf 3457359) (lf 97318524477583))) (node (node (lf 94568470126730) (lf 12550840477) (lf 132506789404873) (lf 10939990040)) (node (lf 50031738724379) (lf 129207314800843) (lf 8389566549) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3490077) (lf 14362124374)) (node (lf 63225610018867) (lf 121510733455517) (lf 3473755) (lf 63225610018867))) (node (node (lf 12013756563) (lf 581699) (lf 129758144512170) (lf 138548666662936)) (node (lf 156136825397274) (lf 1695823) (lf 8658002025) (lf 15369420854)) (node (lf 58827831877675) (lf 6510288983) (lf 3309867) (lf 126458870415456)) (node (lf 3825639475) (lf 778331) (lf 3457383) (lf 3825639475)))) (node (node (node (lf 1335435) (lf 828762948696850582) (lf 8929278099347788546210) (lf 3424627)) (node (lf 3691175943) (lf 56630687948871) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 1400995) (lf 50033618214931) (lf 139104597410012) (lf 14362001475)) (node (lf 1417387) (lf 12765570287405265141786) (lf 3350935) (lf 133057014022256))) (node (node (lf 204807) (lf 172627285393450) (lf 1612345298024710182) (lf 3441021)) (node (lf 972865490711134356) (lf 127557845983430) (lf 1666395641519685682) (lf 16107462768)) (node (lf 56628540153895) (lf 6241853525) (lf 3416479) (lf 16913031292)) (node (lf 96768768655502) (lf 68725987057749) (lf 3277139) (lf 96768768655502))) (node (node (lf 113259295359110) (lf 1482909) (lf 1049465172316979368) (lf 10201096216)) (node (lf 6107127819) (lf 8043708269824413548682) (lf 139104664576181) (lf 128654538260526)) (node (lf 3825541159) (lf 12617996333166656897094) (lf 3473695) (lf 131955757547606)) (node (lf 63225610002451) (lf 139103322218709) (lf 3375457) (lf 63225610002451))) (node (node (lf 1220629) (lf 1630403) (lf 1941613) (lf 100066027552796)) (node (lf 19193348118) (lf 13893189830) (lf 8657903705) (lf 133053121708086)) (node (lf 90067113590792198824411146) (lf 5973385241) (lf 3457327) (lf 138553498501216)) (node (lf 12416622771) (lf 1843297) (lf 3211625) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 3825655833) (lf 958565) (lf 3252619)) (node (lf 100615582834835) (lf 12027736550504384708614) (lf 132507057856689) (lf 13825761358)) (node (lf 10773348927599370633250) (lf 120410953392339) (lf 8658067569) (lf 15033983072)) (node (lf 1941677) (lf 120960977617098) (lf 3293509) (lf 1941677))) (node (node (lf 5033385995) (lf 12550824107) (lf 128108608413863) (lf 3383707)) (node (lf 972878685320454292) (lf 58829979607051) (lf 16309313747) (lf 16912769148)) (node (lf 56628540137479) (lf 14564368595) (lf 3547567) (lf 15369617486)) (node (lf 11879702697) (lf 68725987057693) (lf 3408215) (lf 11879702697))) (node (node (lf 3422740499) (lf 2072733) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 120409073885339) (lf 7315497035) (lf 1135041811574325428) (lf 102266795671606)) (node (lf 15637749927) (lf 119311441748167) (lf 3195173) (lf 15369715802)) (node (lf 133603213615283) (lf 139103322218653) (lf 3514795) (lf 133603213615283))) (node (node (lf 954862087519248530) (lf 1459221260487196738) (lf 68726792478765) (lf 117658213859356)) (node (lf 19193905174) (lf 6510207053) (lf 1693417238545760312) (lf 113262180548666)) (node (lf 102816082649227) (lf 123709622509769) (lf 3309875) (lf 16107044965)) (node (lf 1482901) (lf 15101296856) (lf 3441003) (lf 1482901)))) (node (node (node (lf 4764917767) (lf 12416639157) (lf 2007269) (lf 3449251)) (node (lf 963853893275631750) (lf 127008023109831) (lf 16175169712) (lf 15033172003)) (node (lf 1876137) (lf 133605361344659) (lf 3162371) (lf 15436636262)) (node (lf 20267261994) (lf 990912328639266970) (lf 3342663) (lf 20267261994))) (node (node (lf 13624270987) (lf 1532085) (lf 7584161895) (lf 3506559)) (node (lf 3959660571) (lf 129206509478091) (lf 2007157) (lf 13087653934)) (node (lf 96218610196615) (lf 16443449557) (lf 3211543) (lf 133054732320846)) (node (lf 16174686377) (lf 123709890977997) (lf 3539287) (lf 16174686377))) (node (node (lf 5570453523) (lf 1515681) (lf 130307900334251) (lf 126454038577176)) (node (lf 981886983818403986) (lf 14832738507) (lf 1892567) (lf 117659958689846)) (node (lf 1044936280432255142) (lf 972895731106496662) (lf 3260711) (lf 133055537627226)) (node (lf 8929061901273753084066) (lf 6510338135) (lf 3342691) (lf 8929061901273753084066))) (node (node (lf 1677910023) (lf 1679561) (lf 132507057873101) (lf 126454307012636)) (node (lf 15100813469) (lf 925775) (lf 14020102025498824900700) (lf 12483076154)) (node (lf 6862972516324592599178) (lf 123709622395033) (lf 3506487) (lf 16913309820)) (node (lf 31339772698647) (lf 1859683) (lf 3285391) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e56082810b0855 0x15223cbc6370bc1 0x187c2b645498c6e 0x1e6e01e82f08f33) (w 0x1323cec43f0ecd 0x187c30e479f807a 0x187430f86048f43 0x1e8e06886fc8c0b)) (q (w 0x15a21bdc37b0515 0x152430c47a58c6e 0x187c2e947a781ee 0x1eae21f84f08f53) (w 0x1eb63ac80d10e05 0x144a3d7c5490b9d 0x18d23d8c5390c6a 0x144c2e787b38c6e))) (q (q (w 0x1ede18287828f6b 0x10bc3dcc5330bcd 0x1ece3d986188f77 0x1efe3d587bd8a26) (w 0x11923e0c2c7072d 0xbba3e1c27104ea 0xa7c17747c5851a 0x1f2615082ee8f8f)) (q (w 0xbc23e5c6370c01 0xb241ce87cd8076 0x1f4629b85528f9f 0x6723e9c1790361) (w 0x9417947d58266 0x1f6631f85128faf 0x154c28985370c81 0x15bc304854e8fb7)))) (q (q (q (w 0x1f7e14682f28fbb 0x1f8637e83050e0d 0x3d23f1c1330341 0xf9c3aa47e581a2) (w 0x5ac0cf47e787c2 0x4440ed80168fd3 0xaac21b844e8fd7 0x17863e585e08fdb)) (q (w 0x1fbe27c86050929 0x1fc628a8471087e 0x12623f9c08101ed 0x4041fd47f588fa) (w 0x1fe611281268fef 0x17423fdc37f07f9 0x5a3fec62b0c5a 0x18a23ffc7110d36))) (q (q (w 0x175c2ea48018a72 0x200e30485a68bab 0x16a2402c1bf04c9 0x14c42be45a98bae) (w 0x34c06a8016900f 0x170631b85c09013 0x1612405c5350b15 0x203e2a5880d8c5a)) (q (w 0x5a405c80b0b91 0x18a234ec7130d3a 0x1cbc00b45c18b82 0x1c5c00b48118d6e) (w 0x1a4c00b48138d42 0x14b42cc46938dea 0x144a296c55b04ee 0xf4c1fd455b8c76))))) (q (q (q (q (w 0xdfc1be828b102b 0xf3c145481787fa 0x89c3fc481987a6 0xf2415e839c8ff3) (w 0xdd61ba837a9037 0x15ba1bdc3c107f5 0x15a40d0481d8a66 0x3406f481f8a72)) (q (w 0xfac3a940df81c2 0x20861f5873081c3 0x208e008801501b9 0xe5a410c3ed1041) (w 0x15fa412c27104e6 0x154410388278a6a 0x107420f850e9053 0x20b630f85b89057))) (q (q (w 0x20c61a9882f8a9a 0x1864419c6370b69 0x20de403854c906b 0x1a3e36d868f002d) (w 0x15bc41cc6090c79 0x20ee0d0856f8a26 0x6842b9c5370ae5 0x20fe1e4828a907b)) (q (w 0x210637183670dbd 0x1542421c62d0c55 0x6dc09348458a6a 0x1d2434d86c3047e) (w 0x49a423c1930df2 0x1dfc35b86d50366 0x212e41880f09093 0x15440d085350ae1)))) (q (q (q (w 0x21240db86d48a6b 0x1d2434d81269093 0x21362c982768d37 0x1ade3bf86b7024d) (w 0x15ea427c1790355 0x8241188851901a 0x2156204846690a7 0x16dc42bc62d0b85)) (q (w 0x216e41b80ee90b3 0xbca42ec29f05e5 0x1f44077485f8532 0x218e40c83fa90c3) (w 0x1b8a432c8030a9d 0x1ee42dd48678a3a 0x15f63cc857c8b77 0x3ac03b47998342))) (q (q (w 0x1b0a075c1f70686 0xfc026486987d6 0xa9a435c2f305de 0xfac3a4486d84de) (w 0x9c416f828a90df 0x3da438c3fb05de 0x21ce36188319062 0x1b02030c06101d5)) (q (w 0xf9c3a140eb87da 0xb241cb487587d6 0x21e61f5871090ef 0x21ee24f81910355) (w 0x5a43ec43f0859 0x5a43fc68b0d7e 0x1d1234bc70d0d2e 0x1d9a440c3eb07c2)))))) (q (q (q (q (q (w 0x10043b4488387c2 0x221e1f0876d110b 0x1d920f9c1f300ed 0xf84350488987c2) (w 0x223628e87669117 0x223e0d087dd01ed 0xafc0ba848508d1 0x526086814888d3)) (q (w 0x6ba242c1570941 0x19fa448c13d036e 0x18fa449c703017e 0x15462a8863f8bae) (w 0x1daa44ac7db01ed 0x128244bc51b0a3a 0x14cc3034899855a 0x181e1b386c28a67))) (q (q (w 0x19ec3b783ad0ea9 0x227631b85f29137 0xa8c179489f8c32 0x228e21e84a09143) (w 0x229608d81210451 0x183a453c30706bd 0x12b42c388a98c3e 0x1daa455c1cd0462)) (q (w 0x10f4456c79d0942 0x182c29c861909e6 0x1d9c2008511095a 0x22be3b784c10ed2) (w 0x4cc3b581bb0d8d 0x15ec27982030f3a 0x183429c852f0c32 0x144425688af0c16)))) (q (q (q (w 0x13043b487670802 0x1f2c2f948af8ede 0x1daa3e5c4950be7 0x22c623784710936) (w 0x14bc30d88ad09e5 0x57445885010c56 0x144412e81f50452 0x137c3b784c10ed2)) (q (w 0x138c26d876d0422 0x1fe212ec3eb0e8a 0x73437e825d0482 0x1d943508211115e) (w 0x1db427186e309be 0x9761f5874509b6 0x1e7422b889f09e5 0x182a3fcc51108e2))) (q (q (w 0x57425048ad8c6e 0x22c615082f2915f 0xbba2f9c5f308ad 0x1d62459c26f04e2) (w 0xd7a45ac6e10266 0xe8415e82ed06ea 0x18a245bc31d0132 0x217c14548b9913a)) (q (w 0x1834316857a90bf 0x73425682031177 0xbbc1ae83a0917b 0x2006400860a917f) (w 0x734460c4ad0a06 0xf8412e48c38a22 0x23160fa825a84bb 0x1d3a463c61909f1))))) (q (q (q (q (w 0x136c3c748c9860a 0x10cc22748cb8e9e 0x1232466c41b0556 0x136c3c248cf883a) (w 0x13643a848d189be 0x1232468c8d10e96 0x106c227849f04fe 0x210c30d48d38942)) (q (w 0x68c2be820291ab 0x15f62be81a291af 0x235e0e6816b11ad 0x8f40c1c18f0305) (w 0x8f401e818291b3 0x236e312851e8307 0x237608b80030aaa 0x13ca0b2c16502da))) (q (q (w 0x6fc30c815f087a 0x1fe42b4876b0a72 0x49c0a681650346 0x640128241047e) (w 0xec3f380d91026 0x71c37e84c10306 0x1db420088d7039e 0x1d8c35087650ede)) (q (w 0x108412e85110e2a 0xf840e181090332 0x9761f0876882db 0xdc427a416d82da) (w 0x5b426d88808ad3 0x1e663cc820282db 0x18a4281416d82da 0x81c2bc853911af)))) (q (q (q (w 0xe6c32c83a30102 0x1c5c28880d9116e 0x1cd426d876d0982 0x18322bcc31d07da) (w 0x22f437e48df8c5a 0x12c02488130af2 0x1db41f684c10e6a 0x221c1f0876f0d8e)) (q (w 0x22043f3888909b6 0x22ec102416d82da 0x127c3b54579895a 0x6940c787f9091a) (w 0x73437e823d02c2 0xaf404085790386 0x108445b83a10cb2 0x13043b487171112))) (q (q (w 0x204c18e876d0ede 0xfb439a80490096 0x136c44383e10d8e 0x5b409988810fce) (w 0x36445586fc8af3 0x204c2bc80b90ff3 0x130439a804b0092 0x1dbc363876d07da)) (q (w 0x1f9c26d888707c2 0x5b60b681331102 0x5b444084df1105 0x15e6260875282db) (w 0xf8437184e31101 0x11bc24c416d82da 0x12b445d82089157 0x183431685e29177))))))) (q (q (q (q (q (q (w 0x15c442280ee8bc7 0x5c00c81650346 0x73c0fe86fd01b2 0x1d8c38a869f039a) (w 0xec05c86a10e2e 0x23862b581a2917b 0x22c047852f02ca 0x22f425688bb0c1a)) (q (w 0x22ee3b187150d3e 0x1fe605c87f91025 0x12c36381331175 0x1cd4200803b0ff2) (w 0x15ac0d047f987da 0x1bf245dc60d0a5e 0x12b40e181cd0306 0x1a8436381331176))) (q (q (w 0x204a350c7690802 0x22dc350804b0092 0x1f9c1f687350ff2 0x85410982170cb2) (w 0x1b8c3b3876d0982 0x220427184df09b6 0x1c5c3b2876f0ed2 0x13743a8416d82da)) (q (w 0x136c37746a18dbe 0x5b2350c6a109c6 0x147c001416d87c2 0xb24178451f8a42) (w 0x1fe610b82068a43 0x6bc0d881b30309 0x22f60dd88c89177 0x23862c2852f11c1)))) (q (q (q (w 0x1282471c8430c05 0xb417948e58376 0x23a626084ae91cf 0x2386117813311c1) (w 0x1614475c62d0ad5 0x43408781b091db 0x47412d48bb9176 0x22e422d48ef8236)) (q (w 0x8f40b085031173 0x70c46048f18a22 0xe841d182b111e2 0xbca460c5110736) (w 0x22c439a48f186ba 0x36406d881307da 0x136c3b684c11182 0x23061f6873511e2))) (q (q (w 0x1bf40e680b90461 0x138c37184db0eda 0xe6c1d1850291e7 0x18a42c388f30a22) (w 0x182c30785390a62 0x230437e81cd095a 0x13041f6873511e2 0x1dbc3b486e30eda)) (q (w 0x221c3f384e302da 0x220426f888309b6 0x73411a416d87c2 0x14de29b858c8a63) (w 0x140a29cc6330a62 0x85c2b4458d8982 0x44c20c840c8ad3 0x183e40f86288c17))))) (q (q (q (q (w 0x11b240fc3b709fd 0x1402020c0410086 0xb1c17848c188de 0x136c260876c91e7) (w 0x1bf429c84fe91eb 0x204c1cb80d90746 0x2e428882a106ba 0x138c371876f11ea)) (q (w 0x11b40b080410eda 0x1cd4163846508de 0x136c30587e707da 0x220426f83e10e2e) (w 0x1cd416382ef02da 0x1f9c1f0816d07da 0x22fe16388be8a73 0x22fc47bc3ed0e69))) (q (q (w 0xf840b687e70a72 0x14e617f876a82db 0x23e601e803f08d9 0x1cf20b6c16d1101) (w 0x10fc46348fb860a 0x23f621f84f8918f 0x23da47fc47d08cd 0x1f9c16388f787c2)) (q (w 0x240e25f850e9203 0x1962482c47d0a1d 0xf84371490787c2 0x242e0e684b09213) (w 0x243626e84e10819 0x243e08982750819 0x1cd241fc3c5107d 0xc741d0491191f6)))) (q (q (q (w 0xf14145491381b2 0xd7414c8483072e 0x243c17a846504de 0x222447b84df09b6) (w 0x1f9c480816d1102 0x22043e488f6922b 0xf8440947c99202 0x246614c82ee922f)) (q (w 0xe5c1e2891b8516 0x1f2448b8015063a 0x11b4232803d0906 0x23dc26f84db121e) (w 0x1f9c48a88811112 0x5b23e4c16d1202 0x20241cd4901848a 0x216c1024809879a))) (q (q (w 0x243e10b808110b7 0x541ba809906bd 0x73405f890e922b 0x1b8c3b686fd0cf6) (w 0x2454483891d87c2 0x222415e82ed1202 0x202426d84e311ee 0x245c00a8881063a)) (q (w 0x20260b687e71116 0xe5c1e283c91235 0x245c00a831d1012 0x22243f3888102da) (w 0x7c40f0480991ee 0xe4c1e6891d11b2 0x222c3f387c902da 0x246e44084db09c6)))))) (q (q (q (q (q (w 0x1db437e81cd121d 0x136c27183e10dc6 0x246c1cd89010172 0xbbc15e8375120e) (w 0x12c444800b0542 0xd64404800711ee 0x18321bac7e71102 0x5ac25887d511d6)) (q (w 0x1db437e86c7039a 0x221c1f087690dc6 0x240623789028c1b 0x91430649038956) (w 0x8c1ba835f060e 0x5b440482a10096 0x136c27188f70f92 0xdd644084df1106))) (q (q (w 0x60c404c24903c1 0xfc1d083070c1a 0xdd4006803b0092 0x222c3f387c902da) (w 0x220c26d84e311ee 0x23620c1c88109be 0xbd416483951012 0x136c271835d063a)) (q (w 0x9c41e2885e86eb 0x206c1d0839b0c1b 0x217e1f086c69013 0x202406c88b1122d) (w 0x222c47b818306ea 0x1f2444087e71112 0x3641cd480982da 0xa2c48b83c5120f)))) (q (q (q (w 0xbcc15e82990542 0x1f9c440816d05e2 0x245e0c188f71112 0x202406d82c90741) (w 0x22043e4816d06ea 0x60c47b888b0fce 0xa6441f887686eb 0x4416482f506ba)) (q (w 0x9bc14c883e9013 0x183248dc2f5072e 0x22240c1891b057a 0x23dc3f3816d1102) (w 0x247630485f88c1b 0x14c422d85898b12 0xf843b686fd02d6 0xac4306839b0172))) (q (q (w 0x22243f3816d1236 0x137c441888711ee 0x138c484818309b6 0x217c3e4825d1102) (w 0x23dc0c188f106ea 0x7e4287425d9102 0x63c0c981ac86eb 0x220e0a981ac8c1b)) (q (w 0xa8445d81850296 0x222c30682f3122e 0x9c440484df09c6 0x23dc0c1825d11e2) (w 0x1f2444087e71112 0xd7448d425d82da 0x23dc0c1825d05ea 0x5b444087e71112))))) (q (q (q (q (w 0x60e0e6823082db 0x8ca12ec16b08b1 0x162622c835d8b12 0xe5a3e4c62d0be9) (w 0x7723f3c3c50632 0x202626e84bd03e2 0x8ba440c40108b5 0x111c24c48878a6e)) (q (w 0x17d647585f49113 0x1e3a445c45b033e 0x9cc1d048eb860a 0x18942d548f184e2) (w 0x222a47bc5930b57 0x15ac0cf488b8562 0x18942d0452f8a5e 0x9dc15c85930b43))) (q (q (w 0x245e26087409213 0x236248dc2c70741 0x57a46cc23d021e 0xdac27c491f8556) (w 0x23f628888fc9243 0xfda491c4710a09 0xce41fb4925866e 0xc6c1d04927866e)) (q (w 0x24a630f85e48637 0xa2a495c3bf07ed 0xcf4145492d877e 0x24c61df8396925f) (w 0x126424f815b089d 0xdcc1bb828a9267 0x161249bc35f126b 0xb7c1cd452f8a5e)))) (q (q (q (w 0xb7c1c889368b0b 0x24e61de892c926f 0xfda41ec83d0c45 0x240c22a493b926a) (w 0x18c448e84589207 0x24fe40e819e927b 0x20f6099883d11f9 0x191e3288647002d)) (q (w 0x164a4a0c1f504c9 0x236e13b800311b6 0x250e0e281cb11b9 0x142e28581f909ad) (w 0xff208cc119002d 0x9fc14289458706 0x14b62968116928f 0x8ca4a4c19304c9))) (q (q (w 0x25360b5894b8a5e 0xe5a4a7c33f0a1d 0xfa43614951866e 0x31c33b49538d82) (w 0x15f410449558e86 0xf8c362457d8266 0x247c15349578d86 0x102e20c840a923f)) (q (w 0x1b044acc2ff0da1 0x257616382ee92b7 0x1ebc1f9495f8d82 0xe824b0c3a301e6) (w 0x8e406e45858b0a 0x20c079496380ce 0x18b42a5496587d6 0x144c3d984f492cf)))))))) (q (q (q (q (q (q (q (w 0xfca4b5c4c112d3 0x215c31c47b58f6a 0x25be289838912db 0x103626d84df0819) (w 0x25944b8c80f0465 0x10c1684973817e 0x3da4bac39b072e 0x12324bbc205106e)) (q (w 0x118c11e448d85c6 0x25e60df849a88c7 0x3ca4bdc47108a9 0x259c2e1497d81a2) (w 0x3441c6897d12cf 0x16442a980f892ff 0x236a2a9c3e70c82 0xa2a184c30f0612))) (q (q (w 0xe324c0c37f06fa 0x12324c1c2b50182 0x26162508499032a 0x171a4c3c6010929) (w 0x116c1c485f90c12 0x2fc07945f9856a 0x262e0e3852c9313 0x21aa441c8830361)) (q (w 0x1f324c6c2f3004a 0x154407a40438086 0x175c30945518a26 0x16f24c7c5c90956) (w 0x26461028827904e 0x16e430f85a505d5 0x1d603a866c8b4b 0x8124c9c2fd0d8d)))) (q (q (q (w 0x26560798837906e 0x1b524cbc47d0da9 0x265c3684999874a 0xfca4cbc51b0a2a) (w 0x3da3d4c5b90f52 0x1b424cdc351105e 0x267636a847d05f6 0x212a4cfc7db01e5)) (q (w 0x166413b49a18126 0x1ed41d2899c9347 0x11f44cc83f2933b 0xbec31b86d10b9e) (w 0xbf436049998b6a 0x269e0a98148934b 0xd4c289863f0b79 0x18b42e883f28c7f))) (q (q (w 0xe9427f85d18c56 0x26ae31c85129353 0x19b24d6c3b70f69 0xe941d386d5049a) (w 0x264e4c986c0849b 0x12fc26689a90da9 0x26be1d287b49353 0x18ae315862d0c71)) (q (w 0x26ce27f89b18a26 0x179a4dac3f70d8d 0x10a42f3c5131072 0x205a41cc6d1087e) (w 0xa9c17749b78202 0x1b424dcc6bf09b6 0x175c2de49bb860a 0x26fe049863e937b))))) (q (q (q (q (w 0x18ae289862b0a09 0x181c4cec3e51339 0xeb403a83449383 0xdf41fe40758746) (w 0x271614789be9387 0x136c36189c787ca 0x1b3436289b90d82 0x19024e4c4dd0d72)) (q (w 0x144c11a89cb8a6e 0x3042a98512939b 0xf4433683e50126 0x27241b0855387ee) (w 0x270436384dd0d72 0x26e436084db0d86 0x24c4b049b98d8a 0x1b0c26e86b90c0e))) (q (q (w 0xef4363885f09b6 0x26e41d083970172 0x258623789a890bf 0x18f430485a705d5) (w 0x1b144b089b48b4f 0xd0419f84db12ae 0x192408083f88c13 0x1824303836b0d8e)) (q (w 0x136c361833f0682 0x258617d86c08c13 0x26a621f87b1130d 0x26bc36a847d0da2) (w 0x1b1436386cd08de 0x16024dcc4db12ae 0x81432085818b22 0x271436045918a26)))) (q (q (q (w 0x85c2c849c18596 0xe8c28249c58112 0x2714324837d068a 0x18a44e0801700c6) (w 0x1a2c28986350c6e 0x136c36186b90d7e 0x1b3426e84bd0386 0x19241be83f6868b)) (q (w 0x1b5440c86b9138a 0x11bc36589b9068a 0x255c35f86c309ba 0x182425e81c309b6) (w 0x19b21a2c85f08ba 0xe8c1e8838d0182 0x18e431685c307ee 0x181c36382b10a26))) (q (q (w 0x1b144ab834506c2 0x18aa1a2c4db10be 0x181c4da49b98746 0x26e44df89c186c2) (w 0x12f24dcc9530d86 0xf14266839b00ce 0x5c14789b90daa 0xd1416382cd0d82)) (q (w 0x137426d86b90d86 0x1afc345885f08ba 0xfda1a2c6cd08de 0x9c17743c5867e) (w 0xbf44da485f85e2 0x18241cb82c70d82 0x1b02304c33f0682 0x136c303885f133a)))))) (q (q (q (q (q (w 0x267636286c7068a 0x936345824d1011 0x6fc250815d04c9 0x117412687b48d17) (w 0x1c3638607133a 0x255c36283450c12 0x271c360424d89b6 0x137435c86cd10be)) (q (w 0x136c36283450d86 0x217c2a986c09013 0x137435c880906c2 0x136c36283450d86) (w 0x4043454345849a 0x202608083fc8aa7 0x26764e2864906fa 0x136c36184dd0d72))) (q (q (w 0x187c2e249b98386 0x255c4dc49c78c3a 0x202432449b989b6 0x12f24e4c36106d6) (w 0x9341a2845d1372 0x5b4315424d8c12 0x1f9c1d183bd0daa 0xd16126846f072e)) (q (w 0x144a304c36107ed 0x254c2d3c28f0b4e 0xd1415882c70d82 0x1b3426d86c3049a) (w 0xa9a126c99709b2 0x261a153c2ef10be 0x18244df4345887e 0x1b0414782fb0d8e)))) (q (q (q (w 0x1ae43618957054e 0x1b3426e84db072e 0x1b4428b82e305c2 0xa2c24186d508fe) (w 0x136436586bf049a 0x1b4418286c6849b 0xa3c4cc834e8c57 0x24c07947e78d82)) (q (w 0x266617183f6930f 0x9dc2ed86250b25 0x10a42c9c4c7080e 0x175c30c85e90f56) (w 0xd3c2da85bd0c6e 0x10a22dac28f087e 0xbe42da45bd887e 0x176e41683508b6b))) (q (q (w 0x27042da45e98ba6 0xa9c36a86c112a6 0x1af4170848305c6 0x114c35f86c90d12) (w 0x1b444cb86c30d9a 0x85c08086488b6b 0x26ec4da49b98d72 0x16d414583370672)) (q (w 0xc1c25286bf0d96 0x16d626d84d9049a 0x27061c482b1054d 0x17162dc861f0b8a) (w 0x17144e7c09306a1 0xe9436186b90d7e 0x1b0c36686070fce 0x1b144ab89b5132e))))) (q (q (q (q (w 0xa2c18c83370672 0x16d423e847f0daa 0xc1c26c84dd09b6 0x93635f86cb049a) (w 0x1afc2dac2bf054d 0x16d414545c592c2 0x1f9e16189308b6b 0xe322e2c5c50da1)) (q (w 0x165c13b493181a2 0x25861f385128b2f 0x85c4b087b309f1 0x18f631e85128f67) (w 0x172247bc8f704ed 0x36c1d045c98bae 0x272e4e58512936b 0x1b424e8c0930409))) (q (q (w 0x20e436649d38f7e 0x274e4e986cc9073 0xb3a4eac9330da1 0x275e2338465008a) (w 0x174e1d285d307e5 0x1b1a4e5c9cb0461 0x255c1ef87c1077a 0xf3c28749d98d86)) (q (w 0x277604986b893b7 0x16662cc847904ed 0x20e24efc36107f9 0x1afc1c289d707fe) (w 0x1b34360828f050a 0x2e414789a093c3 0x1b141de839b0c12 0x93426e86b913c2)))) (q (q (q (w 0x1b3426d86c30d82 0x278612686cb1266 0xe3429480cf0005 0x177403a82b10b9a) (w 0xc3c09b864908ca 0xd841b583ff080e 0x26fc41c8355085a 0x114c36486890d7a)) (q (w 0x24c36686d1087e 0x16e431c862d0b86 0x258431d861f0bca 0x192403a89c0861f) (w 0x1afc1b0836b0692 0x26e44e140758d86 0x1d43d984f90c92 0x18b430c85c3061e))) (q (q (w 0x258431a86390c6e 0x1b4421f86c30d72 0x25b41c540758d9a 0xcf41fe430f8a26) (w 0x129403a45b987f6 0x276c36a84db09ba 0x1f0203ac9e1049a 0x24cc03a45c3877a)) (q (w 0x1b2c4f085c30d8a 0x1b2c499862b049a 0x164c41c4075849a 0x1b2434486bd13a6) (w 0x143a2c9c6cd051e 0x27242c945c39032 0x24cc36082d508a6 0x12942da85c30daa))))))) (q (q (q (q (q (q (w 0xa2c26d86c3049a 0x179636586bf00ea 0x179436389330b89 0x1afc36580750516) (w 0x16d203ac4db049a 0x1afc365895313b2 0x1b444e487be8b8b 0x1d425f86c30d9a)) (q (w 0x1b2c49984db0b8a 0x174c36a45e5849a 0xb1c14586c5099a 0x187c17d86c1057e) (w 0x1afc36587ab0c3a 0x1b1c30389d5097e 0x1d425984650bca 0x1714366824d0d96))) (q (q (w 0x146c4ea407589b6 0x136412686cb00ea 0x12ce06080f480eb 0x7ca2e2c2750c15) (w 0x44c20541f380c6 0x78e08881e28817 0x13520a3c10d028d 0x44c20744d5883e)) (q (w 0xa9613782a4881f 0xc920f0c11103c1 0x43c0bf432584e6 0x606087818082ff) (w 0xb3a0c2c10f0309 0x9cc19042cf84e2 0xc8e13983228643 0x1fb20a5c10d0295)))) (q (q (q (w 0x4440ef45d38836 0x77608881dc83bf 0x61a26bc41f09ad 0x9c41694187821e) (w 0x122e20e848a85a7 0x1132168c27105a1 0x106c228444d8836 0x123e20e848e88a3)) (q (w 0x2432227c41b089d 0xd0428545e58226 0x1036089840c8a17 0x1112305c51b0f55) (w 0x105c26544458826 0xa5e13382968997 0xae215dc2690575 0x41c0b842b984d2))) (q (q (w 0x75608481d482e3 0x4e20e9c10903a5 0x9ac18a4139820a 0xc4e1358312862b) (w 0x4ea0b7c10702dd 0x99c14a413b820a 0xa4e1338292852b 0x100a202c10b0809)) (q (w 0x42c20344038216 0xf861f087f2880f 0x25f22b4c51d0ad1 0x9bc48f461d87ce) (w 0x59608381648c6b 0x24da31bc8f1116d 0xf744d7463984e2 0xc2613583088c77))))) (q (q (q (q (w 0x21ca3d5c27f10e1 0x14a400147b390d2 0x14ae29580028a53 0xa291c5230005) (w 0x149c00145258a4a 0x149e2aa81168007 0x45a2aac557022d 0x165413b41178ab2)) (q (w 0x144e320851284ef 0x15022a2c62d0a89 0x175c2a145418c3e 0x151e2eb85468a87) (w 0x158a2abc6250b35 0x189c2d645598c4a 0x148e31385228ac7 0x9da2aac6270aa9))) (q (q (w 0x185c29242778c4e 0x157e2ff855e8a4b 0x16c2001c5ff0005 0x173429445958b9a) (w 0x165e2e685968a53 0x158229dc58f0a75 0x163c29545618b1e 0x43608680168a57)) (q (w 0x5a089c113002d 0x44400b410f821e 0x163e35380168223 0x5a2cdc6b3002d) (w 0x19ac00b45ad8d5e 0x5e35580168b63 0x49a004c009024d 0x4c093400f801e)))) (q (q (q (w 0x49e34a81268027 0x100a202c26d0809 0x9b4203440384da 0x10162088404880f) (w 0x101a201c4110805 0x9d420544078822 0x103e20c840e8b9b 0x17922e9c1570ba5)) (q (w 0x107c28545d784ea 0x103613a840c8a17 0x49a089c2750225 0x1c7c2c741278e36) (w 0x166e395859a8b1f 0x16c22d6c7270b59 0x1c8c00b45b18ce6 0x17961f58986802f))) (q (q (w 0x18ea2ffc3e712fd 0xfac4df46178a32 0x189614387aa8c3f 0xa2a2ddc5bb0851) (w 0x1d436586bf124e 0x24cc30485928c4f 0x254c360851505be 0x1b0c2da84650daa)) (q (w 0x12d426d84b70b86 0x1afc313828505aa 0x93422984a50d96 0x8c203ac4d900ea) (w 0x113c250424d901a 0x164e46781950236 0x31c11845c39266 0x18b629984948c4f)))))) (q (q (q (q (q (w 0x18ee00780090221 0xfea320c0d112c9 0x205436a466b8746 0x1a9e15a896e8d2b) (w 0x14b2355c08112ed 0x16542bb46af8882 0x3403488d88aef 0x1ace3d888d68b2b)) (q (w 0x1c6e27a883506a1 0x1eae35c89b90126 0xa9a3f6c08301ed 0x70c4ce47f3857a) (w 0x102c19c8341097a 0xa2c36184dd0d72 0x136c4ab86bf0d96 0x70c4e2434180ea))) (q (q (w 0xcdc1be84bd0c92 0x102c1a083c507ee 0xa2c36184dd0d72 0x136c4ab86bf0d96) (w 0x9342a5434180ea 0x12f44b281c3049b 0xfdc08083370c92 0x1aec33680c70b72)) (q (w 0x2064266824504ae 0x1b141a085150daa 0x136c36180750816 0xd0635f86cb0516) (w 0x8142bf884512c9 0x192425e80890386 0xfdc4dc837d067e 0x136c361840b0b72)))) (q (q (q (w 0xc641cd80b900ea 0x1afc365828b077a 0xd0626e86b90682 0xa9c36082b50b4d) (w 0x1b0c36686bf05be 0x1b1426d89570682 0x179203ac0750d9e 0xe0c07e866d0182)) (q (w 0x144c3e883fb07ee 0x1b0c26e86b900ea 0x136c4ab8341050a 0x121c49940758d8a) (w 0x146c36a86d1078b 0x169e1a086cb0a2a 0xd8414780930f65 0xefc3f983f70d82))) (q (q (w 0x1b0c1a085a700ea 0x1afc26e84db0d72 0x219407a40758d9a 0x3fc33680c105d6) (w 0x169e01f82d28683 0x233a3d9c2f305de 0x205624c84a1032a 0x1b444bd891d0c79)) (q (w 0x23429548358d9e 0x21ce07b88658122 0x225245bc3ad1305 0x238c28048d78106) (w 0x4c004887e91b3 0x85c4b448e3801e 0x247e0608964921b 0x40407f86490cda))))) (q (q (q (q (w 0x15341b585da924f 0x24de183839a8bb7 0x136403a49538172 0xe2c4e3860a80eb) (w 0x267a4b0c30d06d6 0x1b0c27186b90102 0x1924060896112db 0x1b54260866d0202)) (q (w 0xe8c36885b907ce 0x1b4c1de86c507a2 0x1b2c14583cf00ea 0xe2a4b0c6cd0d7e) (w 0x21641a845c18b82 0x25f61b580830716 0x11bc4d9497f861a 0x13041d18933130f))) (q (q (w 0xf3c36a80750da6 0x258435f86cb0516 0xa2c1de86c507ce 0x1eaa4b0c6bf0d96) (w 0xc34080864906d6 0x137c27085b90d86 0x1b5426083bd0d8a 0xa2c03a86d3079e)) (q (w 0x1eae4b086bf0d96 0x1c6a4abc4df12ad 0x255c3d5471b8112 0x1b2c14583bd12c2) (w 0x3044be47ab8d7e 0x140a4abc1010c92 0x258606385c18b82 0xfc002886d05e5)))) (q (q (q (w 0x12a41c5497d85a6 0x127a4cec5030c4e 0x1eac1fb49af8902 0x3c641780f0937f) (w 0x26524e0c46f08c9 0x6442474995839a 0x271e232846d1387 0xc3449380830bb5)) (q (w 0x25b42edc1010c92 0x40433686490182 0x94086496d81fe 0x1c6e10b871a9393) (w 0x1afc36585b90515 0x275603a86d312da 0x27661b580831335 0x15424edc8df0955))) (q (q (w 0xb1c1ce49e18182 0x182c44f897a93c7 0x212a44fc4c10802 0x217c43f484b851e) (w 0x13d21cac3950086 0x1ae44dc82050952 0x1b3440387a109c2 0x259442589d90a9a)) (q (w 0x404324836b0106 0x4044ec864893cb 0x27a627086b893cf 0x243626089d3121a) (w 0x2e428987d112c9 0x27941fd49eb8736 0x27961cd86c10172 0xdf436189eb0c91))))))))) (q (q (q (q (q (q (q (q (w 0x1b144df8373066e 0x1afc365828b13aa 0x26c43f49bf8f56 0xdcc43449d5922a) (w 0x1b2c14589bf07ee 0x25823d5c7ab0d7e 0x11e42964961875a 0x64c0e0447988f6)) (q (w 0xac41cb447b84ca 0x271e16389c6937f 0x26761d680c71339 0x1b5406084c10b81) (w 0xe8c1ea88190cda 0xc343d586cb0d7e 0xe2a2e0c0750da6 0x13524f6c0c1075a))) (q (q (w 0x3fc33649ef83f2 0x1b141fe89f193c2 0x263e4c7838893e7 0x227a2e0c5c10d85) (w 0x119436886cf056a 0x137c20686cd1266 0x1b2c17182df0b82 0xfec3d580750da6)) (q (w 0x1b043d5869506c2 0x143a2e0c9f30d8a 0x1b2c471469593de 0x27be0a8844491c7) (w 0x253a4fac52b0b3d 0x27de34a894f867a 0x24ca4fcc47109fd 0x10f445549fb89be)))) (q (q (q (w 0x27f615584989157 0x11924ffc29105d5 0x7b42654a018812 0xb42501c4f109f2) (w 0x27bc27a4a0585c2 0x7f40e949ef89e2 0x9dc2f789ee940f 0x12bc0fe89e88bdf)) (q (w 0x12ac02f831283fb 0x7f41a849e9895a 0x17462e8850283fb 0x5fa47bc8f713d1) (w 0x28261cd823b031e 0x20fc4fe89d506bd 0x275636586bf1412 0x275418b83910d29))) (q (q (w 0x119423382c3059a 0x275623e84df0b8a 0xe724fcc4c113f1 0x3da504c0db059a) (w 0x17a41f94a0b8126 0x28361db83f28bd3 0x782507c0d70cda 0x284e11e8a1183e2)) (q (w 0x21fa50ac2ad0fe9 0xc8a04dc09b0132 0x1f9c43fc39d00d2 0xb0e14283bf0586) (w 0xbf436389e50d85 0xe8c35949e585ce 0xfea50cc4c1142f 0xbf436386c313ce))))) (q (q (q (q (w 0x28644f2c9e5060e 0x140a50cc6d50da6 0x3fc1fd4a1b9086 0x287e1568814943b) (w 0x20e6366828f1071 0xe0a510c4dd0d71 0x27943694a238202 0x28962ed83fa93cb)) (q (w 0x1b1450b82fd0d8e 0x1b4c26086c31432 0x22431f4a178daa 0x137436686b9051e) (w 0xa3c1a7463f89b2 0xdfc31f86489433 0x187a31fc07506c2 0xff4080864906d6))) (q (q (w 0x1364366828f0c7e 0x1b1c36184dd0d72 0x13b4281461f85fa 0x187e30f8a1689db) (w 0xd841bf890d0c91 0x27aa31fc6d507fa 0x25ac32481fd060e 0xfdc1b0837f13a6)) (q (w 0x13042ad88a9105a 0x19241b5890c83fb 0x18fe36a863f0202 0x2da2cac06b0b29) (w 0xff2030c0b500c2 0x17062e080b586ee 0x2052486c37707ed 0x27ca4f5c27f088e)))) (q (q (q (w 0x12ba495c7ab1256 0x26e24f9c39b060e 0x1b54369896b09c6 0xbf4363861f07f6) (w 0xbf4363892b06c2 0xefc1fa85c09373 0xb9c3d5892b1372 0x170617e86c70c3e)) (q (w 0x225404084e30d71 0xddc1fe81010c92 0xbf4363861f0b82 0xff22e0c61f09b6) (w 0x3041c5461f942a 0x24ae18689ab10ae 0x1b1449580b50d85 0x20641eb83c10cda))) (q (q (w 0x1b2c35f83fb0746 0x1b4c17e86c70b82 0x2e442280f4816b 0xb841ce892b8fb2) (w 0x26e614285c10d2a 0x19b250bc4870d29 0x1b12259c0ff0966 0x1b1c3d589b913e2)) (q (w 0xe724dcc0b505fa 0x3403489f185a2 0x1b12513c9750646 0x1b1c36189e50bb6) (w 0x243405a86d305fa 0x2d617e86c71372 0x1fd44eb84470b89 0x17244c1444788fa)))))) (q (q (q (q (q (w 0x19b41d1890d8fb2 0x2d41e086c507ae 0x26e62e082fd0d8e 0x26e4367844712b1) (w 0x2d440c83d30782 0x170417386cb0d7e 0x1b3a05ac2fd0d8e 0x19b41d1861f121a)) (q (w 0xfec1e086c507ae 0xbf436380b500ea 0xff4363461f8b82 0x158409c490d85fa) (w 0x177c10d8217010e 0x101c27c842d06a6 0x1b3441c843f051e 0x2d4252845309b2))) (q (q (w 0x156c3d08929105a 0x31418440878da2 0x1a9c4ff838d05f2 0x192404386cf056a) (w 0xd841bb837f0d86 0x18f442b8803121a 0xe8c34486c91356 0xf0436283d70cda)) (q (w 0x1b1c05a807507f6 0x187c36885c105fa 0x31646b86c2810f 0x4e61bf864906ee) (w 0x2d403a821b87ee 0x249a17cc2fd0d8e 0x1b142b0c7d9108a 0x170417c83c10c3f)))) (q (q (q (w 0x21e17e86c7010e 0x2d404384db0d85 0xf2c1e3828a810f 0x11b417189c2816b) (w 0xac448142f988ca 0xf1e1cd839d060e 0x12622e0c47f08c9 0x21fc1cb483988fe)) (q (w 0x149c2ac816e90ff 0x156c45484aa8ab3 0x24361e083f69207 0x256614082850f55) (w 0xfda4dcc5c508c9 0xc3450c49c38746 0x279604080f293af 0x27fe17182e1072d))) (q (q (w 0x1f1250cc2bf05dd 0xa1443f4a298562 0x21fa515c9c705f2 0x1b1a516c7c1066e) (w 0xe44844a2f8f6a 0xbbc15482a68073 0x28c619b87c09213 0x3d2519c2bd10fd)) (q (w 0xc1c1d08a358172 0x28de177828d069e 0x10a251cc19102fd 0x1f1c14686cd0802) (w 0x168415d4a3b85de 0x2f443942bb909a 0xb1c51545a181ea 0x28f605a839c9457))))) (q (q (q (q (w 0xd441a7801f0529 0xa2c2418694947f 0x1e6e3cd846c8907 0x253c1c04a418596) (w 0x28c2521c47d142a 0xa6c1774a31867a 0x170615f85c0948b 0xe741cac0690729)) (q (w 0x1ed2523c2c70f82 0x9dc2ce4a498c0e 0x95412888e29497 0x1ace26086b2949b) (w 0xa644fd4a4f8daa 0xd7c183896e94a3 0xac4165809b14a2 0x11f44ea84650d8a))) (q (q (w 0xdc43248361149e 0x1b1c3698a2f1376 0x21c36086cb081a 0x1104097842a8137) (w 0x11dc23a898a8597 0x110626084ff095a 0x12b40e682450d75 0x24a416584410daa)) (q (w 0x156c45487b506da 0x1b3420087b10c52 0x1a2427186b909be 0xca220c6c90d7a) (w 0x84149859f0a76 0x110427584290856 0x24a43da83710596 0x26c36784010ab6)))) (q (q (q (w 0x138c26f86b90d9a 0x1b4c3638087068e 0x1fd2019c6c71492 0x10c62e2809b8862) (w 0xe82220c2df125d 0x1262275c31f01b2 0x253c145453b85c2 0xbca497c47d142a)) (q (w 0x169e14f87c70b4e 0x1eca30ec0930c39 0xb842c9494f8532 0x7760f881dc8b27) (w 0x24ca29dc53b1029 0x11244bc45938b26 0x262e0ed823c92f3 0x1b1c01984db1491))) (q (q (w 0x26ee2ba81d28067 0x115a4eac5970c29 0x26ac41a87c90072 0x21c35e86c90802) (w 0xe636786d108e2 0x225241ac0cd01e9 0xecc1d789a310ca 0x28be21e881490cb)) (q (w 0x1af436487a70bdd 0xe8c52345ef8922 0xcc1d286c50f4f 0x292604386c10d8e) (w 0x292401c84df0d99 0xcc1d283b3075e 0x293e36a86d30d8e 0x1aec1a78a0f126d))))))) (q (q (q (q (q (q (w 0x441a8557052a 0x1af43648865109a 0xecc1d783a30d12 0x1b1c01983a50d8a) (w 0x21143d885cf010e 0xe41f887d9137a 0x1b0452786c3148e 0xecc1d783a3010e)) (q (w 0x1b1c01983a50d8a 0xca000c6d50da6 0xe604386c10f4e 0x26ac46f84c111ed) (w 0x1b2426f86cd0802 0xe941d983af0d7a 0x1b3c36a86c70066 0x27742f746898d86))) (q (q (w 0xebc21084c109c2 0x1a2436380330766 0x1b4c00086d51492 0xc1c51a839a8003) (w 0x115427e84ab0bdf 0x1f2446f8a370562 0x1f644d58845137a 0xe8c00086cd0802)) (q (w 0x1b1c01983a50d8a 0x1a2436780870d82 0x181c36986d51492 0x1b1c5248689068e) (w 0x136c000c6d50da6 0xd440498a2089fb 0x1f6442289bd0bde 0x1b1400084fd0d86)))) (q (q (q (w 0xe8c36386d5074a 0xcc36383f10066 0xfc64de86128003 0xcc1d382570cd9) (w 0x13f600086c50d8e 0x13f22f7c285142d 0x54c0a340398072 0x1f6c50586b88c27)) (q (w 0x137c36184e10d13 0xe8c495839a8f4f 0xf1a41ac4fd0066 0x26ac3e488df072a) (w 0x20d401c86cf0802 0x13f400080330746 0x1e9c36680870d82 0xf1414540018da6))) (q (q (w 0xe626d80008067 0xaf440d8395072d 0x13f626e8688872b 0x601c86c30002) (w 0xd4201cc29d05e5 0xc341a74689861a 0x206e26089d28f4f 0x20d6041830d1335)) (q (w 0x231a432ca1d0001 0x31432448c78f62 0xff4062c9351302 0x1b2c000886507aa) (w 0x21641aa48658d7e 0xc941af48f78712 0x24de43580070046 0x3fc432499b8532))))) (q (q (q (q (w 0x24cc40d48658002 0x1b2c04386c1053e 0x215c4f6429f86c2 0x1b0c18687a70b6e) (w 0x1894171828d053e 0xfec1b083d904fe 0x1b04000895907fa 0x19b436a86c5010e)) (q (w 0x137c4e9462590ca 0xbbc17089fa9037 0x274c4c3829e93a7 0xddc49a84c11036) (w 0x1b2c04386c10002 0x1b5436283ad0d7e 0xa7e1b088650cda 0x1b0c40dc30d12ad))) (q (q (w 0x1b141d68001053e 0x1894432866d0daa 0x11944fc86ce853f 0xeb436889ab1086) (w 0x266433686d50d8a 0xb7c3e384a50b8a 0xa7c1fb886507b2 0x21c360800112b2)) (q (w 0x1f1c25289b892af 0x28ea4c3c0870d82 0x10f44c386cf0bce 0xb7c4cc89570932) (w 0xa7c1fb886507b2 0x404386c112b2 0x179e4058232853f 0x1b141d6881b0c49)))) (q (q (q (w 0xa7c361866d0daa 0xe6214fc8650002 0xaf417783571256 0x1b040008935077e) (w 0xe6635f86cb010e 0x41df863f0f55 0x189614f83990d86 0x44ac827f1445)) (q (w 0x202c0fe87aa9017 0x1b0c000862507f6 0x7f636a829f0732 0xab4154895d1029) (w 0xefc51946258f56 0xe640fe86251017 0x21c360800112b2 0x22520fec29f094a))) (q (q (w 0xbbc31c839980f2 0x1b2c04386c10532 0x189600083bf0f56 0x1eac312863f0d85) (w 0xa7c0fe83f7077e 0x1e7c236463f8002 0xbbc178829b0b8a 0x206e25282c710be)) (q (w 0x10a4255834909e1 0x156c49488a90f42 0x2614366843d0802 0x130440d86cf13d6) (w 0x1eac31f86250d86 0xa7c0fe83f7077e 0x1b2c04386c10002 0xf6410d41fd8daa)))))) (q (q (q (q (q (w 0x1d413f886512b2 0x86e00081fd0da6 0x7f4369813900e9 0x189410d41398002) (w 0x4e6000813907ee 0x1b4c09c84fd0d85 0x2064241413983fa 0xddc51286c283fb)) (q (w 0xe8c4b7421b8002 0xbbc18682b10436 0x7f41bb82a90d86 0x1b2c04386c112b2) (w 0x1b4c00081390d7e 0x206425983fa8437 0x409c86bf0d96 0x1eca14fc5130fa2))) (q (q (w 0xa7c13f83498552 0x1b1404386c10436 0xaa450a87b28437 0x25b4362429f84fe) (w 0x410d86d307fa 0x192410b8a208437 0x13e2241c07506fe 0x10fc24184b38f7a)) (q (w 0xd8436884d90d9a 0xff2241c0010436 0x120c26d86c30c3e 0x1b0a241c0010436) (w 0x13f63d982990ac2 0x158613f892f0691 0x91404985ff0d75 0xe8c26e86b90d8a)))) (q (q (q (w 0x158426d86c307ee 0x1fd415582ef0562 0x120c03a86bf0d96 0x404386c10436) (w 0x15841fe84fd0272 0x86c03a827f0906 0x1b2c04386c10d8a 0x86e00081390d7e)) (q (w 0xf041fb83950189 0x1afc36581390436 0x600080870d82 0x4043c5150da9) (w 0x167400e8296818b 0xd041c683ab04ee 0x152c15a842110ae 0x121c07a86cf1266))) (q (q (w 0x24d406081fd05aa 0x3fc361866d06e6 0x206436983fb0bb6 0x1b2c35f82ad00ea) (w 0x293209cc6bd0d92 0x4e609c84a1037e 0x265c10dc261093d 0x152c42b89830d9e)) (q (w 0xe8c33680c101ea 0x4e41fe83f701fe 0x44c986c10d8a 0x16da09cc95b018a) (w 0x14dc119427793b6 0xd062c08206852f 0x24d21d5c51d0001 0x1b4c2ed86c30bde))))) (q (q (q (q (w 0x1b1436586bf00ea 0x146c36883fb018a 0x20641d586c70002 0x1afc28d86d1053e) (w 0x1b1c09c80010d96 0xbca241c0c50756 0x176c36182991336 0x20641e786c50da6)) (q (w 0x1b2c24183fd07ee 0xeac36386bf018a 0x28a41a944fd8272 0x153442b882d071a) (w 0xdac49380830a96 0x30427e84db0d86 0xf5c33681010c92 0xff436283f70746))) (q (q (w 0x1b1c09c80c50906 0xcdc4ba40c58756 0x27dc243847d0516 0xf0436586bf00ea) (w 0x1b0c18389e680eb 0x9fc1bb8a1512ea 0xfec28d86d100ea 0x145436a83c10d7e)) (q (w 0x31400089a50d8e 0x1124436886a80eb 0x91406e84a1000e 0x21dc1cd8a4d04c2) (w 0xfec07f828b066e 0x1afc1e08395126a 0x98444c41398d96 0xf041fd8139072b)))) (q (q (q (w 0x146c36386d50da2 0x403a851d0a2a 0xf040434075818a 0x428e86c707ee) (w 0x1742000c075018a 0x4840e04075876e 0x131c23c4087823a 0x31c1c540c58992)) (q (w 0x4e617e86dc8243 0xc1437141c18dc6 0x120e18286ec8757 0x67a27ec2ff0dd9) (w 0xbf4371456182c2 0x17461d586ec8b6f 0x11b22edc1790479 0x110c23c44098812))) (q (q (w 0x324066852a8bff 0x32c06785288c3f 0xf541e8828a8c4b 0x8f231fc3f707a3) (w 0x3c347466d83e2 0x12aa35dc6e70026 0x69c30946bf8982 0x2435d41a7804a)) (q (w 0x10d621a81aa8c27 0x6c235dc04905e9 0x6c2360c8830296 0xb1c51646c9805a) (w 0x1eae19e892c8d97 0x1ef61ce8069072d 0x20c240dc1850355 0xcdc1cd48318106)))))))) (q (q (q (q (q (q (q (w 0x12f42724865867a 0x16944eb440b8816 0x21641a745a5851e 0xb84167438f871e) (w 0x280a493c46d08ce 0x1b9c309492b93aa 0x24b611382648c27 0x182a4abc1570295)) (q (w 0x5040d549598f42 0x25b62b9819e92b7 0x25be06083e701e9 0x135625a833b09a9) (w 0xe6a4c3c1bb093d 0x287c2c94993907e 0x178e2f184aa932f 0x18b24cdc1b5093d))) (q (q (w 0x17d40ce462d8a22 0x18c24dcc457134b 0x19408849d38c5a 0x276e3d084f293ab) (w 0x284a4eec2ff0e69 0x4340d849e782ee 0x23b41174a03821e 0x11b451c846491db)) (q (w 0x17d62fa8458941f 0x4b609a812d11b9 0x68250bc4010955 0x292c1494a218846) (w 0x237c2574a2384ce 0x28ce0e68202944b 0x13ca51ac4990ef1 0x130451bc58d11aa)))) (q (q (q (w 0x28ee0cb848e9473 0x1402476c8ed0345 0xce41914a4791aa 0x205415582f29493) (w 0x29360e2822e9497 0xfec2dc894707b1 0xd261a48818949f 0x21b2490c5111241)) (q (w 0x11c42804a518556 0x78e0f881e294a7 0x12b252ac2a910d9 0xb842364a578802) (w 0x3ac0004a5988ce 0x6762b7819c81d7 0x1b8a2b7c1331075 0x20ee36e86ed05f6))) (q (q (w 0x296e38380bf0d05 0x28ee52c8a3b08cd 0x159a443c8870a25 0x166a0b7c16f0a52) (w 0x159e3be800f0012 0x29760db81b30011 0x1c0400780090d25 0x43c08681aa94bf)) (q (w 0x436093800f0012 0x6b40d5803b1391 0x27260098a5e8077 0x276a086c0130219) (w 0x127a4edc62f087e 0x13044b04a5f8322 0x5540d54961861a 0x65c2874a6182b2))))) (q (q (q (q (w 0x2996182877894c7 0x1cfa533c2fd0e81 0x12244cd4a6985fa 0x23ee17e88fa94d7) (w 0x29b61d283a70d0d 0x19c2537c3710c85 0x218a538c6fd074e 0xb42539c3fd06ee)) (q (w 0x14e253ac3a10b0a 0x1d8229cc91111f6 0x24465368679076e 0x1e2a48bc9170e7d) (w 0xa3c36e4a6d8982 0x1ea63d4868894ef 0x4a53cc4010dd1 0x29ee0d981b7047e))) (q (q (w 0x11b2493c179124d 0x13642054a7d82f2 0x1cc617e873094ff 0x432540c43b09c9) (w 0x2a0e120823f14c2 0x2a1613f828107b1 0xfea44dc9111135 0xd841fc4a87950a)) (q (w 0xa40d74a898746 0x145c24a4a8b8046 0x6bc01e8184951b 0x5640aa811b14c2) (w 0x2a3e21f849482ab 0x281e0f38057140d 0x1282548c1f91209 0x15140734a938372)))) (q (q (q (w 0x2a5615a838c8a8b 0x10a254bca8507ed 0x5ac22b45e38bc6 0x1c6e1b5871a9533) (w 0x2a6e28a851d0edd 0x1eee20087bb0c79 0x1b1a47bc30d11ed 0xdac32646078c0e)) (q (w 0x138c1b586c2953b 0x195254fc6b90c92 0x482550c64b09c6 0x65c24f4aa3861a) (w 0xd9c1b58658954b 0x1d141b88654954f 0x6dc11082649553 0x2a9e5538aa89557))) (q (q (w 0x6aa400c8010a01 0xff2554c1af007a 0xfc42584aad9302 0x6ba1f8c30d0d12) (w 0x292a0adc15b02ae 0xb4c1784a4b84fe 0x6a411e42d384fe 0xe8c1cd889a955f)) (q (w 0x6fc0de86129563 0x2ad61e183fa9567 0x103a55bc93507f9 0x10642eb440f84ea) (w 0x103620c840c8baf 0x123255cc34710e9 0x9c4220448d883a 0x24c61f389308883)))))) (q (q (q (q (q (w 0x163231dc0130c75 0x145c491458d8a2a 0x273e1f589ce9247 0x260a344c3e30d11) (w 0xf9c4f6498387ca 0x2aee1f680f493db 0x1f9245bc3e5116d 0xf944eb47e587ce)) (q (w 0x282e1f58a0a93af 0x25d2547c51b151d 0xf8c4bf4abd904a 0xaee13482ba92ff) (w 0x1efa0b7c10702dd 0x14544b547bf8a36 0x17e61f285f892d7 0x27623f9c27f0fe5))) (q (q (w 0x105423c49d987d6 0x111e13c844688f3 0x17fa1c7c3e3071d 0x146403a45ff8826) (w 0x31620a80c480eb 0x4b241ac3e71069 0x104c357412d820a 0x20c61f588308d5f)) (q (w 0x212a439c3eb10e5 0x2094513484b87d2 0x28400380a2944f 0x119c02282ce8143) (w 0x49c31d40a388ca 0x1e9e1f187a68c77 0x279a4fcc51b13f1 0xf9435349e7801a)))) (q (q (q (w 0x111e13f84468d4f 0x23da1f4c3e90b49 0x64424545a587c6 0x272638089c891ef) (w 0x376002800701b9 0xe6a55fc3c10f79 0x10042154ac18746 0xb421b89569587)) (q (w 0x2b16128810c886f 0x612563c2fd0ce9 0x11840228ac98322 0x6ac5548ac89597) (w 0x88410f810c9593 0x2b3e4ae8a96959b 0xfa2568c28f0859 0x87c47143e9856a))) (q (q (w 0x107424d4ad38442 0xa3c3c34ad58836 0x2b2424f4ad78e82 0x83c26e81e295b3) (w 0xbc20f1c0070046 0x10fc3c34adb808a 0x9e413e894495bb 0x1d62608074928b)) (q (w 0x119c232804502fd 0x1140c6817e95bf 0x123a0bfc8551402 0x1e120c6c46714b2) (w 0x4c5014855887e 0x49c52e800f1403 0x163a501c1b3036e 0x6cc52e800f0026))))) (q (q (q (q (w 0x1a243a24a59836e 0x1d42570c76d0eaa 0xad422d45798af2 0x2b96163885e95c7) (w 0x127a457c8af0451 0x23341774ae78912 0x2ba62c9839c919b 0x2bae120823f0219)) (q (w 0x18d424f846105dd 0x2bbe23e849e95db 0x181e54f81010c0d 0x24d2578c44b0941) (w 0xeb44bf43d587aa 0x2b3620c8acc92ff 0x2bce3be84c10efd 0x4c40884c10acd))) (q (q (w 0x2bd65798009001e 0x1e3c57bc2ff0e7d 0x2bee0bc846695f3 0x2400780130225) (w 0x13043c74afd8832 0x9bc1774aff8f22 0x10fc27949099212 0x2f405d852a9603)) (q (w 0x2c1603f852a9607 0x2a32583c2cd1369 0x1a22546c89d0c02 0x6542334b0986d6) (w 0xc1c5604195831a 0x2c2e1b587be9583 0x1632359c5150d65 0x127a3fec3f30ffa)))) (q (q (q (w 0x18a44604b0d837e 0x2c464e18502961f 0x256a0afc44902bd 0x36401d4b13836e) (w 0x257413782a6962b 0x1841fc4b17858e 0x5e458940618202 0x10fc4e985009633)) (q (w 0x274e23885170982 0x89c58dc10104c9 0x2c7e0e68204963b 0x1952400c8010959) (w 0x137c32a4b2187d6 0x22e42c64b2387d6 0x230c326823d02c2 0x8c4ea8aa10982))) (q (q (w 0xac431c83930592 0x199c1d182ef05e6 0x199420083470782 0x1984591865f09b6) (w 0xa2c590829912ba 0xefc328865d077a 0xf9c32b463982da 0x194a31cc6391173)) (q (w 0x18e631c88c387da 0x197400780130c8d 0x5a323c65d0012 0x1dd4009800f0012) (w 0x4c004810e9647 0x3c0048696964b 0x1b72593c7370026 0x1fa2594c7390266))))))) (q (q (q (q (q (q (w 0x2fc33c4b2b903a 0x2cbe07a87e5165b 0x17d60b585f50fd1 0x1262476c16b11d9) (w 0x1be2598c41b083a 0x1c2438186fb07d2 0x5ac2c443e98e0a 0x1cd415a87548b13)) (q (w 0x2cb60688b2c9667 0x6aa59acad50219 0x195259bc12902c2 0x1baa59cc0930102) (w 0x204a59dc6d702d6 0x2cf600780130012 0x2cfe32680830df1 0x2ce432580830dbd))) (q (q (w 0x67c3ee87e49683 0x2cf63b28b3c9687 0x3c00980090b1d 0x4c2b34b458ee2) (w 0x2d1e099819c8acf 0x1e2c5a1c16b1685 0x2d2e28b863c9693 0x27925a6c093040d)) (q (w 0x72c1044b4f817e 0x7b408b4b5180aa 0x153a0f6c417029e 0x259c4f6493f927e) (w 0x2d564de8ae096a7 0x1fa437581330f01 0x11c454c4b578342 0xcfe19f838296b3)))) (q (q (q (w 0x26522f3c5e70719 0x6ba4cac6df1682 0x3fc1fe4b5b827e 0x14125aec2ef0552) (w 0x175c5a04b5f8a2a 0x1e7c23680bf01de 0x18cc3e881bb0202 0x20545ae867716be)) (q (w 0x27f4237885f09f6 0xaa41fe83f70746 0xbbc14582ab0942 0x1e7e3a4871105e2) (w 0x1d125aec7d10fc9 0xebc2cb4b61860a 0x1404197847896c7 0xecc1d789a2865f))) (q (q (w 0x2d96166846c875f 0x1d3a1d9c3b316c5 0x35c4f14b6196c2 0x2d8e18f890693c7) (w 0x19da5b3c91d08ad 0xb1c3de4b6981f6 0x2db6066851e96d7 0x19da5b7c46105e1)) (q (w 0x2d9c5a54b71817e 0xa5c2894b7388e2 0x6e40da869a852f 0xa9c140879e96eb) (w 0xb1c43a479f8e22 0x3444e54b779042 0x144a5bcc74310ea 0x1a6a5bdc51516ba))))) (q (q (q (q (w 0x21d45bd4b7d84a6 0x89c34d4b7b8e86 0x93c132825316ff 0xf8432a4b8181f6) (w 0x2fc33b8b811707 0x144c3e888bd01ea 0xf0c50e48bd8dbe 0x2e1e05f8677170b)) (q (w 0x1f4445e874501ea 0x1be45bd85150a26 0x2ab60808aac917b 0x81c24a812f0189) (w 0x1e84403853309e6 0x10fc077854d0a9e 0x1a6438781bb0e9e 0x1fe2062c5110dbe))) (q (q (w 0x584094823310a2 0x6aa299c1ad035e 0x2cdc1034b898252 0x153440688070466) (w 0x2d0406280ef0a96 0x2e1c3a587f3155a 0x22f40b6882109b2 0x2dec36f87110e92)) (q (w 0x1fcc55640c58df2 0x22f40b6882110ea 0x31426c82170caa 0x31636f87110e92) (w 0x1a6a45ec51516f1 0x2e0412781b70366 0x1b7c0e688bc966f 0x202e142880a917b)))) (q (q (q (w 0x202c5568b4101dd 0x19dc59b8b8296f7 0x272c28980bf0fa2 0x7340b687450a32) (w 0x272a5c0c6df0ea2 0x2dec4104b838a2a 0x8c42c588451706 0x1c443a48b81170e)) (q (w 0x1d4436f88bd039a 0x93c5be48bd8df2 0x31606288bc96f7 0x22f6119880f01f1) (w 0x2df60688b870e85 0x147a5c0c3ad0e85 0x205c3a24b83811e 0x1d3c3888749060a))) (q (q (w 0x2e1e286849e902f 0x2b25c5c4d90e95 0x260a5c6c1f503ee 0x142424f4b8f92ce) (w 0x2e4e01289569723 0x10fc27989010929 0x2e5655389689203 0xfe2578caf10515)) (q (w 0x15142a54b9781fa 0x237c05c89f28a8b 0x27ce5bc89ab1396 0x21d25bcc1290405) (w 0x2e525ccc16d0782 0x7344e54b9582da 0x6dc128869a9737 0x2e7606287530366)))))) (q (q (q (q (q (w 0x2e7e06282570ea5 0x1d1428e816d0aa1 0x2e7c33b86f9017e 0x12162428ac8973f) (w 0x2aa45c889050309 0x182427c4b918356 0x2e443a7851b087e 0x201c3a582070252)) (q (w 0x1d442a684d90f42 0x1be405f899513ca 0x85c12b86771682 0x95434d8b1d0caa) (w 0x2e74062875304a2 0x2e2227cc6df173e 0x201c5bb8207030a 0x3bc3ff854d0f7a))) (q (q (w 0x21d429980490096 0x1be405f84f91042 0x85c12b86771682 0x95434d8b1d0caa) (w 0x2e74062875304a2 0x2c0227cc6df173e 0x15144f245338a36 0x19541d186df1732)) (q (w 0x94412a869b163a 0xf044aa8677173a 0x1d4c5cf83d70df2 0x2aea062c4f9018a) (w 0x95434d44f98fb6 0xb1c3cd8a0e8a8b 0x72c5a889ca8f37 0xb2a4aac5130b02)))) (q (q (q (w 0x14a429385dd080e 0xb8c14544078a3e 0x2a6228fc49f1132 0x2372202c477080a) (w 0x23c20348dd842a 0x3e60e2822d01f2 0x80c047821311b9 0x4cc4aa80f90412)) (q (w 0x144c2c087d9108a 0x58c0b4855b1252 0x1d1c387819f11a2 0x15cc36186df0d32) (w 0x1d1428c816d0a26 0x3e622984a50ea6 0x71610a812b0405 0x3e637c80c501f1))) (q (q (w 0x1b0c07c87e90e99 0x14642898573018a 0x1be40b687530e8a 0x1acc1d189f281f3) (w 0x1d442bc8213839a 0x5b437c86df01f2 0x3e63a987450a32 0x1b0a203c0c916d9)) (q (w 0x3e45be80c51296 0x14542a848dd8df2 0x22c5c1494b96fa 0x10ac3cb834492ab) (w 0x4cc3cf874f087e 0x1d2c3f983ff08de 0x2ddc204846d08d6 0x1d344a5882110ea))))) (q (q (q (q (w 0x145446e816102d6 0x1d4c36186df0e22 0xd1637c80c501f2 0x5a4098812b1285) (w 0x14bc11a440982c6 0x1d4436f81cd16fa 0x14541098750846b 0x2002109c5790ea6)) (q (w 0x11ac236846f07fe 0x14542bc821316ee 0x1d343a881cd0ea6 0xd1411a816102d6) (w 0x1b0c36f86f901f2 0x4cc46840f9818a 0x8d60b588868427 0x15121a2c5df0809))) (q (q (w 0x15bc5c5440584a2 0x1314256452f8a3a 0x45e2ee81170806 0x4c408b80c90a51) (w 0x7140b481630342 0x7340c18235045e 0x15cc2c0852f0ea2 0x26ac289880d11be)) (q (w 0x1a643a3870f0ade 0x31436186df0df2 0x45e3a2851d02da 0x15ac4068b7d0465) (w 0x15bc46841c58346 0x6fc20244c58dbe 0x1864480452f95de 0x1e943f145458c02)))) (q (q (q (w 0x17745cc85448bbb 0x23443a6852f0e9e 0x131636f81cd098a 0x84c0e2c16b0389) (w 0x84e36f81cd098a 0x2e2a19ec33d0a3d 0x14bc3a681c50266 0x1d44109851b0e9e)) (q (w 0x205a0e2c6df039a 0x8441328405037e 0x71410b86550202 0x31436186df0df2) (w 0x1952062c11701f2 0x1c443a489b7121e 0x1be406286df16fa 0x206a062c11701f2))) (q (q (w 0x45e09e80f99552 0x10044d587c908b5 0x1acc54487be838b 0x97615a825c8427) (w 0x1a1a262c4471031 0x282a28fc6850982 0xd9c1f9452f8fa2 0x3dc3ee81a28a8b)) (q (w 0x1e7e02581ae8bbb 0x2ca3d2c3af07e5 0x20dc2f247dd86c2 0x12c0d847e38126) (w 0x14be29785d89003 0x176656383b714cd 0xc344f648178a8a 0x20de1d287a89037)))))))))) (q (q (w 0x2376093800f1649 0x2ca480cb031345 0x21144b7494380ee 0x20be4178a0a9297) (w 0x268a2b3c77d0acd 0x28124cac3b10b42 0x1d72022c04508c2 0x1d724f9c791074a)) (q (w 0x25ba502c6830182 0xec44d14a89971e 0x104c2784b25876a 0x278433b4413882e) (w 0x9e18e86 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(25,76473450457222096153542850),(28,113812943519879),(29,7158129430352400441490),(32,129207784136843),(33,13892804747),(34,130305953980587),(48,123709555146905),(58,4612203985717158412317),(67,131953543487662),(77,1139543212648358115),(80,117659959230615),(81,8707921672962785788108),(90,8412710713539151020189),(98,117660227911766),(110,102265051635847),(111,119859250954395),(112,138552827412575),(117,13825851438),(120,188572552609814),(124,8633913992795529773222),(134,8412526042313250930856),(135,873792345753075846),(136,873796743799586950),(137,124804368777350),(139,70729023460506727251017897),(140,873791246241448070),(144,104575551798932480008347677),(147,107214464712872),(150,2089335797133173826439968242941962),(156,113261912268854),(157,10847144907794660253702),(163,819750800968704134),(164,1035923583082487942),(165,1035927981128999046),(170,1053944579802652841),(173,128104850071694),(175,8892371076208808763558),(178,2170465435547780508135207559380998),(182,1835103),(183,163425616307353245215308726278),(184,10994736881380184383498),(191,73450951463264431780536494),(192,1053944579064430763),(193,1414193508872806426),(194,1053944578930204810),(195,1053944579064422538),(198,9298240006267967209642),(202,9298240006267967250602),(206,576512432504389670),(211,100067437764751),(224,123159128227894),(226,38689869460746878073782314),(233,11289668611578937106450),(234,11289920815357093109778),(238,102266796662930),(239,1089973376620331187),(240,1089971177462849682),(241,6863017558367844556935),(246,14905496164052754554914),(249,116560246309013),(254,626470808561485763231843156162),(265,557121379323414208085259771998),(269,16175169697),(282,4722848419710780194863),(294,157783878418458),(302,109411771653779054783848495),(315,1544798451580813394),(329,1468220762757849094),(330,1468229558850871302),(331,576512433309696026),(335,9335137988668561154249),(338,963883583378350214),(339,8486466158039662133442),(348,12175256455500821782538),(349,32040223946947669793529866),(353,8929282601297611768013),(357,1612345298024587305),(359,981897982156300426),(360,1053955576194228362),(361,8634058125027780444298),(380,9298240006267967611082),(388,247615514129579597171806781446),(391,4722789871818260496410),(393,12470404365078758055954),(394,12470512453668838203410),(397,1094495120404332698),(400,1089990970954121427),(401,1089988771796639890),(402,1089990970819895442),(407,517250467903347459819454774794073546227746),(414,8892357585753643434160),(415,1103501220080320664),(416,1950089428668301334),(418,8276119424661462350836712159436845),(420,42041582015113887117391614792538095810),(430,199565320208410),(442,139104060407989),(445,139103322202272),(455,27506309415048039130251290),(458,132505715417249),(460,10134487134),(469,123157517049910),(471,15053106169082507141186),(473,14942425704640249831490),(482,9335137995266369102024),(483,7505387898412236316570225952514146),(488,8412728729037172129949),(490,68917073748281861346967709),(496,157236672782361),(500,4908922549543368172693783256358970),(504,284755831186615783449415794710),(513,194620672491619),(514,139102583586902),(515,14351864159359312551942),(516,2028404386284037923464322595741730),(517,604185469818179189645885489330),(518,1859799),(519,16242262243),(521,206716776783960),(536,1139543762806857955),(538,1049465718582927530),(539,128106460790951),(544,1026942225639629000),(546,1621357445551800360),(547,76473487400253688167121097),(550,131957033582760),(551,128108541313192),(552,131957033337000),(561,8670992143371883397274),(564,8670987641972487217325),(572,309519165997517728723721584674),(573,1080965077316993184),(577,131953609941046),(578,72846525442416925302186153),(581,1080994218401956012),(582,1135037413930541228),(583,1135039063399170220),(601,576517933217022008),(610,42041744306580179925009874519949164738),(613,13724936101522781667380),(618,16443400372),(619,138554908508340),(629,1094495119531794579),(630,14020102025497214132281),(636,70375053058074),(638,131953609793590),(645,2007261),(649,28992077918),(655,1135040157474267164),(656,120410415939723),(657,14499438098204019736582),(658,14647012050793696149510),(659,14315123789751604543522),(660,14942159955973048975366),(661,15089733908562725388294),(662,247613398103490327562007412770),(663,23690141751),(664,11585073224686030372890),(665,1693417239149862968),(666,19260629030),(667,3547451),(668,16107962574),(669,1135039612953886923),(672,3449113),(673,3514649),(674,12987084341976450695255),(675,3514653),(676,3383583),(680,8590704666),(681,132506252026009),(682,14499591230488700059682),(683,3187015),(684,2028384577127457100133599765872650),(685,28186771550),(687,3285287),(688,20268277807),(689,3219795),(691,1089970077414260850),(692,1693417238075727897),(695,576517383460937775),(697,3547439),(699,2777395),(700,1135040161366581334),(702,3800277004654618165270),(704,3547447),(706,120410617782426),(708,3984978645767281827866),(710,208915598827612),(711,1035908187906162790),(712,4722789852024635015190),(713,76171219020333937954742472),(714,1053958323832209555),(715,1824012830304206914),(716,123315045795677291196088386),(717,1089951383434608754),(720,123623217016592193135329309),(722,34760011924705551143452694),(723,8634116677871190270156),(724,3514703),(725,3187027),(726,1080944184179867760),(728,702641815480746012),(730,581901340111435754874072531138),(731,123157516771382),(732,15101239456),(733,1544791853705740358),(734,1612350795918622790),(736,1085496717980852429),(737,76171219020333937954750664),(738,16242229475),(740,3514715),(742,15705358563),(744,131956429209654),(745,15637995687),(746,3514721),(747,1859767),(748,1135020366264803421),(749,1058448728716075162),(750,423364206314962966),(752,3023207),(753,35063091988392191936053318),(754,157236001693722),(755,28413151371721600143802394),(756,316941969976585270539126980630),(759,1139543762806735053),(761,1661887643309064234),(762,486447588594638895),(764,32342381650910976496230442),(767,309519165997612314212440637474),(770,3088753),(771,7895990178399509725230),(772,15101296729),(773,1693417239149863000),(774,11745468558),(775,25568862246),(777,819754099772031030),(779,68725987041368),(782,1288079527045980215),(783,15089733922307694616582),(786,14942272563556993163270),(787,1414180314733232157),(789,131956429144110),(790,1914091971288039519),(794,569517102945257209550647640198),(795,564566854535789587791952896143),(796,121506236194840),(797,1026919683100868776),(798,28455207006),(799,8412728726288393060509),(800,1288079527045980185),(803,810742502202212376),(821,15100805213),(822,102816485294234),(836,12618090910408166268950),(837,16174620832),(839,819735405792378934),(841,837749804301860922),(842,1139543762471190740),(843,927821796849270862),(845,963869287847886934),(846,981864992377716826),(848,7651115062),(851,4722848418613416312911),(853,423369154989801497),(855,259998541189180248672323338274),(857,68727195025500),(859,1135006073687965820),(861,932356186829086859),(863,1666400589322141778),(864,8486322025257252274310),(868,896312544523829383),(869,73148683047312037668110543),(909,38689906295679433438584857),(920,117661569392726),(970,196819561537571),(971,3383655),(972,252231819058339878),(973,8670987648569691291822),(974,1035951067181686880),(975,932341891634348167),(976,3449209),(977,1008908577555570715),(978,8276094666767776804783863846600770),(979,12618090910408166268998),(980,2596433184796368979650289248952342),(981,68917073748282960992862402),(982,1035947773545725979),(983,2892063),(984,27717009502),(985,1053962173465329862),(986,576514084926357592),(987,131956831207521),(988,3481959),(989,38689869460746878073749542),(990,120960977551507),(991,522479686094930008),(992,1058466873409683663),(993,15839617219),(994,13893189703),(995,127008023109834),(996,3416427),(997,1634877041063854184),(998,113813010735243),(999,120960977592459),(1000,3547423),(1001,1058448728514674830),(1002,1360143716006092842),(1003,113812742398087),(1004,28723642462),(1005,19261292638),(1006,828746454143238233),(1007,13892698183),(1008,131956429242426),(1009,391843957598208026),(1010,19193880635),(1011,1058469622188753101),(1012,166033436925999),(1013,8965991420966902775942),(1014,157236471717913),(1015,4722875449008146022456),(1016,4612194984016065790008),(1017,8486488679886425268418),(1018,139104396075240),(1019,15101296793),(1020,1396146123604959254),(1021,123708548317337),(1022,38690238431653850749042776),(1023,963850593868234838),(1024,932341341542989959),(1025,3481935),(1026,132503500562592),(1027,3449143),(1028,15101264025),(1029,8929237562002467578061),(1030,3416379),(1031,2580767),(1032,1134987379708313724),(1033,1008886590141939808),(1034,1135039612953886924),(1035,871585957584304625452449513559),(1036,9335079445721964413122),(1037,12765709912188457246749),(1038,3481903),(1039,114852675792886373586575389),(1040,14362984543),(1041,107214867234971),(1042,14765744323),(1043,2810167),(1044,1292563883072208918),(1045,16980418780),(1046,3449175),(1047,23019053111),(1048,48384350666777),(1049,3383639),(1050,517963990832963609),(1051,2596457949037431564993260029665302),(1052,132506923630797),(1053,1080987069697146934),(1054,34155954861282805223448623),(1055,9335079443522806939842),(1056,1008923976489705526),(1057,3416445),(1058,3514655),(1059,963867632808181806),(1060,1135006074023149614),(1061,3800425643785433858070),(1062,1747451636638908482),(1063,1058448728581857446),(1064,2580791),(1065,2176963526167573512214),(1066,1089997561312190569),(1067,3416411),(1068,2842967),(1069,252231819058167830),(1070,127008023109774),(1071,13893189767),(1072,29058351126),(1073,9335079445720555077792),(1074,120411087610010),(1075,123157517180982),(1076,117659421892654),(1077,113812742455430),(1078,1035945575462789254),(1079,15369683039),(1080,68917073707743966135894176),(1081,15090724729621026455562),(1082,14631485535),(1083,990912328639307915),(1084,14362894431),(1085,1085464278965002406),(1086,1612350795918393382),(1087,8929215044004330766538),(1088,13355960682153647882282),(1089,96218677321870),(1090,8634085096041432768608),(1091,576512433309761578),(1092,132506990731465),(1093,914289554805350442),(1094,126458870636646),(1095,51680200933398),(1096,100617059377294),(1097,1035930179346415643),(1098,8590704662),(1099,16107962497),(1100,132505715417264),(1101,1135030266030686301),(1102,3383659),(1103,37783175123059703584325706),(1104,127007485706375),(1105,16174678121),(1106,101717040799896),(1107,972895730300797011),(1108,3449203),(1109,16174129257),(1110,3383667),(1111,8892163909526706585752),(1112,118211392684167),(1113,1695939),(1114,8486484158686758821927),(1115,12765709907790410670109),(1116,119856968753176),(1117,8633913992245169733770),(1118,423370803384631318),(1119,1058466323385409690),(1120,1711498159119638644),(1121,113259898986520),(1122,1135009373095297180),(1123,4722875446258695864376),(1124,131955757424726),(1125,131949046661206),(1126,128106997825704),(1127,1135037413930401964),(1128,7651246166),(1129,76171219020333934464827560),(1130,3121529),(1131,70375053123609),(1132,1661898639633449068),(1133,247613398103490317664657686534),(1134,1026919682631098536),(1135,3416435),(1136,3800295021802108084266),(1137,810743601982406702),(1138,16175136943),(1139,113810661818503),(1140,1666400589322010674),(1141,133057014022241),(1142,481917599077490726),(1143,138550948733084),(1144,14698438810),(1145,129207314800782),(1146,1008924522420543584),(1147,1080994218401956011),(1148,129207784038539),(1149,16107815009),(1150,13872460506818700574776),(1151,1139543212648317098),(1152,247613398103490317665396023302),(1153,4722888963654916227154),(1154,1139544862318485724),(1155,990912328639144083),(1156,1035947225669820618),(1157,13651108582383788974135),(1158,139103322202328),(1159,30239925420057),(1160,1135026963334570077),(1161,986406529451647123),(1162,68916704763853643288092819),(1163,1135040160829710414),(1164,118211393175753),(1165,1058466323049865370),(1166,3481963),(1167,1288079527045734425),(1168,13872419970023470596121),(1169,1711436585461702748),(1170,123709823819987),(1171,71032730812578761746538634),(1172,3449191),(1173,62476312257363901406299697866275913794),(1174,96768365953177),(1175,76473450479740094625972418),(1176,1558296054712582203),(1177,1085497268005273800),(1178,8412728726839155589314),(1179,4908882931230759982413695115706511),(1180,8412728729038447247554),(1181,8412728728488423030978),(1182,1715930838837313578),(1183,19260629034),(1184,12148146336),(1185,534854176828936406932898627730),(1186,1013427576990072984),(1187,1013427577661161624),(1188,12349448352),(1189,28790448157),(1190,58827831894042),(1191,8634058129426230116553),(1192,990912329109119178),(1193,120960976576539),(1194,14351864157160289263626),(1195,1049465169229701254),(1196,1896079222381535320),(1197,1040428282691272873),(1198,129207314800838),(1199,8670956111825212129326),(1200,316950433232094832887673085981),(1201,98416760938634),(1202,157236001456153),(1203,2842911),(1204,576524530286788664),(1205,563013181648863288),(1206,29058523178),(1207,19193880605),(1208,157783878352922),(1209,391845605993062425),(1210,70730278001252019864174786),(1211,423369154989801494),(1212,132506990731433),(1213,13356005721448725102666),(1214,579425459663930110101102878920),(1215,37783175023969511699333145),(1216,8412728726838417309849),(1217,12765628834750780792861),(1218,9298244509318241878237),(1219,16175169711),(1220,1288081174434127894),(1221,1094477525197996179),(1222,113812742455463),(1223,287236849347507371761057022026),(1224,1544765462205054998),(1225,76472970792326687394119834),(1226,47521929330459888432964466909615767581),(1227,623994626214575619726189887691),(1228,130307229155533),(1229,132506990272685),(1230,63145348290971402350547985950191345693),(1231,70375052623894),(1232,3468384250458058186778),(1233,1837523629186318402),(1234,199564514902054),(1235,1035925232752582790),(1236,576522881958994014),(1237,27918336094),(1238,4722929486155689426973),(1239,132506923172013),(1240,25569525854),(1241,4722929496601989464156),(1242,986403780672577675),(1243,1139536065151385753),(1244,3984978658960616013862),(1245,14757656497436332810258),(1246,3514711),(1247,120960977616971),(1248,129207784521837),(1249,15101263965),(1250,4722789869067065245721),(1251,76171182131347190535807180),(1252,837768498281513018),(1253,576512433309761562),(1254,4722789853673566847002),(1255,1540279456911474743),(1256,1396163716999209010),(1257,4612203994514123972703),(1258,873796744135131270),(1259,103367400792108542938767439),(1260,5839142937),(1261,14056995508698240311352),(1262,123159127662688),(1263,15100805209),(1264,8043744272228119461974),(1265,8670960626971927077021),(1266,1288081174165667865),(1267,8929066404873044705419),(1268,916177787583101432530488442964),(1269,1135039612953878729),(1270,1558314196654506013),(1271,113652309276032744794407000),(1272,70730278001249820706291850),(1273,9298239996914467348573),(1274,12064467880474358923270),(1275,1139543762471190745),(1276,14020088509202183315548),(1277,1085497267870949576),(1278,132506990485703),(1279,130306826453197),(1280,4624869764775942602002249773301894),(1281,1026919682966675598),(1282,1080983767806246939),(1283,1378133375638200343),(1284,1058466873409495179),(1285,19193847863),(1286,106390195055573523063570461),(1287,8670987639222433071242),(1288,133053122240658),(1289,8929066404872709161106),(1290,1139543212648243401),(1291,13651113095330943262802),(1292,129206509478086),(1293,1878071421747232860),(1294,15101296797),(1295,9298244509317235048649),(1296,1360144818739372079),(1297,30226318708691662163992582),(1298,1878064824006098994),(1299,599233709292125307270466224332),(1300,13892149319),(1301,623994928667413969166757707983),(1302,599234011523580212577161568458),(1303,1135039612953657449),(1304,1058466323519676623),(1305,11437499272096421175334),(1306,129757943210096),(1307,38690238436167346652151864),(1308,4722929496051965198392),(1309,1135039063265132714),(1310,68916852301775236653883546),(1311,846849518089057878094811643982),(1312,129207784562827),(1313,9335137998014879834326),(1314,127007486197961),(1315,1697927436652413036),(1316,1089992620221554834),(1317,9298244509316563935374),(1318,1414162722278776874),(1319,76170628652457184554352792),(1320,1049465171377447046),(1321,14020102025498824941675),(1322,1035947225669755014),(1323,13651113095330943262770),(1324,8486529193589360418918),(1325,1080966175620202523),(1326,1026919682966675591),(1327,132502963724459),(1328,101716571013289),(1329,139104597278893),(1330,16108003425),(1331,138552290541665),(1332,133054732320865),(1333,139104395583661),(1334,1089999761073676394),(1335,702645111263797276),(1336,8264979100320718872634),(1337,9335079445721561710752),(1338,8634062630277010899082),(1339,7600878270131204579382),(1340,8486321992267675230262),(1341,1026923531257372819),(1342,1058470170803527855),(1343,604188190048847275151204991154),(1344,73148572393866443120623782),(1345,8412557572458511982762),(1346,1135028616763613340),(1347,9298172442926029996188),(1348,481935743771074589),(1349,96768768532615),(1350,1634875391796412520),(1351,202317723697255),(1352,1139543212648267957),(1353,132506721837225),(1354,104576031423286146071388186),(1355,9298172442927036965020),(1356,13355929156955920621615),(1357,16913268865),(1358,837753099548024890),(1359,783709904019308590),(1360,83568655515672),(1361,856689267271199337875698573341),(1362,16174678189),(1363,123159664853081),(1364,96768768655499),(1365,100617059377312),(1366,1026944423790395545),(1367,6899884020519520125071),(1368,9298167934925336166493),(1369,1085467577835462710),(1370,123709756276893),(1371,8412728725738905682080),(1372,14630510679),(1373,19193782298),(1374,8634067138824709456076),(1375,1139534415481356435),(1376,120406858768467),(1377,13208386729564038815782),(1378,9335079418780842295464),(1379,113260167438364),(1380,8744810635517526139046),(1381,130305752514731),(1382,8375655076012326510764),(1383,623992812493741742514926829724),(1384,13208337187767973437478),(1385,833266548055834670),(1386,16175112368),(1387,9298194954321929101383),(1388,8892384588107202551974),(1389,113810930253963),(1390,1135033558256984169),(1391,8707921672960638042284),(1392,846824135148410040490903928854),(1393,13355924648408021327914),(1394,129207314800775),(1395,139104395591853),(1396,5111763977949803476798597834014874),(1397,1026923531190263976),(1398,328071252449644970427858370765883822096518),(1399,139104396075184),(1400,72846193301954303540723881),(1401,138554707320949),(1402,9298248983227028275317),(1403,133054732320881),(1404,133057014775922),(1405,1062978719843836079),(1406,124806650757288),(1407,1135040163111411824),(1408,13872528067961144795192),(1409,15089733908563463725062),(1410,123615100178949695544115210),(1411,1058466323049701515),(1412,12618090910408098652182),(1413,4280153588489666617369),(1414,16175169705),(1415,1855613347195494516),(1416,14020538924691264348276),(1417,127005338452137),(1418,66195846802871445708161179),(1419,8671005662968670707912),(1420,1058472918575866025),(1421,123707407597721),(1422,123706870669465),(1423,11437499272096421175318),(1424,117657945497624),(1425,1053941280395296874),(1426,15052993577442286780445),(1427,927840490828922958),(1428,8486430115490425069607),(1429,233653402034223),(1430,119857236893723),(1431,1288149350665142331),(1432,1974501),(1433,8265123242997524987979),(1434,8892141388229699272872),(1435,963866538062061654),(1436,117657945169943),(1437,8633913996085943459883),(1438,1008905284121591904),(1439,963872585039691799),(1440,117659959230487),(1441,58829979476015),(1442,1035926881885814886),(1443,4722830405312002252842),(1444,8929278036666497851439),(1445,233104854622302),(1446,1396163716999208998),(1447,10551960980966120595481),(1449,1292601818639646749),(1450,1062225701984066208323351543830),(1451,11142887389289425362991),(1452,109412398870107956040917039),(1453,792729753027199111),(1454,29058883643),(1455,208915598770268),(1456,131956429471830),(1457,1094495670428459155),(1458,1058470171944239243),(1459,1914089222441812010),(1460,963858841211682844),(1461,1058466873409659027),(1463,1067482318196007054),(1464,963856087936098331),(1465,4612194984015730294826),(1466,8892294512816187367510),(1467,129206979223647),(1468,1396207697464320050),(1469,117659019747414),(1471,7896039728446342111318),(1472,8043744255183340355613),(1474,15101288605),(1475,139104395960496),(1476,96768768688167),(1478,99516540985494),(1481,1049465169229701263),(1482,8265105198913611006008),(1483,1013430876934217881),(1484,139103053725791),(1485,4722884448507799199770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c413d83db073d 0x1b5a13ec27304fa 0x1124250439f81a2 0x25629f809487b7) (w 0x2b4229fc93f01e9 0x11c439e4ad18266 0x4c2d84b518e76 0x16b25b6c00f0012)) (q (w 0x2df600780090026 0x1ab43bb87250a59 0x2e0e18588da8a5b 0x2b0a5c5c1970935) (w 0x275c3c04b8f8266 0x2c0438349d78e76 0x94457e4b018e06 0x26b45634b9184aa))) (q (q (w 0x1fa439d4a6794ce 0x5ac3c44ac78dee 0x2d243844b9d8e0e 0x2e7e05f8aba9693) (w 0x2c3a5d0c41d15bd 0x2dc437c4b0f8f62 0x9c4166811896e3 0x2e8e05f88bc859b)) (q (w 0x1c1a5d2c1bf15dd 0x2434e4ba7848a 0x25e25d4c013001e 0x1de45be4bab88fa) (w 0x2eb60de8ae696fb 0x194a5d7ca5b133d 0x1d725d8c2fd06e2 0x2ea25d9c7070fca)))) (q (q (q (w 0x2ec41f94ba98eae 0x2ed61b886669763 0x1a0a5dbc0831311 0x27ca5dcc791076e) (w 0x208c13e49f3860a 0x2eee4b7868684fb 0x199c3a9891f0d0d 0x2efe1108804977b)) (q (w 0xbec5e0cb510e81 0x25ac2b34bc3892a 0x1d4c2bc8502978b 0x2f261638a0e978f) (w 0x13c421e88c10931 0x94c1278ba89797 0x1e84199892a979b 0x156c21f87bf05b2))) (q (q (w 0x11f456f43338f6a 0x138412a85c51257 0x1d7441b878e979f 0x2f1435b48378f22) (w 0x1f6c1828bb2978b 0x1d2c2bc87be9767 0x2f4e5538bd18e9e 0x2f563c8896b0f1d)) (q (w 0x147e28f860b0cfd 0x2f5e385816b0f19 0x1ec430c86291795 0x1d4c5538bd30982) (w 0x7ec27184e10d42 0x137446b80a507de 0x2f6626085009797 0x1a520bec17d08d9))))) (q (q (q (q (w 0x115c23789330502 0x5ac20083a30f92 0x1be43a687b51356 0x1d243a582451256) (w 0x138435085d704aa 0x6640fd84e309ba 0x2f2e1b88bcb11ae 0x2f2c46b84e31191)) (q (w 0x2f2e0df83da9193 0x2f6e127825316f9 0x2f7612782531645 0x3d25efc30516f9) (w 0x2fc2a84be196e2 0x2a9c43987a497c7 0x3d406684e31542 0x1ec43ec85cf108a))) (q (q (w 0x1914327864d0cce 0x23241f781fb0cb6 0xb601681488f4b 0x1adc57a8b0f15bd) (w 0x93c1328253037e 0x205a439c19901f6 0x211444d8be10f36 0x1ec43ec87b50b9e)) (q (w 0x2f82587c3ef0332 0x2c3c3ed8be586ce 0x15840ca47db90e6 0x205a0cac0fb04ca) (w 0x6545f08bb31456 0x144c2e788450ae6 0x175c3ed87b10fb2 0x1e963d284e309ba)))) (q (q (q (w 0x1e3c3c48aff14ad 0x21ce2388a6c8fb7 0x1e143c084c114a5 0x1aba529c7830f0e) (w 0x79c16b84770616 0x2a6448184ad09e2 0x1004260896b038a 0x2a84553866502d6)) (q (w 0x193433386610cbe 0x1ec430c86450c9e 0x7164d588df0f92 0x15cc5ee87e91391) (w 0x67a536c2530a26 0x29b40df8305173a 0x93c13285130ae6 0x7cc1074a6d81f6))) (q (q (w 0xaac156898d0166 0x205420d85c30502 0x263652d80f483e7 0x9f43f981f3060a) (w 0x1ed440b80791136 0x6645f08be5112a 0x1f6442287b10b9e 0xfbc46481c514da)) (q (w 0x138427184dd03f6 0xedc3a941c58f4a 0x7ce1b38677178e 0x8441f784e31729) (w 0x199c26e86650982 0x7160e288c90446 0x71213ec1bd135d 0xbec39c47a584ae)))))) (q (q (q (q (q (w 0x283c1638b2e94db 0x6643ec88451482 0x29c43cd86fa961f 0x2f841b38b0f0f6a) (w 0xfbc3ec884511f6 0x2f3c27181990b8a 0x13843d281c50332 0x10041e34a7189ba)) (q (w 0x224c05f86850d02 0xf1e59780f50172 0x1a4437989950ce1 0x104c16c83a3078e) (w 0x138c5f083670f6a 0x186442287c911be 0x29c43d887d91356 0x13743d281c509c2))) (q (q (w 0xf1e3598664838b 0xf1a209c2430389 0x104c32183b709ba 0x1cc21e3c8c90cce) (w 0x104e3d885cf102e 0x217c398c10f08d9 0x20941638a090f7a 0xfbc3da83a31136)) (q (w 0xb1c4e0881e8f4b 0x278433b85790ea6 0x18a420987a506ce 0x19f45b644138f62) (w 0xd9c3da83b70f4b 0x90411f86b70d36 0x232627181c50486 0x237e3da83051771)))) (q (q (q (w 0xfbc46f836716c1 0xe8c574889a91bf 0x8e40f983ef0f6a 0x12840ab844b041e) (w 0x2254209862900f2 0x17140e282430f62 0x47c27184e109ba 0xf1c11188c9037e)) (q (w 0x71412184e311be 0x29ba0e2c1c5048a 0x1d3a0f9cbb5076e 0x19d21b4c66306d2) (w 0x97633c868104ba 0x7b21e3c1bd1715 0x1dc452c41ed820a 0x9ee13d87f28827))) (q (q (w 0x1820f1c02503c5 0x146440f4061844e 0x156608385588cf3 0x2682204c1090811) (w 0x23c451e47f387d6 0x23261f68894903f 0x1ea22a2c3df0a89 0xfb427c43dd87ba)) (q (w 0x16861f585a089f3 0x2a521efc3df102d 0xf8c1f843e587ca 0xcf656a833c87c7) (w 0x166c2d880751021 0x1e94238867880eb 0x2c8c5be86b715ea 0x1ce448b860a87e3))))) (q (q (q (q (w 0x1f6c3c147a98e7a 0x27c240bc3050fb7 0x29d41918339050a 0x1ca43d3870e8673) (w 0x64446e47a784ce 0x265617e873c922f 0x14024d0c4710ed1 0x210c1dc84f10bfe)) (q (w 0x26ac35982190f42 0xee6260896b0ab6 0x19622ffc7e90ed1 0x270628987d10fda) (w 0x1efc54783650b31 0x19ec27087670b42 0x18043e889c101f6 0x1a7c38a87b10a26))) (q (q (w 0x16660e284c10ec6 0x11dc18581c90d5d 0x2a6448184ad08ea 0x18f448e84c10802) (w 0x2cf2185c55b1152 0x90411f84a1037e 0x1c543b4830b0dfa 0x1304278843d0d3e)) (q (w 0x7143b787b10c32 0x5c421181a28d5f 0x8745038115095a 0xc2c185650aea) (w 0x19ec05e85230a4a 0x244041865901f6 0x1c5444a80f5011a 0x1f4431e881d0d3e)))) (q (q (q (w 0x5442ad88a90a26 0x196407d867a811b 0x2340b8c083017e 0x1abc229889501ea) (w 0x13040fd896909e2 0x144c3e887b10c32 0x1aca046c1c50ede 0x8762d089a30776)) (q (w 0x2a9c1b280fb0cf6 0x1d9c28987d1011a 0x1db42cc876b09c2 0x1a7c3b187450ede) (w 0x199a046c1c50e2a 0x198a292c4c111ae 0x235c32145658fda 0x166646b865e8b07))) (q (q (w 0x16863338ad71061 0x25aa357c8d70cc9 0x1662053c895014e 0x1f442788565087e) (w 0x1ec428985250c32 0x15962708bd10d5e 0x2fc0e1823d1539 0x3d425781610172)) (q (w 0x1f44454834b033e 0x144c2ad8895103a 0x199433384c10c7a 0x3d21a5c36b0c86) (w 0x1f4403f83031202 0x1d3c1b78513112a 0x1a643a3870f0cee 0xc0e2b2834b0caa))))))) (q (q (q (q (q (q (w 0x15d400180911129 0x9ac08481e703a6 0x156c4548903095a 0x2fc27085991442) (w 0x160c07a80bb017a 0x20743e8896909e2 0x18f428985250c32 0x197a084c1fb0f62)) (q (w 0x1d643c3867f12fe 0x424357434b9126 0x1f64422821c8213 0x191432d864f06ca) (w 0x190c332866706d6 0x2f1a084c10906d6 0x3d458189a30776 0x1fc422862906de))) (q (q (w 0x22543ec87b1014e 0x1d1c38786770ea2 0x42432a87530d32 0x23407f810100ff) (w 0xdac333408d89ba 0x42659f8894814f 0x2f8407a8583017e 0x23210ec7d9108a)) (q (w 0x5c407a408d848a 0x5c63ec8845112a 0x7143a2808d0dfa 0x404046821c86cb) (w 0x26a2046c36501fe 0x8fc59e436588e2 0xe0a1b7cbbf0482 0x2d2a1ddc3fd0b72)))) (q (q (q (w 0x1e4c3c7878b1656 0xd943a645258e12 0xd963a9874b0e9e 0x1d722b2ca9d0df1) (w 0x31c3434583933a 0x1a6c1b589688b33 0x1aca327c64715ea 0xab41dd46558cd6)) (q (w 0x1abe0cb83fd0946 0x19640418b550fb1 0x2b723f6c745154e 0x1d82480c4b312d6) (w 0x247c3424903977a 0xc0a4bfc6650ea2 0x226c359499d8486 0x1d8244dc76d0ede))) (q (q (w 0x211432a89a99776 0x25bc34249e18fb2 0x21144f089f18ebe 0x234121889b0fb2) (w 0x19043b049e1838a 0x1d0a503c6670e16 0x1d7a3f2c6f90fca 0x190633287090c82)) (q (w 0x1ab43c4830b0e0d 0xd8430584f10e4a 0x1acc26083a307f2 0x2b7c5298a070617) (w 0x18640cc84e10b8a 0x1f6442287b10c52 0x844110864e940f 0x123c50386408c9f))))) (q (q (q (q (w 0x27843f2830304a6 0x2340e287ed128e 0x11e2181c7d9108a 0x272c59e81c9029a) (w 0x34412785010752 0x226c37e84c10d66 0x1db43b7876b0eaa 0x1ec431487150d3e)) (q (w 0x1d845a1878c8753 0xd94529830b0e16 0x21c2e2825b032a 0x18a430c819909c2) (w 0xea431e881d0f62 0x23411182650326 0x6560e289e10606 0xdfc1be85b50e7d))) (q (q (w 0x138423d806105fe 0x1e3c395877d0446 0xa5c0b5878b0617 0x654384875f01a2) (w 0x66413281930752 0x88c4f0808d038a 0x27043a241958606 0x28ac4ee4303838a)) (q (w 0x11c43b484e10b8a 0x1ec431483658a02 0x1db43b7876b0982 0x159a1d4c195038a) (w 0x1cba247c241047e 0xfec1d187ab0d66 0x11ec08f806106fe 0x1eac1fd46418446)))) (q (q (q (w 0x226e030837f0fdb 0x19043be872b0ace 0xea44ce8241047e 0xea60ca808d0332) (w 0x96a4cec24f1679 0x9940c98087156a 0xea418181950332 0x94c10e4087811a)) (q (w 0xea4043821f0c9e 0x1dac2608364810f 0x1ec431481c50ede 0x21c0ca81990c82) (w 0xc2c2924195811a 0x23404383a90332 0x21e0ca81c50eda 0x65608d85d715bd))) (q (q (w 0x26240c9899d0cf5 0x1f64108884504ca 0x196437e896b0106 0x1db43b7836f154e) (w 0x159a10ecbbf0e8a 0x20c55a8bcd1612 0x1fc5bd824f0c8e 0x21c0c9808d177e)) (q (w 0x156c41681c5043a 0x193a03fc08d010e 0x1fc4a082650d5e 0x21c04681c5043a) (w 0x876422898880ff 0x2e343ec867b00f2 0xdbc59e86fd049e 0x88c1328193177e)))))) (q (q (q (q (q (w 0x159c32a86b68607 0x26a21b2c23f0617 0x1a121b7c72f0fda 0xdbc32a87091312) (w 0x7dc5c68079016e 0x21143fd825b024a 0x9940c983650fb2 0x88c0e28303177e)) (q (w 0xd96046808700fe 0xc0c1b2824f0615 0x88c1328193038a 0x2340438bbf00fe) (w 0x11bc0ca85fe80ff 0x1d9c300881d151e 0x2cf427087b10c7a 0x7140cc876b0dfa))) (q (q (w 0x122c1a489f6810f 0xc2e28683fa8607 0x1d6a181c30307f9 0x277c1f487e913ae) (w 0x25141814349958e 0x1f9418581950692 0x1f64416881d108a 0x138408f855b0c7a)) (q (w 0x27c20cac9470332 0xdec0ca87d9108a 0x94412a808704ae 0x65603f808d048a) (w 0xc0e3ec8845165d 0x1bd4181882311e1 0x654030837f10c6 0x9540438257023e)))) (q (q (q (w 0x23403f8251048a 0xc0e4fb83f8832b 0xe8c18143498782 0xd245d4830d0242) (w 0x1e944d588570616 0x65420289c90ace 0x91412a8257010e 0x21e046807f04a2)) (q (w 0x2ea20cac7e90f15 0x5ac14b80c706f6 0x2f3c4e487a51646 0x2efc59e824504ae) (w 0x7140cc808704aa 0x1fe046807f04a2 0x1d9a043c471151d 0xb1c4ee408d951e))) (q (q (w 0x1d341b586608607 0x1fe26e807e8617 0xd2654786050c15 0x1b3426084710c0e) (w 0x212436986d10d9e 0x1d21b2c11d036e 0x25c40987ff06ce 0x83c545810306df)) (q (w 0x6ac0c282370486 0x46c315813d1552 0x7ec03f84e106ca 0x291c30543a98442) (w 0x1b3454f84c108e2 0x1b4c36886cf0daa 0x3c606080f08a4b 0x1e2c238893d1245))))) (q (q (q (q (w 0x83a2ffc7930f1e 0x6ac11b83998732 0x3fc12d8525027a 0x13841b283a9163a) (w 0x46c08e807f03f6 0xa344af43658442 0x2c241a982ff0d8a 0x20c30586191066)) (q (w 0x138432486cd06d6 0x18ac36184c10202 0x6dc42486d30da2 0xea61b2811d00fe) (w 0x20b45708305106d 0x221a292c0f70a9a 0x1e459f820f0386 0x28ac5538bd30a4a))) (q (q (w 0x96c0f180fb009e 0x6ac554816102f2 0x474315813d035e 0x14962e282210236) (w 0x4302c13d109d 0x1fc29280ff04b6 0xea41b2811b023a 0x1804043436589c2)) (q (w 0x1dbc3b587690ece 0x1ed21d4c8df0f62 0x19ea292caa713e6 0x1db43aa86fd12c2) (w 0x181e46f876f0e8a 0x23ea320ca2b0a71 0x14962e285251456 0x1304238836b0691)))) (q (q (q (w 0x1abe00189ba8cab 0x100423885f3151d 0x12cc48088548be7 0x1d2c1b5865e8d9b) (w 0x13044bf875e8d9f 0x195438146d19206 0x1be438587090e0e 0x259232ac7050c9a)) (q (w 0x11c42bc8667017e 0x1e3236aca8f0f7e 0x2a3c3df86d510e6 0x1d4a28fc51f14a6) (w 0x1b3c5478471014e 0x2592053c51f0616 0x29c3a7866314b6 0x180430c8629108a))) (q (q (w 0x29e32a87b10fb2 0x1bec1478a2b0ded 0x1864419868906a6 0x2cfc1b584c10c16) (w 0x1c2c38487070e06 0xc2e2e2864d0df2 0xbfc3688a2b0f51 0x1ec43ec8619108a)) (q (w 0xd2a28fc5c50f7e 0x13e439c874b1456 0x171428f87851126 0x210c51585828697) (w 0x152c39e880d10ae 0x1a0c04189651096 0x1e443a7866314b6 0x17141a587830f1e)))))))) (q (q (q (q (q (q (q (w 0x19942c686668697 0x13e41b58bc689f3 0x1ec431483f70746 0xc2c1a584f986c2) (w 0x19641dc867a8617 0x1a7c3b7876d0ed6 0xd2e55388df0e2a 0x93c12988d70c8d)) (q (w 0xea61d480fb16f6 0xee612081790319 0x147e2e286410c0d 0x93c12985251679) (w 0xea41dc851f01f6 0x1fc31584e10b8a 0x182c5a243a986ca 0xdac280862f0f42))) (q (q (w 0x1adc5be864708e2 0x904591869b15ea 0x2edc341451f847e 0x147c05345258cc6) (w 0x9041dc88e2814f 0x1714053830b047e 0x3fc08084e1014f 0xc2e03f83650752)) (q (w 0xdba1b2c2430205 0x2aa411b820f1516 0x2b54575813d0356 0x90c130825f0002) (w 0xdbe185807f06ca 0x18a43b78bd90ed9 0x6121d4c7b114ce 0x2aa40f1804f15da)))) (q (q (q (w 0x43409e88910356 0x2b54081824f04a6 0xdbc00084e104c2 0x160e185825f00fe) (w 0x25c03ac0751025 0x6bc554820f03c6 0x19065b781ac8c0f 0x1b422782810641)) (q (w 0x11b416380df0942 0x12403a85c5012e 0x50c1d486410352 0x7dc469846f0c0e) (w 0x138424f819704b6 0x1a4c5d185b080eb 0x5840f18079012e 0x6ac0d78aa9041e))) (q (q (w 0x25c10680b2812f 0x7c40fb807506c2 0x23bc24f819704b6 0xdbc000858301f6) (w 0xc2c03f825f04c2 0x13c2c982ee80eb 0x8dc1078a8b0c6a 0x12840d58aa90896)) (q (w 0x1384302813d1122 0x6ec56a825f15d6 0x434105887a812f 0xbbc52884a08167) (w 0x2aa423081e3009e 0x2a5a0d4c1ab035e 0x174c227895d1132 0x1b44280420b8942))))) (q (q (q (q (w 0x1ec43ec8629108a 0x13043de859a8643 0x26c428285010746 0xea62d0875286df) (w 0xea2190c36f0641 0xdbe3a9866706d6 0x40bd84610642 0x13a190c46f00fe)) (q (w 0x82c19081ad11f2 0x65c46981a90286 0x138447785c5093e 0x40dd809704be) (w 0xc2c03a80ff0202 0xee428f407580fe 0x82e2e281b70353 0x90410882211789))) (q (q (w 0x2a9c105894104ca 0x18bc1b389588417 0x2cf41f88af50826 0x8fc1dc884716fa) (w 0x88c1328241036e 0x8ac31585c50416 0x1fc03a84e10486 0x19ec10e86fc8417)) (q (w 0x2e3403c88df0fb2 0x8760d9834b04b6 0x2a9c185c6cd17a9 0xc840a281aa8643) (w 0x96c1088223031e 0x51610e894104ca 0x2df457a87bf0825 0x6dc0a28aa7049e)))) (q (q (q (w 0x1efa10ec4e10366 0x2cf457a841306ce 0x87459b824f17b6 0x5140db81b309c2) (w 0x94c111864e843b 0x51410e894104ca 0x1d403f862b0416 0x82e03f8000828b)) (q (w 0x2c8c23888d9151d 0x2df42e284130772 0x13840c9823f036e 0x212410581b715ea) (w 0x87603f8193047e 0x2b4c56684e10351 0x99412082230442 0x6a603a807f043a))) (q (q (w 0x427081b7014d 0x2c2a053c14500fe 0x104c3238b7d15ea 0x6dc053824f16f6) (w 0x1fc00084e10366 0x24241bf8440814f 0xbfc3d483fb07fa 0xd845d787b10c32)) (q (w 0x4945c6807907fa 0x159a10ec1b304b6 0x21242098af50426 0x51410e824f17b6) (w 0x427081b3036e 0x1d4053807f0352 0x51427c830a814f 0x29c13282230422)))))) (q (q (q (q (q (w 0x2cd2053c4e100ea 0x2efc00081bb1282 0x6a60de8aa4828b 0x1fc03a80a7028a) (w 0x2edc33f407589ba 0x1fe3a587030cbe 0x29e3a785250e0d 0x6ec4778aa511a5)) (q (w 0x10ac0108a228427 0x88e5ef8b3c843b 0x2bd4279843f1689 0x296c55d430b96fa) (w 0xd2e05f82308643 0xdfe37d896f0ce1 0x82a03ac4e300e9 0x91403a420b89c6))) (q (q (w 0xf3e1e783f68753 0x45a1f8c3d707f5 0x2edc3234117836e 0x94420287a51392) (w 0x29c463807e880b 0x29e4fa829280ff 0x104e03a82570205 0x1f8418281710e89)) (q (w 0x1f64422898d0752 0x5c61d4841301f6 0x2c221a4c46f0691 0x70c1cc40f181e2) (w 0x6ac0b08109045e 0x8441308405027a 0x144c422853700fe 0x40407f82550fb2)))) (q (q (q (w 0x5c403a820b0752 0xdac5f1864280ff 0x4245b885508213 0x3fc080807f0aca) (w 0x99203fc3a902e2 0x2aac1114109836e 0x1fc128820b04aa 0x2a8c5d4417180ea)) (q (w 0xfec3d283a30782 0x159c3ec85c904ae 0x2aac34d84dd1392 0x1fc0b8825504a2) (w 0x1fe10583a900ea 0x1fa0b8c1291585 0x2bbc08b407f89c6 0x29ac56a8251021a))) (q (q (w 0xea403f820b0376 0x2aa203ac4e100ea 0x35440f407f827a 0xc1c1d185e881ab) (w 0x2d92105c3a1073a 0xf341cd417b82f6 0xe6602485208447 0x1eca1d4c28f0e7d)) (q (w 0xea43c243cd851a 0x1fa1d4c68906a6 0x63c47f407f8372 0xb8449944059256) (w 0x1ecc177827f050e 0x6e409e81aa8827 0x1206240899a88c3 0x13e64828a9109a9))))) (q (q (q (q (w 0x2b8a28fc8250e61 0xc445c145258802 0x154615888808623 0x1d320e4c1c90259) (w 0x11c43e5458387d6 0x1cca2e9c51116b2 0x160a2f4c3e707da 0xfc2302c0bf129a)) (q (w 0x19dc3a983f181fe 0x174e21f86050ba6 0x5ac200888b10bd 0x5b42e9874e8c0b) (w 0x181437c45d38b06 0x160c1f586a10e96 0x208443484e103f6 0x175c41080051792))) (q (q (w 0x12c47988ba8c0b 0x208400286050286 0x74a302c2450287 0xca402f89e90aee) (w 0x12ac52b89f903ce 0x1884308863109e6 0x3842bc84710c5a 0x1d3c200843f0c0a)) (q (w 0x14441f586a10e96 0x50c115838503f6 0x74e27084dd0b06 0x112c11f82410011) (w 0x217c12285c30a76 0x9ec0a1886f03a6 0x264a0a1c82109c2 0x8ec12484d50502)))) (q (q (q (w 0x21bc5cc850f0d2a 0x2084572814283a7 0x79e31686208287 0x2bcc21f860b08e2) (w 0x1dc43ba87790efe 0x13561b0816d126a 0x1ce22bbc3ed0e6d 0xfb439e460587da)) (q (w 0x21d427181428c0f 0x18461f387588287 0x1d5a310c3e70ec1 0x48c5d0462b87ce) (w 0x138c0a1462d8832 0x18c61f686968287 0x1a72320c3ed0e81 0xf9c3ae464f87ce))) (q (q (w 0xb961a482e48cab 0x1d421a4c3e70d89 0xfac3ff4697913e 0x1b161f5874a8d3f) (w 0x174a366c3eb0e9d 0xfac3a886f90802 0x174e4348583048a 0x3841f589d30ea1)) (q (w 0x1b342c184dd0ba6 0x95424545d38d8a 0x95408b80128d9f 0x1b3c287869509a6) (w 0x8f447b81d289a7 0x202c43c80d903b2 0x134c43a816d1042 0x2084405886f1732))))))) (q (q (q (q (q (q (w 0x1a7c43a816d09ba 0x25ea0e9c5d30286 0x11c40ecc43f151a 0x1e5c2de44d38802) (w 0x27e41778629051a 0x174e20087bd0746 0x10042e982b103b1 0x38423883eb0ea2)) (q (w 0x1374410858303a6 0x1a7c36686c510ea 0x2e643de41d38286 0x1a7c0e982c71456) (w 0x21d426e85c50286 0xef419141d39042 0x7660b683a1073a 0x21d400682c90086))) (q (q (w 0x74e41081d309ba 0x74a2e9c3e70eb5 0x113415741d389c6 0x1b3e1f6873e889b) (w 0x2a3a368c3ed0e75 0x1d7a2f0c87d0bc2 0x5432746d587ce 0x65c4fb47318022)) (q (w 0x1b2c24547338782 0x202c1e089f70e66 0xb8443f46cb82da 0x13740ec4771850a) (w 0x50c34f82c90086 0x45c08641d990ea 0x6ec12282510f53 0x13743998a5510d6)))) (q (q (q (w 0x50c1e083f7125e 0x5b413d886f10f2 0x265a3e5c87503a6 0x9ec437890916ee) (w 0x13452547e190ea 0x1eac5bb8a1e8fcb 0x21e41fe83fb1212 0x21d40b6827b10de)) (q (w 0xef43f2828a8f57 0x9ec43c87e107ee 0x1f96437887502da 0x50c3f2804d11e5) (w 0x74c3e581d9001a 0x25c10941d990ea 0x1eac3f083f70786 0x5b40e988750f96))) (q (q (w 0x694250409783b2 0x23cc4ae846d14a2 0x7642eb809716ee 0x25e43a81d30286) (w 0x50e1b983770065 0x74e1778357072d 0x7662c9841b0a75 0x164e40a841b0b85)) (q (w 0x104c14c893305c6 0x25e27180968b87 0xb1c0ec82ad0a75 0x25c41047ab9212) (w 0xb1406d839c812f 0x25e271809681b7 0x18c2162c31d120d 0x1bda318c011002a))))) (q (q (q (q (w 0x138404b47cb87da 0x1f961f586f8812f 0xfb604b83ed0db9 0xe5a318c00b0c61) (w 0x22b450b830703b2 0x190426084f50c32 0xddc1b085110bde 0x85c2bb8631126a)) (q (w 0x5b41fb83791186 0x1b3c36883ed1042 0x40446147ed8c0a 0x208e1f6816d042e) (w 0xd6430389bf113d 0x5b41fb87ed06c2 0x208426f86050d9e 0xd644ff47ed8da2))) (q (q (w 0xfdc0b6893513ee 0x15dc0b687ed0c82 0x1f9a3f6c8210c62 0x1fb41fb893506b2) (w 0x5b441085770c62 0x9c415e89348fcf 0x5b40e98b310fdb 0x137c15e84d49067)) (q (w 0x14d629a80ee89ab 0x20cc41284d503a5 0x1fb40e948338fce 0x1f9c0b688331056) (w 0x25741ab87c083a7 0x5b41fb87e703a6 0x25c1f586de83a7 0x130428885009067)))) (q (q (q (w 0x20dc237821a906f 0x1304278861b1086 0xfac468421b8a22 0x2054210843d0436) (w 0x86e07083610fc2 0x85c42188370cc9 0x10f424a87ef0c06 0x228415180250876)) (q (w 0x11c420788330a22 0x1a5a24ac5830d9a 0x1254362860387d6 0xd8434f821b0d9a) (w 0x21bc40588251302 0xfec0e9858301c2 0xac43f3887702da 0xfac062421b872e))) (q (q (w 0x86a34bc097092b 0x86e0e98697120e 0x10ec1798aaf0b29 0xaa4156806900d6) (w 0x1eac30186cc80d3 0xe0c15880690d8a 0x86c19b832310fe 0x20944c083610d2e)) (q (w 0x21bc0b687e71016 0x74c2c1840f01c2 0x1f9c5bb8a2c80d3 0x96412480dc8437) (w 0x9421d84490012 0x25c27288a10546 0x1a43658733081e 0x74c437816d0436)))))) (q (q (q (q (q (w 0x125212cc39b0fce 0x25c12c869f120e 0x9663f381d30f9e 0x226417981a71501) (w 0xcdc1c182ad0552 0x103c03486cb04b2 0x209404b89810436 0x1f9c0e9880b10de)) (q (w 0x1a60b683f702da 0x1bc437784d30dd1 0x69e04b86ed0dd6 0x1b820e9c3eb0af1) (w 0x24ca10dc09707ce 0x186c42184df1182 0xddc45c821709ea 0x14441fb836106f2))) (q (q (w 0x86c315887502da 0x96603486d50982 0x11c426081e70c15 0x1b543088655087e) (w 0x5b412c84df0c12 0x79e03485d310ea 0x96613882bf1269 0x24cc137847f1269)) (q (w 0xddc12c87c705de 0x11c17242a387ee 0x5b41fd816d01fe 0xd24178804908d2) (w 0x1e5c49a887d0266 0xbbc30c8731051a 0xd8412c860b10be 0x86c315887502da)))) (q (q (q (w 0xf9c37d40478bd2 0x171402383f6857f 0xa8c32a84df0c22 0x18ac2f4887502da) (w 0x18840f386d50982 0x40445c404780d2 0x79e10d816d042e 0x5b40a1826f0825)) (q (w 0x4c0f285548287 0xa4c0d981b70b3a 0x105423981610356 0x12c22a845b0c9e) (w 0xbbc17982b10582 0x4dc14683490f66 0x16f416581290266 0x1e5c44e87950856))) (q (q (w 0x195447e843f0c32 0x137c30884010286 0xfdc1fd836103ce 0x1b5431588751572) (w 0x11c10d85e905ce 0x50e03485d302da 0x7f2151c00b0e61 0x5b41fb837306ee)) (q (w 0x18ac02382a30286 0x136c023c06910ea 0x85c0808b2080d3 0x11a0a1c83302da) (w 0x1fc436642c189b2 0x50c16086c50f56 0x160c410816d07f6 0xb061b0806901c2))))) (q (q (q (q (w 0x1f3c3de885f0d3d 0xb041fb42e59042 0xe5401942c182da 0x209441584d907f6) (w 0x5b416083f7008e 0x102c07489628067 0x136418c84cd10ca 0x1b3441e883281d3)) (q (w 0x1a7c5b1849486e7 0x25c1b988690096 0xbcc0a18821008e 0x3a414580330552) (w 0x13643e786c504f6 0x25c1fb83fb06c2 0xb04023882b104a 0xce034882102da))) (q (q (w 0xcc0348b7705c9 0x11c26d88748067 0x208c1fe40338066 0x3aa034c16d008f) (w 0x13fc099846f130e 0x186c3cb88430856 0x261421e84f30c32 0x15dc01983a30a22)) (q (w 0x27e2074c64107da 0x1004074860713b6 0x144426084df0c0a 0x1b441e086410746) (w 0x1a4367816d0066 0xefc3188577126a 0x11a034c03302da 0xcc1df8631126a)))) (q (q (q (w 0x13fa023c57702da 0x144424c846f0c1e 0xd02074c0330746 0x13cc1af862300f2) (w 0x4cc074843d0556 0x186a160c3ed0a22 0x239421e84f31436 0xe8c28882c101d6)) (q (w 0x3aa160c4c10066 0x108c21e80e911ca 0x22b43d084ab09e6 0x11bc27f86290c5e) (w 0xb04183839108ca 0xef414583a30a22 0xefc3188577126a 0x5b41e086410982))) (q (q (w 0x1f541f640e98066 0x2c7c07685308583 0xb0407581790f96 0x13fc237846702c2) (w 0x15cc2c085371086 0x10fc27986230c36 0x137c30280e90c0e 0xe8c28884c1081a)) (q (w 0xf0432083ed0d9e 0x5b4019804700d2 0x24d41378870808f 0xef41df83f506ee) (w 0x85c37340699662 0xddc1ad863910e2 0x25c0b683f506f2 0x6ec575821281d3))))))))) (q (q (q (q (q (q (q (q (w 0x112c01180eb809a 0xe44164853b06be 0xa6448c895d05e6 0x5b401983c30782) (w 0x9bc4ae40ed9662 0x2cc407685930516 0xcc1de83bf0782 0x2ab431c40ed82da)) (q (w 0xbbc15881a7042e 0x137c1de828b0532 0x5b41df83c1138e 0x40432e4213881a) (w 0x84c37382170583 0x3a41fe80ed1166 0xcc1de809709be 0x3aa074c04702da))) (q (q (w 0xf0c1e089850896 0x22cc26a82ee81d7 0x137c2e289c706b6 0x5b41df83c100d2) (w 0x5b2034c033008e 0x3ae598803301d6 0xef41df8b310516 0x137c459816d0066)) (q (w 0xd7c179802312ba 0xb2403482990722 0xefc598828b1232 0x22cc0b68033077a) (w 0x23544fc40ed808e 0x1dfc3be87750616 0x49408f81230ef2 0x58451c85fe8427)))) (q (q (q (w 0xabc21e81570356 0x29a172c1b70a22 0x81c2de80bd026e 0x1f442c0892901de) (w 0x96a053c5fd0bee 0x29c22d8161047a 0x1e1c3c886870802 0x1e4c3c686b50e5a)) (q (w 0x113408e811b05ca 0xf0c1e083a3009a 0x274028816d0066 0x84c14582e7012e) (w 0xefc28883a30782 0xe4c158816d077a 0x8c4ea80790066 0xbbc16488b305e6))) (q (q (w 0x245408c844c80a3 0xd1c02881a6813b 0xd7c011809d0562 0xbbc1c882c905e6) (w 0x84c1de828b0532 0xf04074840d138e 0x22cc07685110746 0xefc034804709be)) (q (w 0x11e26d803302da 0x5b4023814307f9 0x13d410b863880a3 0x5b428883611302) (w 0x10ec0e18b7880d3 0x13cc34b843d047a 0x11640b0806900a2 0x18bc2c0889d0f42))))) (q (q (q (q (w 0x11c427f86330c52 0x27ac15883930d9a 0x2574177840f0b06 0x144427281d30536) (w 0x38441983a3012e 0x21bc14588210782 0x5b401983bd077e 0x132034c04710f2)) (q (w 0x276520846d034a 0x29e0e18b410409 0x85c02889810c71 0x21e4019816d077e) (w 0x146023883310de 0xe6443481330bc1 0x20cc146829d0d3e 0xefc437828b1042))) (q (q (w 0x21e40b68033077a 0x3a602386cd0d8a 0x3841d185110a09 0x11c0b680330782) (w 0x2ab405384bc81db 0x16043d084f3097e 0x25c28886330c5e 0x20cc4378879077e)) (q (w 0x144034803302da 0x5ac3f240a7808e 0x2443481d70afa 0x3ac0de81bb1682) (w 0x1b144198097155a 0x70c1648a4b0b06 0x127c28184bf097a 0xe8c22580ed08de)))) (q (q (q (w 0x144421e80a701c2 0x261415582ef0722 0xefc437828b0782 0x20840b68879077a) (w 0x13642e68033008e 0x29c49140eb80d2 0xe8c074831f014f 0x1364362843f0b9a)) (q (w 0x3ac366847100d2 0xf0402380e10b06 0x29a074c03302da 0x10fc07482ef0722) (w 0x160c2e680eb0d9a 0xcc1e080e10746 0x1364362816d1042 0x132053c04700d2))) (q (q (w 0x12dc1d080430376 0x217c47984a1013a 0xefc145895d0556 0x1a405382c7077a) (w 0x21bc41088790066 0x18e204ec16d008e 0x13ac0628aad1242 0x1e5c02186190d3e)) (q (w 0xffc25b84290742 0x27436689c7087e 0xb1c4ae885f051a 0x14426c86c5014e) (w 0x21bc1e083bf012e 0x11c41088790066 0x169a023c06902da 0xcc2e187c705be)))))) (q (q (q (q (q (w 0x11c31585e910ea 0x104c14c881880a3 0x17a4019816d00a2 0x21d426f82a30c56) (w 0xf4c4a74051808e 0x5b44e986211032 0x18ac2f488750066 0x195402385d30546)) (q (w 0x137c30886d500a2 0x1282028c04710ea 0x1e84279843d04c2 0x11bc26084ff0c5e) (w 0x144440c89fb0c42 0xff40f380330746 0x18ac20685c1126a 0x5b42f488750546))) (q (q (w 0x3fc5424069808e 0x24d404bc3fd0066 0x21d40b682a30c56 0x69449b409d808e) (w 0xbcc04e8aef11fe 0x24d403482810532 0x18ac2f4816d0b82 0x21d420686d50546)) (q (w 0x79c51b4069808e 0xbe4260844107fa 0x5b428888190c42 0xa8c31580330746) (w 0x2760238655087e 0x5b443a8377012d 0x91415f4097808e 0x11c10d81331466)))) (q (q (q (w 0x1e445340a78b02 0x21d40e68b1f095e 0x119a070c0470436 0x3ae0bc80e98a1a) (w 0x29c1a480e1057e 0x188c30c8581115a 0x11c36a851109e6 0x2c7a070c033087e)) (q (w 0x8bc2c388070102 0x26dc31c80e902c2 0x25c01982a30c56 0xff40f3821b039a) (w 0x144034809d06ee 0x18440b686d5081a 0xafc023887509be 0x129c3cc40e9808e))) (q (q (w 0x4cc05385eb0856 0xd22053c0470436 0x38407480a701d6 0xa641fe81e7012e) (w 0xcc0b6809d06ee 0x10fc20686d50bd2 0x184402880690caa 0x136c023887509be)) (q (w 0x104a019c04710ea 0xc7453a404786b6 0x1a60bb86c080a3 0x25e13288a51189) (w 0x60a04ec47d0145 0x1e42051cb1f10a2 0x1d82053c51b0a2a 0xcc44a40e18b32))))) (q (q (q (q (w 0x3ae17d86fc81d3 0x2d1a076c84309d9 0x81a077c16b0066 0x1ec20a1c215025e) (w 0x26843b5416d8066 0x74e01987b4834f 0x3ca084c2270211 0x2ba0f3c0331052)) (q (w 0x1cf2057c0730132 0x146c3c442138a36 0xa8e28d875c8437 0x2cf215fc51d0e69) (w 0x14743b442e58a3a 0xcc000816b0617 0xd2628d87828683 0x2062118c0d10461))) (q (q (w 0xcc1f9437386ee 0x19c45a9837e8723 0xff21c9c6fb0e16 0x56c22843e786f2) (w 0x1bdc075870687d7 0x1cec5a8845681d7 0x69c3b743ed8e82 0xf561ea83fc834f)) (q (w 0x3da1f9c177021d 0x14b220ac0331052 0xcc187442386da 0x113623e8986861f) (w 0x3da079c03301e5 0xcc1a740f78066 0x3d601980f4869f 0xe2a1c6c0330719)))) (q (q (q (w 0xcc1c4438b8066 0xd4e01983528713 0xd421aac03306a9 0xcc17543518066) (w 0x1146019888e85d7 0x25aa22bc03312ed 0xcc4c444698066 0x1256019859088e7)) (q (w 0x25a2253c0331389 0xcc28944ab8066 0x1336019855a895f 0x1f62269c0331355) (w 0xcc31e44d58066 0x13d6019898e89db 0x273227fc0330e35 0xcc4cf45058066))) (q (q (w 0x601980008a23 0x482289c033147d 0xcc3dd41218066 0x14c601987be8a5b) (w 0x26ca29dc03313c9 0xcc59745558066 0x15de01986b28ab7 0x179a2bec0331395)) (q (w 0xcc5a745838066 0x16460198b728b0f 0x221a11ac0330469 0xcc45e45998066) (w 0x676019819c8b4f 0xa5a2b7c0330add 0xcc5d842978066 0x170e01986aa8b83))))))) (q (q (q (q (q (q (w 0xcca2e9c0331735 0xcc29f43338066 0x71601981c48a7f 0x17722f0c033118d) (w 0xcc50645dd8066 0x51601981448bcf 0x26b2259c0330965 0xcc03a45e98066)) (q (w 0x17ae01987fc80eb 0x3c21d4c0330751 0xcc10540f18066 0x82e4a584d48067) (w 0x127c15382e112f9 0xac44b3838c8bef 0x21842e545fd923e 0x180e4de83528bff))) (q (q (w 0xd422ddc5bb069d 0x1f4407b46059322 0x182606385828c0f 0x46c0ac848d0945) (w 0x1c14544867082b3 0x52a305c6fb0dee 0x25cc33f414b804a 0x6b2307c65f0e06)) (q (w 0x25ba308c1ab1726 0x19dc37c8627101e 0xc341c9461b8e86 0x2fc07a43938df6) (w 0x188e49f80f68c43 0xca6194805d11b5 0x14e19a805311b5 0xcd611382250acd)))) (q (q (q (w 0x81a313c7d1095d 0x210c269462b8812 0x18c604180f68c5f 0xc3a319c2a912b9) (w 0x67c000430f861a 0x18f641383528c73 0x3d2320c82f06a9 0x20c2327c5cb0fa2)) (q (w 0xb3a32ac2ef051a 0x2450042cf85be 0x12456d400f801e 0x20c0c181030a) (w 0x31c1c741b18362 0x175c53f42df861a 0xf04513438f897a 0x9de13b834e8cff))) (q (q (w 0x2af234bc5a905d5 0x72234fc48708fa 0x1c8a02dc05b006e 0x13bc13b41c98f86) (w 0x9de200828f0bc6 0x3d2262c3c10989 0xac417544ef8172 0x1aae0e685c28bc7)) (q (w 0x2d5c381856f0dad 0x1b165a080e88d67 0x169638485a50df5 0xd42365c025009d) (w 0xd52366c36b0106 0x16042574355937a 0x18be31785008d9f 0x1b4626a884501e9))))) (q (q (q (q (w 0x13a36aca2509a5 0x1c6e448813d1552 0x99229dc0c10a75 0x1cb60bc81bb1506) (w 0xfea398c92d15d5 0x1e663fd879787a2 0x1ec611f82410d35 0x18ba3dac91d09d9)) (q (w 0x6aa3ddc4710a2e 0x11ea0a5c1ad0296 0x1c443a281011136 0x25bc3a183050e92) (w 0x1f445a082430cee 0x124428b84af01d2 0x9143a9447b818a 0x11ee062847b0f7f))) (q (q (w 0x3120f0c06b03c1 0x25b425747cb848a 0x80a3eac1610f9f 0x2dfa367c1330d9e) (w 0xff455347d9844a 0x1f8628b85e106c2 0x2f1c23481c7065d 0x1d2c26c87510af2)) (q (w 0x160431482030fc2 0x1c3c34c84af02da 0x1d4c28b82110dbe 0x1ec412f814d0f96) (w 0x11ec06282410fb2 0xd841fc8aa6829b 0x1d442bb84690746 0x534099874b09b2)))) (q (q (q (w 0x31412f82410fb2 0x11ec10886c30dbe 0x1fda0a6c7cb0ea6 0x8ac42342038746) (w 0x1b12197c0c50332 0x1ec43a98b1d0a2e 0x6641158847048a 0xc143a280c5029a)) (q (w 0x11ee07e8798829b 0x31419783db0f61 0x1a66272814d0e9e 0x5343a7809b081d) (w 0x85c255409b8b8a 0x18be28a862e8f33 0x1ec44bc846f0af2 0x17140a6874f018a))) (q (q (w 0x278a04dc09b0ea6 0x158447f40b5816a 0x1b0c04d814d0e9e 0x15e428045618d32) (w 0x1f5436145798ea6 0x11bc2bc47d58d32 0x15843ea84670af3 0x5b425786290ae6)) (q (w 0x17407a409b8136 0x4c40b281cf11d2 0x1a6c0f281a10256 0x1d1c0de81bf033e) (w 0x5343a786df0e1e 0x12bc3e885730ea2 0x1a6436184cd1152 0x1742bc849e80bb)))))) (q (q (q (q (q (w 0x1d340a6874f0ea6 0x91404d816d0c52 0x15bc3a5405d818a 0x158622487b08137) (w 0x3dc4b78b691681 0x1a6649484cc8af3 0x1f56467848d0ee1 0x31402e85150f7d)) (q (w 0x1efe0de849e80bb 0x3d407b808f1605 0x145431385788fb3 0x26a2bcc7cb0ea6) (w 0x145436f87b10892 0x5343a787cb0ea6 0xe044a1409b818a 0x2d0418f8319163a))) (q (q (w 0x15e4074874300f2 0x9940bc82370816 0x11240ae844b0c22 0x211c3d8823f0486) (w 0x145402e822b0e22 0x5343a787cb0ea6 0xe06062809b0002 0x1d3c06285610e95)) (q (w 0x2e042814561829a 0xcec33b86290736 0x135c285824302da 0x45ba86110476) (w 0x1f2c3a985150136 0x12fc062814d0e9e 0x1584210838103f2 0x31634c842a8137)))) (q (q (q (w 0x23420fcc1bb0001 0x1b0c2b7805d094a 0x1d4c28a86df065e 0x12843a7405d8f96) (w 0x17602e809b029a 0x1bc204dc0bf0a7d 0x127a0a6c6ed15de 0x1bb437882511566)) (q (w 0x2197c51b0a2a 0xad40638589090a 0x1bac36b83f10cde 0x24d41c1433b88de) (w 0x25d41fb83371132 0x1b7419d86e1104a 0x53458e82450dce 0x94455982550c26))) (q (q (w 0x146c376848710ce 0x1454378832f0a1a 0x1ae405c85888677 0x17dc56482b110ca) (w 0xf6c0ab82a70516 0x22cc2508899126a 0x121c286833b07ee 0x534375832f08de)) (q (w 0x95436b8ab30c26 0x1bb4378824504a2 0x1b9c433851b0a2a 0x11e26f8046829b) (w 0xcbe07f8b9f0cdd 0x10ea19dc0bf0da1 0xaba1c0c4d9081e 0xfea157c81907ea))))) (q (q (q (q (w 0x180c26a43f5867a 0x1552242c28f081f 0xf5c05344d78982 0xf04053455587f6) (w 0x1c9c1b980a68ac3 0x17f417745798ef2 0x20644db82a90cc6 0x1d74502874f014e)) (q (w 0xe8c2b085790d06 0x1c9c1fd83fd0aaa 0x28141c645558ef2 0x15861d183c10eba) (w 0xba42a5885707f6 0x155439e883101ee 0x95c1b58083014e 0x1fec40c42e9814e))) (q (q (w 0xfec05387790e4e 0xff2174c2e90cc6 0x1d3a2aac3fb0af2 0xba63b5855505d2) (w 0x143c205845d0979 0xac427b8561097e 0x1cf410382ef084a 0x70c42b87a1100e)) (q (w 0x152c2a6828d051e 0x282c18388310b86 0x1e0c4ec836b042e 0x13643a786ed1682) (w 0x198c39384db09ba 0x170c0e68ba68817 0xb1c2454425842e 0x27dc39e873305c2)))) (q (q (q (w 0xf04147839707ee 0xdac3ae83071062 0x138c3a780f113b2 0x1e3c21286ed0f1e) (w 0x1d3a170c683014e 0x1bb4170808309c6 0x102c3c78663084a 0xb8607f8101014e)) (q (w 0x1bb410b8b1f174d 0x3dc2a6880709c2 0x1e0c26f874f0106 0x3fc205878f05c2) (w 0xba405381010cc6 0x91452d42e18ed6 0xbe017830885d3 0xc2603a851d05c1))) (q (q (w 0x1bba205c7b508b5 0x282c37744258fe6 0x1d7406887068917 0x12d4285839a897f) (w 0x65c286848c896b 0x52c07786c689ef 0x2a6c5d6889681df 0x63c0c980ee8a17)) (q (w 0x1374371811b0dfa 0x142c3b484d90ece 0x2e2400040ef8482 0x102c494816b0856) (w 0x1dac44b879d099a 0x15563b38401093e 0x4a42b0c0930411 0x8d42c080010356)))))))) (q (q (q (q (q (q (w 0x142c2bcc1cd095e 0x137c27087450dc6 0x63c12086fd0aaa 0xac43b48193032e) (w 0x13b2077c0ef0eda 0x15e437145899656 0x1da426f84e10e8a 0x8d402d82328af3)) (q (w 0x4a40d586c702d6 0x1e7440687b90856 0x10043b584d309da 0x15e43b3849f0aaa) (w 0x1d8c38a81890a16 0x63c0cb81930ed2 0x6263e2873480b7 0x16e02d82410df9))) (q (q (w 0x21f211ac34d10f9 0x13b43dc8ad10312 0x63c0a586c70266 0x142c0c980ef0236) (w 0x136c3a284dd0dc6 0x1db426c879d0ece 0x2a943b5405b80b6 0x141202dc19300b6)) (q (w 0x145c26a40ef839a 0xd360dc895a8313 0x1c243c5816b0339 0x141642e8750833b) (w 0x1412285cb5d095d 0xb9c53445058126 0x155604080f68a2f 0x5e40d681530fa5)))) (q (q (q (w 0x15e6049864082a7 0x7222fec1b50c75 0x22143b341c988fa 0x74c56083508c07) (w 0x1daa309c4cd105a 0x22a440b436986d2 0x147437e4627899a 0x1c3234cc3410c83)) (q (w 0x117c1c046b99166 0x504224895b0876 0x18c433b438192f2 0x146c5be445f8c86) (w 0x58417485a68c63 0x2aac0db81ab01fe 0x2e74440413d827a 0xe5c3e082b10436))) (q (q (w 0xc1c15187c90782 0x3dc4ec88350a96 0x1c1c041813d0002 0x13841a484dd0f1e) (w 0x198c271874f06d6 0x29c44b8727136e 0x1d4109851b023e 0x84e1bd82a2827b)) (q (w 0x954053825116f9 0x1d405382a38a36 0x145435b413d827a 0xe5e310845e85d3) (w 0xb60a4802d0fad 0x190c32b82df0cc9 0x52630d88310c9a 0x936596824d0ab5))))) (q (q (q (q (w 0x83c0e181490aca 0x16e408080ff04c6 0x76425082c70b6a 0x2cc4015829d089e) (w 0xbc415882f3051a 0xb1c1ec402b9536 0x9fc1408a4b01fe 0x295443683fd07ee)) (q (w 0x2a6c17982f10056 0x295454b886c8057 0xe4c3844027804e 0x220a4c61b049a) (w 0x83c10f8263135e 0x21ac01181490386 0xb459880270826 0x1e4a011ca9b01fe))) (q (q (w 0xe5c59f40278a2a 0x2f5c2a8414981ee 0x145417787870f1a 0x1e6c59889850556) (w 0x24e40a4854b0f92 0x3fc01187ab07ee 0x9c59880010202 0x93c17440239536)) (q (w 0xcf422081bd150e 0xff41fd89090f56 0x2cc4016802b0046 0x175c03a8a9b0d72) (w 0x4f427184dd09c2 0xae54d80748047 0x8c4778bbf01fe 0x9441724023827a)))) (q (q (q (w 0x2efc126c255005b 0xe4e26e8bce85bf 0x19ea1cbc51d00e9 0x41cb86fd0136) (w 0x1d41c9869904ae 0x113a04dc13d0046 0xe5e17982ab09c2 0xe5c46682ed10d5)) (q (w 0x128424f84890012 0xe5e110821f1662 0x16e4023829f0705 0xe5c13183fd06f6) (w 0x2062131cb31136e 0xff41bd83fb053e 0x18d4435429f9662 0x17dc432815701ba))) (q (q (w 0x138449a828b089e 0x984250849f090e 0x2cc41f8881907ee 0x37614f839304c6) (w 0x1d0c32b836b0ca9 0xf665a1874c872f 0xe2a220c7d10ab5 0xc3422080d10b96)) (q (w 0x159441a43d987b2 0x41ec864d0df2 0x401f83971692 0x172c498875a872f) (w 0x1be21ecc4410bea 0xac41ec8b3f0b4a 0x83c088839705e2 0xb4a04fc001013e)))))) (q (q (q (q (q (w 0x269c04f800d009a 0xa7414c84a108de 0xa3415589fd0536 0xfdc48683a30f66) (w 0xa7c06e827f072a 0x1ae459889b704c6 0x13741c9809b07e2 0x2b1a011c13d0046)) (q (w 0x19d4310854f103a 0x409e839301fe 0x2c9a04dc0230dee 0x26c5df825504a2) (w 0x1d204dc023027a 0x26c3a0809f8a2a 0xafc0e2409b8046 0x4011809b0e6a))) (q (q (w 0x22440f1871a8047 0x1d0412a8251021a 0x8c0dd8ad5013e 0x2b9c3a0409b827a) (w 0x87c110809f021a 0x8c0dd8ad50136 0x884059409b827a 0x2ce0dd8ad5043e)) (q (w 0xac06ec2551589 0x2a6a0e2c1bb15aa 0x46c3d4807515de 0x6ec56a81c5023a) (w 0x23bc23e87a8838b 0x78e0dd8ad5023a 0x113c44c82ab159d 0x78c06e88d30942)))) (q (q (q (w 0x71407f849f032e 0x26c059826509c2 0x4f401181bb15aa 0x26e44b80748047) (w 0x2ce184851b00e9 0x8c06ec2450055 0x71611f82e8827b 0x112c41a8b170ec1)) (q (w 0x199c3a984a106d6 0x9840e2809f0e82 0x2cc27184e10202 0x91401380750046) (w 0x8c120813d00ea 0x112c3ea85f6827b 0x1d04250849f09c6 0xba40df809f0e5e))) (q (q (w 0x91405984e100ea 0x8c120813d047e 0x2c9c093829e827b 0x9040e2825105be) (w 0x8c03a813d177e 0x2c52011c4dd0166 0xf242f7413d8476 0x8861e0893a83c7)) (q (w 0x179a131c41d122d 0xb8c3b8429d8a32 0x45e08d811685a7 0x2612171c2450389) (w 0x2cc449943959662 0xa9e45982a6872f 0x3a0acc15d02b1 0x14435400f824e))))) (q (q (q (w 0xf2628c85e8824f 0x3c21ecc5150bd5 0x9ac19440f18106 0xc4613583108653) (w 0x1782220c51d0c4d 0x145426b445f8a36 0x89c112800889af 0x12d625a84bc8a33)) (q (w 0x12f22a8c04b16b5 0x11621c7c38f04ea 0x112c2514565934a 0x2af4492867e8b4b) (w 0x8c17381e30782 0xf04412882b0442 0x13a42dd422183c6 0x1da4301827709ce))) (q (q (w 0x1db43a28767051e 0x8c18384dd0a3a 0x138403a8a9b09f2 0x31c1ae8ae284ef) (w 0x1bf433d81170682 0x9441228257167a 0x27430187690046 0x17142f782550eda)) (w 0x8c173875509ba 0x276270802b00ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,1053922586415644778),(17,1499214),(19,138554706501746),(21,16913268919),(22,1139533862571147393),(23,247615514129579597171806904330),(25,542278793643060787966204633110),(28,113812943519879),(29,7158129430352400441490),(32,129207784136843),(33,13892804747),(34,130305953980587),(35,8892384605702140387535),(40,70730241089747271422206090),(41,2028471240184499819158772492877830),(45,128657894252640),(46,14362787926),(48,123709555024025),(52,69520134529876093897367686),(58,1499264),(63,1085468127255666827),(67,1657393389933256807),(70,13577839589317411700832),(74,118477903405421912725274630),(75,76169189644268957903061144),(77,16107962551),(78,8892339570805445156960),(79,1499261),(80,117659959230615),(81,4243016880121228509206),(83,16913399937),(87,7969961801733878522003),(89,1966263),(90,581900735316453022437379367069),(98,576517933821083686),(106,8412701696994047139979),(109,990912328303599755),(110,15033917623),(111,119859250954395),(112,9298140883638609731611),(116,1048598),(117,1080987069697179706),(118,15385161086951720951865),(119,4722884429266077171738),(120,517963990765379609),(121,19193348118),(122,2342938),(123,2342934),(124,8633913992795529773222),(132,96218610139289),(134,8412526042313250930856),(135,873792345753075846),(136,873796743799586950),(137,124804368777350),(139,1053944579668435113),(140,873791246241448070),(144,12765561280206010277917),(147,113812742455435),(150,2089335797133173826439968242941962),(156,113261912268854),(157,10847144907794660253702),(158,8080547705428643274907),(161,1396172513025007638),(162,1085468127054266414),(163,819750800968704134),(164,1288147153655660696),(165,8486322025807343861928),(166,12214870070),(169,1058448728514699406),(170,1053944579802652841),(172,9298244509317503328425),(173,128104850071694),(175,8892371076208808763558),(178,2170465435547780508135207559380998),(182,3383424),(183,163425616307353245215308726278),(184,13208620921142909927527),(189,1058470171944280203),(190,1058470170803527819),(191,73450951463264431780536494),(192,1053956124741828779),(193,1414193508872806426),(194,1053944578930204810),(195,1053944579064422538),(196,28723617905),(198,9298240006267967209642),(202,11142923420280904179759),(206,73148646000651468225765414),(211,9298240005718076661856),(212,1974445),(216,93469629595694),(224,123159128227894),(226,1135009921978663041),(228,1139543212648063082),(233,70375254491224),(234,11289920815357093109778),(236,9298244509318107455688),(238,102266796662930),(239,1089973376620331187),(240,1089987120515678387),(241,1139543762806726861),(243,252231818252861462),(246,1819518574713471015),(249,9297861658260877844569),(252,16174686254),(254,626470808561485763231843156162),(257,15100747869),(261,8590680093),(265,9335133488913398636634),(269,131957099864170),(270,59485062437019639940397353020015870023),(272,76473487400253138881175735),(273,1139531116342124698),(280,172629432950834),(282,108203030283589665220247575),(294,139103254675585),(300,71032804631086303169601739),(302,7342811698354348181614135569932316),(305,130304208887976),(315,8892339570805176950967),(317,1035948325181448397),(318,16175161517),(329,1468220762757849094),(330,1468229558850871302),(331,70372703944730),(334,1585335794821431325),(335,9335137992516180656288),(337,139104328417409),(338,963883583378350214),(339,1035945575932575944),(343,626467785988668796628127727777),(348,12175256455500821782538),(349,32040223946947669793529866),(351,123159127793742),(352,125909182193688),(353,8929282601297611768013),(354,990912328974688403),(357,1612345298024587305),(358,8670956114573656211590),(359,995415378242396298),(360,1053955576194228362),(361,1090001416650145997),(367,9335137991964813951105),(368,131950053294176),(369,102815881298049),(370,1008905284121591937),(372,1135006073687965825),(373,183623744045126),(380,9298240006267967611082),(385,8670978641370167517280),(388,16107626608),(389,128657893892202),(391,4722884447410435317786),(392,284756435391235138334423597062),(393,12470404365078758055954),(394,12470512453668838203410),(397,1094495120404332698),(400,10552618576337483726927),(401,1089988771796639890),(402,1089990970819895442),(404,247616118444883903609112182790),(407,86446497957022803459268662),(409,2596455472855711875676756696039490),(410,1089972826193207410),(412,599233709255209296722970951818),(413,8590417949),(414,1085489020795371696),(415,1103501220080320664),(418,8276119424661462350836712159436845),(420,131956831428710),(421,172627285393437),(422,1085494515534741673),(423,1540279456911474758),(424,1540279456911474710),(425,1540279456911376406),(426,1932092074401251350),(434,123157852987544),(436,8855446079355061403737),(439,9298194958725479071868),(441,76472970819354333613318338),(442,139104060407989),(445,139103322202272),(447,1288149352678916154),(448,8892371083905390207145),(452,1558296054712647754),(453,1558296054712647706),(454,1558296054712582170),(455,9003105611336935686322),(456,1585337444088905816),(457,9335137998012329418926),(458,1135039612953886941),(459,132506990723272),(460,120410416210059),(463,837769592356388891),(468,846824135369716858559388114966),(469,123157517049910),(471,15053106169082507141186),(473,14942425704640249831490),(476,9298240006267967332527),(477,1013427577325617304),(482,9335137995266369102024),(483,16175136941),(484,68725987016733),(486,1053962173465329735),(487,139103322177749),(488,8412728729037172129949),(490,68917073748280760425775261),(492,563013181850222680),(493,132506654736553),(494,316947410253454002462005059606),(495,106394770212927810724175959),(496,157236672782361),(497,34760233285634986286137366),(498,12765628834750780792858),(499,123709487841433),(500,4908922549543368172693783256358970),(501,1080992017096761486),(502,896344759624742151614636867626),(504,16980385949),(505,7158178969948368552070),(506,8892344072754194415776),(513,194620672491619),(514,9335137998015013798062),(515,14351864159359312551942),(516,247607957310063223079140941863),(517,576519582752784426),(518,1859799),(519,576509136654090262),(521,8892384612299277197510),(522,30790016876566),(529,594245072359000954019892265000),(530,73146727214986637217415194),(536,1139543762806857955),(538,1049465718582927530),(539,128106460790951),(544,76171255940845882294673458),(546,1621357445551800360),(547,76473487400253688167121097),(550,139104396075183),(551,128108541313192),(552,3154427926),(555,30790016974870),(559,62129319903288),(560,1085468127255675049),(561,8670992143371883397274),(564,68727194976312),(569,157234122432534),(572,309519165997517728723721584674),(573,1026944423119003801),(576,132506923163821),(577,131953609941046),(578,4722830402015615115286),(581,1288162546549669975),(582,1135037413930541228),(583,133053457694834),(586,576491542320398358),(595,576508584750628889),(597,70376529526840),(599,3539072),(601,70375724220472),(602,8966135553749245378714),(607,1080983769819512859),(610,5132048865549338369752181948137666),(613,13724936101522781667380),(614,3440768),(617,3408000),(618,3506304),(619,68727195140188),(629,1094495119531794579),(630,3473536),(631,2343067),(634,35063091961364546388115530),(635,15906717917),(638,131953609793590),(639,4722888948260679376921),(642,73148535414770314724696087),(645,8590680123),(648,8590147606),(649,103375185313602399407587406),(651,133048558166095),(652,1026922431410020487),(655,581900130890490747562029564038),(656,120410415939723),(657,14499438098204019736582),(658,109412029908202684592807978),(659,14315123789751604543522),(660,14942159955973048975366),(661,15089733908562725388294),(662,4722884455657577693222),(663,23690141751),(664,63779258556504),(665,1693417239149862968),(666,25841073602582),(667,3547451),(668,16107962574),(669,1288079524898250777),(671,3154460698),(672,3449113),(673,3514649),(674,1585337444088905815),(675,3514653),(676,3383583),(680,932341891634372743),(681,132506252026009),(682,19193585689),(683,3187015),(684,247605539200129040543652315146),(685,157244793782331),(687,3285287),(688,1396163716932059174),(689,3219795),(690,3984978645766476480550),(691,1089970077414260850),(692,1693417238075727897),(695,70375656841263),(697,3547439),(699,8389550172),(700,47834259308599),(702,70372704010266),(704,3547447),(705,3394610777814538207258),(706,120410617782426),(707,1288061932712206361),(708,70375925309487),(710,208915598827612),(711,1035908187906162790),(712,563012083009732650),(713,9298244509318107463880),(714,1053958323832209555),(715,1824012830304206914),(716,70372704010282),(717,1089951383434608754),(720,76170813065820638844485719),(722,1085497266058690729),(723,32438411804694),(724,3514703),(725,3187027),(726,1080944184179867760),(728,702641815480746012),(730,581901340111435754874072531138),(731,123157516771382),(732,15101239456),(734,1612350795918622790),(736,12987435652986237100124),(737,30790016974873),(738,16242229475),(740,3514715),(742,15705358563),(744,131956429209654),(745,576523978181894170),(746,3514721),(748,1135020366264803421),(749,1058448728716075162),(750,25841342136342),(753,183632065585222),(754,157236001693722),(761,4612203994514123972650),(764,32342381650910976496230442),(766,72846193157825370428661928),(767,23286988822),(769,8634112177563386011744),(770,26599578134316626766872598),(771,3547158),(772,3394610777814538207261),(773,70730204155715732374257722),(774,11745468558),(775,69520097519281709098131498),(776,8597218666330316988586),(777,66194370797589734380724246),(779,68725987041368),(782,1288079527045980215),(783,15089733922307694616582),(784,19193618461),(785,3154460694),(786,14942272563556993163270),(789,51509613241051774149857492653679403030),(790,129207985717422),(791,8389558380),(792,1080962878159519873),(793,1058466323519627465),(795,564566854535789587791952896143),(796,20268302378),(797,1026919683100868776),(798,1400667868462891030),(799,8412728726288393060509),(800,123157785616442),(803,810742502202212376),(807,2842650),(821,15100805213),(822,102816485294234),(828,14020088509751603503133),(836,12618090910408166268950),(837,16174620832),(839,819735405792378934),(841,837749804301860922),(842,1139543762471190740),(843,235850546364486),(844,8634085135078860529707),(845,963869287847886934),(846,981864992377716826),(847,76473450488742895968469198),(848,7651115062),(851,4722848418613416312911),(853,517946396499173401),(855,1338782651207984607975840436797446),(857,91282533493061179851931695),(859,1135006073687965820),(860,1597518),(861,932356186829086859),(863,1666400589322141778),(864,8486322025257252274310),(866,117659959230592),(868,896312544523829383),(869,113260906012810),(870,188022327492633),(871,4722830384421281349679),(872,1048602),(874,576524531696025650),(918,8892389114797312303264),(920,8412557567510642426009),(970,196819561537571),(971,8412728717491897106589),(972,576524529883865113),(973,8670987648569691291822),(975,932341891634348167),(976,3449209),(977,1008908577555570715),(978,810742502202245148),(979,12618662935181008764995),(982,1035947773545725979),(983,2892063),(985,1053962173465329862),(987,131956831207521),(988,3481959),(989,68727262290027),(990,120960977551507),(991,16175169709),(992,1058466873409683663),(993,15839617219),(995,127008023109834),(996,3416427),(998,113813010735243),(999,8590319658),(1000,3547423),(1004,15090724718075416166429),(1005,916151800327122249307646722098),(1006,828746454143238233),(1007,13892698183),(1009,391843957598208026),(1012,166033436925999),(1013,8965991420966902775942),(1014,68917073739274662092333259),(1018,139104396075240),(1019,15101296793),(1020,1396146123604959254),(1021,123708548317337),(1023,963850593868234838),(1024,932341341542989959),(1025,3481935),(1026,132503500562592),(1027,3449143),(1028,15101264025),(1030,3416379),(1031,2580767),(1032,1134987379708313724),(1033,1008886590141939808),(1034,1135039612953886924),(1036,9335079445721964413122),(1037,12765709912188457246749),(1038,3481903),(1039,8412701696994047139994),(1045,16980418780),(1046,3449175),(1052,132506923630797),(1053,1080987069697146934),(1055,9335079443522806939842),(1056,1008923976489705526),(1057,3416445),(1058,3514655),(1062,1747451636638908482),(1065,2176963526167573512214),(1067,3416411),(1068,2842967),(1069,252231819058167830),(1071,13893189767),(1073,9335079445720555077792),(1075,123157517180982),(1077,113812742455430),(1086,1612350795918393382),(1087,8929215044004330766538),(1089,96218677321870),(1092,132506990731465),(1094,126458870636646),(1097,1035930179346415643),(1099,16107962497),(1100,132505715417264),(1104,127007485706375),(1105,16174678121),(1106,101717040799896),(1108,3449203),(1109,16174129257),(1111,8892163909526706585752),(1112,118211392684167),(1113,1695939),(1114,8486484158686758821927),(1115,12765709907790410670109),(1117,8633913992245169733770),(1119,1058466323385409690),(1120,1711498159119638644),(1124,8590581782),(1125,131949046661206),(1127,1135037413930401964),(1129,76171219020333934464827560),(1134,1026919682631098536),(1136,3800295021802108084266),(1138,16175136943),(1139,113810661818503),(1140,1666400589322010674),(1141,133057014022241),(1142,481917599077490726),(1143,138550948733084),(1144,14698438810),(1145,129207314800782),(1146,1008924522420543584),(1148,129207784038539),(1151,1139543212648317098),(1155,990912328639144083),(1157,13651108582383788974135),(1159,30239925420057),(1160,1135026963334570077),(1161,986406529451647123),(1164,118211393175753),(1165,1058466323049865370),(1166,3481963),(1171,71032730812578761746538634),(1172,3449191),(1173,76473450479738993033724076),(1178,8412728726839155589314),(1180,8412728729038447247554),(1184,12148146336),(1188,12349448352),(1190,58827831894042),(1192,990912329109119178),(1193,120960976576539),(1194,14351864157160289263626),(1195,1049465169229701254),(1198,129207314800838),(1206,29058523178),(1207,19193880605),(1208,157783878352922),(1212,132506990731433),(1216,8412728726838417309849),(1217,12765628834750780792861),(1219,16175169711),(1221,1094477525197996179),(1226,131955220676705),(1228,130307229155533),(1229,132506990272685),(1233,1837523629186318402),(1242,986403780672577675),(1243,1139536065151385753),(1244,3984978658960616013862),(1246,3514711),(1249,15101263965),(1251,76171182131347190535807180),(1252,837768498281513018),(1255,1540279456911474743),(1256,1396163716999209010),(1258,873796744135131270),(1260,5839142937),(1263,15100805209),(1267,8929066404873044705419),(1269,1135039612953878729),(1270,1558314196654506013),(1271,113652309276032744794407000),(1275,1139543762471190745),(1276,14020088509202183315548),(1277,1085497267870949576),(1278,132506990485703),(1281,1026919682966675598),(1285,19193847863),(1287,8670987639222433071242),(1288,133053122240658),(1289,8929066404872709161106),(1290,1139543212648243401),(1292,129206509478086),(1294,15101296797),(1299,599233709292125307270466224332),(1300,13892149319),(1301,623994928667413969166757707983),(1303,1135039612953657449),(1304,1058466323519676623),(1306,129757943210096),(1309,1135039063265132714),(1312,129207784562827),(1313,9335137998014879834326),(1314,127007486197961),(1316,1089992620221554834),(1317,9298244509316563935374),(1318,1414162722278776874),(1319,76170628652457184554352792),(1320,1049465171377447046),(1322,1035947225669755014),(1325,1080966175620202523),(1326,1026919682966675591),(1327,132502963724459),(1328,101716571013289),(1329,139104597278893),(1330,16108003425),(1332,133054732320865),(1333,139104395583661),(1334,1035941171577012321),(1337,9335079445721561710752),(1338,8634062630277010899082),(1339,7600878270131204579382),(1340,8486321992267675230262),(1341,1026923531257372819),(1342,1058470170803527855),(1349,96768768532615),(1353,132506721837225),(1357,16913268865),(1360,83568655515672),(1362,16174678189),(1364,96768768655499),(1366,1026944423790395545),(1368,9298167934925336166493),(1369,1085467577835462710),(1370,123709756276893),(1371,8412728725738905682080),(1374,8634067138824709456076),(1375,1139534415481356435),(1380,8744810635517526139046),(1381,130305752514731),(1384,108202698242195238399959087),(1386,16175112368),(1388,8892384588107202551974),(1390,1135033558256984169),(1393,13355924648408021327914),(1394,129207314800775),(1397,1026923531190263976),(1399,139104396075184),(1400,72846193301954303540723881),(1402,9298248983227028275317),(1403,133054732320881),(1404,133057014775922),(1405,1062978719843836079),(1406,124806650757288),(1407,1135040163111411824),(1408,931003453578122858288237723704),(1409,15089733908563463725062),(1410,123615100178949695544115210),(1411,1058466323049701515),(1414,16175169705),(1416,14020538924691264348276),(1417,127005338452137),(1418,66195846802871445708161179),(1420,1058472918575866025),(1421,123707407597721),(1422,123706870669465),(1423,11437499272096421175318),(1425,1053941280395296874),(1426,15052993577442286780445),(1428,8486430115490425069607),(1430,119857236893723),(1432,1974501),(1433,8265123242997524987979),(1434,8892141388229699272872),(1436,117657945169943),(1437,8633913996085943459883),(1438,1008905284121591904),(1440,117659959230487),(1442,1035926881885814886),(1446,1396163716999208998),(1453,792729753027199111),(1455,208915598770268),(1459,1914089222441812010),(1461,1058466873409659027),(1474,15101288605),(1475,139104395960496),(1478,99516540985494),(1479,108203104088588605979025455),(1480,16980402344),(1483,1013430876934217881),(1486,8855491099955487432747),(1490,139104396075177),(1492,981883686357368922),(1493,1139543212648358057),(1503,132503433453728),(1504,9298240005716868702286),(1505,7464550728467797728587283751043169),(1509,16175128745),(1515,9298212957725321977899),(1518,128654136025194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c55e84e304ed 0x137444b802305ce 0x225c16f826115de 0x27213bc02b00ea) (w 0x9dc03a88970a3a 0x9145d28184813b 0x944086807f08c2 0x1fe01581bb14d6)) (q (w 0x16a13bc2510055 0x1d9403f80dd0726 0x9dc03a851d167a 0x182213bc09b0056) (w 0x20fa16fc7551666 0x13dc33d82df0b4a 0x1da413b81bf04ae 0x3741c986fd0d32))) (q (q (w 0x14743b2871700fe 0xe8c04d80750056 0xae01182e7013a 0x1fe31080bf12e1) (w 0x138c04dc51506dd 0x40404d409d8202 0x1fec1b085a08137 0x1d4c49c809b07fa)) (q (w 0xb9c28a877f0e5e 0xf0427184e10046 0xfea04dc02b00ea 0x8c17384e1013a) (w 0x26e04d802b00ea 0xbfc170409d848a 0x9de28d8a5a81bb 0x27423e89870725)))) (q (q (q (w 0x26c05982210136 0x1d4a04dc4dd0056 0x276333868701e2 0x9a059c5150ec1) (w 0x138c04f809d09ba 0x40404d80750166 0xea204ec02b01fe 0x19941b5808309c2)) (q (w 0x8c17384dd0ea2 0x27e4b7854d105a 0x1d7a110c4dd0d09 0x26c110809f09ba) (w 0x27e01580ff0202 0x8c06e826115dd 0x88604e802b07de 0x191a04fc4e3013d))) (q (q (w 0x1a6c5d487a501e2 0x1984078875a85bf 0x974119816b0e9a 0x27dc1f4846f165a) (w 0x129417383f706c2 0x152c40687c9170e 0x40404d80230292 0x6fc270802b01fe)) (q (w 0x27412281170002 0x3c62718221013e 0x3c4271825105bd 0x3fc080809b04aa) (w 0xb8404f809d0056 0x1d401583ef0a36 0x27e28a870a813b 0x2e32070c51501c1))))) (q (q (q (q (w 0x1d1c09640f1841a 0x1a240d081d10e96 0x20b440e87a70462 0x15342a78361101a) (w 0xff40b181690a96 0x83c03c85a701e6 0x138426e802701e2 0x2cc0a2802b09c6)) (q (w 0xba40f8821f03ca 0x2efc0e2809f01c2 0x26c03a81a9013a 0x3c42718a4e81e3) (w 0x3c604e809b0056 0x15ac42b866b07c9 0x31c59181178fd2 0x2bf40cc89c91256))) (q (q (w 0x9445d487a5048a 0x2efc04d802b01e2 0x8c04e81a9028a 0x51408b802281e3) (w 0xac078824f1752 0x6a404e8bbf0136 0x4b61748074822f 0x2bf40a281991256)) (q (w 0x2efc0d480f1049e 0x34408b4145813a 0x2ea44e481451646 0x2efc04d80f1049e) (w 0x4b204dc1a9013a 0x3c4127809b048a 0x26e04e8bbf0352 0x1c1a04ec51b0d05)))) (q (q (q (w 0x37403a40f18a36 0x8c01583ef0136 0xae05f85348047 0x1d9c3b686030189) (w 0x26e2ec81d280eb 0x31649388f902a5 0x1b8206ec64f0715 0x156a08bc6570102)) (q (w 0x52a096cb2d12e2 0x156c1bf414582ea 0x4cc04085dc82c7 0x1c006804e82eb) (w 0x716060866e8353 0x1b20e8c08101d1 0x6e42fe40998132 0x83e147834e841b))) (q (q (w 0x87e1ce8a490741 0x886232826308d9 0x1ba206ac2c901a9 0x4cc0d842318126) (w 0x8c02e41b18252 0x273c53b823084bb 0xe42118c351069e 0xc3427f4263875e)) (q (w 0xb8601186ee85bf 0xb3a06ec0c101b9 0x34433842cf807e 0x19cc40c43418182) (w 0x1bea1aec3d70cfa 0xe2a1a0cb2d0682 0x20340c1436f8bfe 0xe7c370437f8a96)))))) (q (q (q (q (q (w 0x7160e280f48727 0x1c414a85570a79 0x1504055832d03d2 0x3dc4ec854d00be) (w 0x85c2e1407186d6 0x170c00e807083d3 0x24d200ec2170102 0x87421440719072)) (q (w 0x85c011866e843b 0xd6c50c42958c86 0x53c215432d926a 0x65c59e414f82a2) (w 0x1004381415183ea 0x29e4375435b8e0a 0x28c4319828a873f 0xfa60408450875f))) (q (q (w 0x1fac2ed44518266 0x113c15683fc88c3 0x1e4c043878a89d3 0x12403444f98f0a) (w 0xc1433d4069800a 0x14d410185768a6b 0xd844e185768407 0x14d4101829508d2)) (q (w 0xa5642c838a8407 0x50c09782350965 0x12bc2c0843f042a 0xd14293412f8a36) (w 0x80407984070c3e 0x14dc3e88599149a 0x4c409584ed123a 0x50e25785730346)))) (q (q (q (w 0x24d41bb848713f5 0x93c1298012842b 0xd161308aea846b 0x2504120815d0219) (w 0x18420aecad504ca 0x2c64247440794be 0x188a293c3b90b8a 0x7a433245358102)) (q (w 0x29a43b6853d8202 0x155e0e180230dde 0x14f6011853d0ddd 0xf22052c0a506c9) (w 0x1e4c55884d301da 0x1474033806b048a 0x1e12076c6850eda 0x3b422b85050d9e))) (q (q (w 0x1474052866501f6 0x1bbc2ab853d0eda 0x3402681c30046 0x1bba026c6d3000e) (w 0xcd2052c02303d2 0x29433280ad0482 0x18c03281c3009a 0x1961b3829c809b)) (q (w 0x136011804d1421 0x296011890f0ddd 0x9143c98515095d 0x1f3a076c0f50fa2) (w 0x1b4c11e81610a2a 0x3b405c82450f26 0x6fc578404d809a 0xfc40b5812c81db))))) (q (q (q (q (w 0x1c2428e876d004e 0x1e2c218840483d3 0x13401386d303d2 0x1bbc040802a83d3) (w 0x146c3c7402b8046 0x142c3af41e983d2 0x7a602681e90e12 0xfea1b2c3670c2d)) (q (w 0x404218c7fb1272 0x14f63be872b0a0b 0x224253862b0f9d 0x1ca41df8ab70ea2) (w 0x9c25785810ef6 0x1df4395870906f6 0x199401186ef042e 0x145c3b6853d07f6))) (q (q (w 0xefe369804d03d2 0xac0cf84090149 0x8c377877b0e52 0x18842a7881d017e) (w 0x19941df80ff0d0a 0x1b4c28b876d0a7a 0xae0f4804d0e12 0x1714052c43912b9)) (q (w 0x153c40e81950f36 0x1bbc369808101ee 0x1cfc02687090046 0x6720cac1e90056) (w 0x1e142e281330f36 0x13401186ef0da6 0x6760f4802b0e7e 0x1ca4358816b0285)))) (q (q (q (w 0xcd413241438ef6 0x1e2c052879a833f 0x8c37786d30286 0x10840f4804d0e12) (w 0xae015873f033a 0x2f2c12a82510acd 0x26dc3b683050f1e 0x1df40ce802b0f26)) (q (w 0xae0ca86650e56 0x14743b689b7004d 0x1df40ca86650056 0xfd41fe402b8e56) (w 0x29602588a0809b 0x19920a1c4df0ea1 0x1e407441958a76 0x4ec2b1855c833b))) (q (q (w 0x203c31041e9862a 0x9c19d43158696 0x9541a5c7090d0a 0xac3be8567068a) (w 0xfd607f834a877f 0x129e27d8027052d 0x145e01581bb11d5 0x3e608d815701f1)) (q (w 0x5840bc84a70e11 0x3ec08444a78056 0xf861f086648a7b 0x10de0d7843705e5) (w 0x1d7a2abc4df12ad 0x3ec34280c10c6e 0x155c0d58191033e 0x3d405c849f0efa))))))) (q (q (q (q (q (q (w 0x10dc02580490b36 0xf8401580230942 0xc143c7848b0ea2 0x145c01186ef14d2) (w 0xf8628e84d5108a 0xb1c150804b05e9 0xa3406884248543 0x1db4161875f1432)) (q (w 0x8c57b834707c2 0x10de1b081430e12 0x1cac3be863f0695 0x7f413f83e10eda) (w 0xa1413f872b0efa 0x7f621b83e10eda 0xf843b683f507f9 0x159c1278a4e850b))) (q (q (w 0xac13281b3036e 0x1cac3be8981070a 0x159a21bc3e10eda 0xac2538a6103ea) (w 0xfd421b88a50f26 0xa144c08143068e 0x1cac3c781fd0efa 0x34401183e10eda)) (q (w 0x7a410342858e12 0xa440e5844306a2 0x12cc4de8581098e 0x12bc255840f092a) (w 0x1cfc044821709aa 0xd844c083af0cca 0xac0cc872b0efa 0x50c21083e10eda)))) (q (q (q (w 0xa141fe875f0a36 0x1db401183f50dde 0x1e3c0fe870907c2 0x1f7c21241cb8f26) (w 0x1b20f4c4e10286 0x70c18380df00de 0x1f8c4ec80e30156 0x10942cd801d0a82)) (q (w 0x3d4024854d0142 0xdac044821703d2 0x1cac3be89b70cca 0x1bbc0a183470842) (w 0xac1f0876d09c2 0x29406882e7070a 0x2be40e587090056 0x290421c86ba803b))) (q (q (w 0x2941638abf0b36 0x72c00e875f15ee 0x1e3c1f0876d0056 0xac2938245003b) (w 0xd34247401d803a 0x1be00e802b02f2 0xd2a050c4350941 0x2bbc1a540a584a2)) (q (w 0x1db2037c06f003a 0x1ba06fc3e107fa 0x1be015801d0376 0x1db400e872b0099) (w 0x7401581bb07c2 0xf843b6806f01fe 0x3fc05283be803b 0xac3be8265068a))))) (q (q (q (q (w 0x122a037c3e10eda 0x8445a6857f108a 0xac094814100de 0x29601186ef0286) (w 0xc42ba855f0275 0x17c1a981d50042 0x19940f286cd06d6 0x61419a85670456)) (q (w 0x6ac00e84210332 0x8145a6882d1552 0x153440386ef0126 0x50c01180a50916) (w 0x6ac0c7802b00de 0x1e3a00ec02b014a 0xd4c28d828d0702 0x2c74332836b01d2))) (q (q (w 0x1bbc04983e10eda 0xac245854d105a 0x72010c1430046 0x76010806f0422) (w 0x1e3c010c51b01d1 0x50c049802b0376 0x7600e80230dde 0x2043a883790cc9)) (q (w 0xf843b680e90916 0xc625787d103f6 0x9c227824501f1 0x404332808101d2) (w 0x74395833d07f6 0x6ec25083e10eda 0x2064246405f8056 0x18440c8805f07ee)))) (q (q (q (w 0x1df40dd84a1093e 0xf843b6802b0e56 0x65202fc1fb003a 0x1d7c0c488450202) (w 0x206449c86850f26 0x1df41fe83f70c7e 0x1e3c1f0876d0e56 0x9c018406f80be)) (q (w 0x1db4395877d1032 0x82018c06f07c2 0x1e3c08086650102 0xc41fd805f0043) (w 0x234a018c3e10eda 0x6ec40a8af1080e 0x13e202fc28104fe 0x17c3c7816d0c02))) (q (q (w 0xc4015801d03f6 0x1d7a02fc77d0e56 0xf5c1e086850a76 0x1db413f8aad0cca) (w 0x1be3be872b07c2 0x7ec1fb83770d89 0x1db4018827f155a 0x1bc3be872b07c2)) (q (w 0xc425787d100be 0xa64017875080bf 0xac415b82b305de 0x215c4c1838d0e7e) (w 0x14ec060854b06de 0xbe3bd86b10102 0x146c3c781bb1131 0xf843b6802b07fa)))))) (q (q (q (q (q (w 0x1d443d983a880df 0x20b41b083770552 0x14ec1d1854d07ee 0x1e2c00e8385005e) (w 0x199404080ff0d0a 0xf843b6827f155a 0x1392017c77d0e56 0x1d7c1e083f706ee)) (q (w 0x7ec00e806f005e 0x17c1f0876d004e 0xee41fa402f8062 0x17141f0876d0056) (w 0x843b64031803a 0xbcc262402187c2 0x28540d282ab07ee 0x17e57788ff0fea))) (q (q (w 0x1be1f083f50ed9 0x9fc0dd80ed0295 0x17c03781790502 0x1db4395877d0042) (w 0x7ec00e85c507c2 0x1392010c02b005e 0x1db4395877d156e 0x9fc0fd801d07c2)) (q (w 0x161c38440218042 0x3fc12286650d0a 0x1db406f80310202 0x1f44248802f07c2) (w 0x146c22f84af06c2 0x1992018c01d0f0a 0xf843b6810103a2 0x1cb43cb809680df)))) (q (q (q (w 0x1cac3be806f033e 0x1db4240802103f6 0xac0dd802f07c2 0x296226802a80df) (w 0x1e3c052802700dd 0x2bda013c02f0062 0x2c41bc837d0b6a 0x1e3c0fb851b033a)) (q (w 0x4240dd81b30ace 0x85c33281011636 0xac395877d0422 0xbc00e83e10eda) (w 0x184200ec0270042 0x741704021892e 0x1974328832c803b 0x1ee410e40278ca6))) (q (q (w 0x10fc29884ed0986 0xd841a3865b0a36 0x1974328893505aa 0x1304317402b803a) (w 0xf141cb866708de 0xac331402f8cba 0x136c00e8401005e 0x194449a83770cbe)) (q (w 0xae26f86610cba 0xaa017c4d90039 0x9e33182ff004e 0x1282015c4c10f75) (w 0x854013403181f2 0x1922037c65d0ca2 0x192c0dd80a58ade 0x230425140b18046))))) (q (q (q (q (w 0x18a4278843d0162 0x197c1b0816d0c32 0x199c28a802709be 0x136c00e402780de) (w 0x9c06fc4c10163 0x2c42013c06f0cce 0x1454013816d0c52 0x260a037c66701be)) (q (w 0x11bc22a85fb0b92 0xf5c32183a313fa 0xad400e865f0802 0x136c40c84470cc2) (w 0xfdc1e086570ca6 0x1bc328865d004e 0x10ac0d481b081bf 0x171c27381610f72))) (q (q (w 0xe2427a85f90d4e 0x742008307064a 0x181c2e540e3856a 0x38c1af80791306) (w 0x194c223866101be 0x195c40c83a30cbe 0xf5c32184db0782 0x194432e802707ee)) (q (w 0x37e1a38aa100de 0x58432480c10a7d 0x104c23e846700be 0x195c32180df0532) (w 0xfdc40c83c107ae 0x9c328865d00de 0x1bc1e784db0b8a 0x27e202fc4df004e)))) (q (q (q (w 0x914333406f9386 0x19840b6862900de 0x136c00e851b004e 0x292037c05f0cc6) (w 0x197c03782450772 0x8c32584df081a 0x1be02f86630a36 0x3fc321851b0675)) (q (w 0x9c037864d07fa 0x160a013c05f0cc6 0x1b52052c16b056a 0x37e0e680ef12a6) (w 0x29f2071c51b0cc5 0x74a076c27504e2 0x18ac487413b8a3a 0x1baa0a0c0bf042e))) (q (q (w 0x1bac10b80230d56 0x201c0a041438046 0x1a042c380810a9a 0x1dcc01186eb01fe) (w 0x50628e87690e42 0x4cc147863d040d 0x17404484d90f02 0xff4539873b06c2)) (q (w 0x50c00e8141053e 0x1c8c01186eb042e 0x50628e87690eea 0x2f5c0a089b70cc1) (w 0x1dd439187050a2a 0x5063c4851d0ed2 0x9140a1c5150f19 0x124410d41418282)))))))) (q (q (q (q (q (q (q (w 0x66434c41418282 0xf041eb860a830b 0x3c414f83fb0746 0x9140a0816b0dea) (w 0x63e28a872e8313 0x646092811f05d1 0xba40df815904c9 0x6240538241047e)) (q (w 0x14543a0415987f6 0x73c0e38164832b 0x81c102812b0262 0x6240ac809e8263) (w 0x2a6a0acc14102d6 0x5640c28165848a 0x2d04040806e82b3 0x8c28d86ec8313))) (q (q (w 0x3c412280a6833b 0x1c0a0cfc14102d6 0x4c4099801d09b2 0x3dc2a68807040e) (w 0x614080864d042e 0x5040b586ff0de6 0x14543c3413182b2 0x9041718bcb0363)) (q (w 0x81c09982450397 0x15344038131033e 0x199a0cfc21701ee 0x2a6c08081cf8a2a) (w 0x1be080806e83a3 0x5640cf824503a1 0x8c0a641318262 0x2040378164833f)))) (q (q (q (w 0x67c098809300ba 0x1932037c02302b2 0x20403781850202 0x5ac0ac819f0262) (w 0x1454378406f8282 0x74431180810263 0x282c02e41418046 0x596040802682b3)) (q (w 0x8c19782450dad 0x7442e18130830b 0x4b407841d38046 0x24c099885283ab) (w 0x3c413b805d0692 0x77c26d84d9033a 0x70c011824504ae 0x5220f2c0a703e2))) (q (q (w 0x2a9417441e98202 0x7f60f281f103ef 0x7c412d80ff0d15 0x85c0cf421b8236) (w 0x4c212dc1d303a2 0x62422b41318046 0x8c12d82650422 0x70c10d8b1d0262)) (q (w 0xba20c4c1e503fa 0x7c40c48193037e 0xf041cd418983ca 0xd04037853e83cb) (w 0x19c12b806b03ca 0x8c0c4824503ba 0x223409988ec80cf 0x77c433864109b2))))) (q (q (q (q (w 0x7c40e18023048a 0x19e033830b1536 0x1a1a0c4c1cd11c1 0x25c42c341dd8a2a) (w 0x25040fb41fd817e 0x2a6c0808b1d03ef 0x7d401188ae8437 0x5d409841f58436)) (q (w 0x7d4132417583a2 0x1a1a0bac06f02ea 0x4c407f81d103fa 0x2f2c28a809f03ee) (w 0x1bc0ba81cb0362 0x6fc17141759536 0xfea0e5c175037a 0x1720e8c4e9072a))) (q (q (w 0x7de00e81f589b6 0x2a6c0a081bf03a1 0x25320e8c17500de 0xfec49c83d101c2) (w 0x72c04f81d113d6 0x5040c781910286 0x1bc54d8175037a 0x5d65a086228283)) (q (w 0x1bc01187b30532 0xf4c55688190782 0x14d436e41cb8282 0xf4c55686530046) (w 0x1ae403781cb0d72 0x5d20e5cb310282 0xfdc24c8487126a 0x20ac0378023136e)))) (q (q (q (w 0x14d432941758282 0x8c36e83fb0202 0x72c35c817483a3 0x72c03781d082eb) (w 0xfdc415821483a3 0x24219886a83fb 0x298c12884e50892 0xe0c19f8337071e)) (q (w 0x26dc1fb82ad03fa 0x72c415817503a2 0x19c0cc80230d72 0x122401640678282) (w 0xdd40c982e482eb 0x5d65e58175093e 0xb60df81bd0059 0x11bc2168a290ac9))) (q (q (w 0xb4250849f087a 0x4cc0d1856d1252 0xc2c0378175111a 0xafc011814110ce) (w 0x1294272402d80ce 0x51e0a3843a82eb 0x19e033824d0281 0x64e0df84f7093d)) (q (w 0x72e09984011371 0xb6016819300cd 0x15b44948ad103e9 0x68c21e802310ce) (w 0x223409981bf0946 0xb4011886712f2 0x624433406780de 0x19c00e41898046)))))) (q (q (q (q (q (w 0x19044bc888d0312 0x19e0a0806f048a 0x136c02e88a315a1 0x1bc0d1856d1252) (w 0x219c09981bf005a 0x2f2c44641898046 0xf6c44641898312 0x11bc0c4801d0396)) (q (w 0xc2c03781bf00ce 0x504126802310ce 0x1bd406380a480cf 0x1c8c3898673048a) (w 0x2722052c02d0282 0x95412887a500fe 0x504037824504ae 0x2942d288188313))) (q (q (w 0x19c1d183c109ee 0x95c0c481bf023e 0x2f2c38140a58282 0x1bec15a85650266) (w 0x1bc01187050dae 0x1bc0968189005a 0x143c2378257048a 0x2c32052c141014a)) (q (w 0x5040c480a50a12 0x17c2aa8184814b 0x17742b88b41108a 0x4b608080230346) (w 0x5262aa80270291 0x224c0c2c1cd005d 0x1c0a0c9c5a7045e 0x17c040819309be)))) (q (q (q (w 0x1740af860e80bf 0x5242a5880d00be 0x4a40df80230266 0x40412f812d033e) (w 0x91412b80a506f6 0x504033802d00de 0x1bc03f402d8312 0x225c063821280bf)) (q (w 0x47c091863080cf 0x17c078406f824a 0x225c1f8809d048a 0xb601680a7005a) (w 0x17e133826b0af1 0x8c17482291291 0x2963fc81ce80ff 0x94409883e9039d))) (q (q (w 0x146c0e48726825b 0xe0a0a0c453031e 0xff42dc888909be 0x8fc04f81cd03a6) (w 0x136400e81cf042e 0x52609881330362 0x57e0e6823f013d 0x6260e984d9003a)) (q (w 0x85c09981b107f6 0x6c20c9c1cf0262 0x62609881330312 0xeea026c4970099) (w 0x10ec26f83fd0552 0x57e0af81308347 0xe8434380b901cd 0x15fc05985470786))))) (q (q (q (q (w 0x181410283e3060e 0xd8402e808902be 0x50401183fd156e 0x73c098802d024a) (w 0xffc22e801d0746 0x62426c804d0346 0x85c0a4847f0326 0xb409481410a2a)) (q (w 0x4c409981b1039e 0x29a026c251025a 0x24aa026c04d04a2 0xb40cc8afd048a) (w 0x4b40de8aee825b 0x526026802d0546 0x524053827d05d1 0x6c2026c02d009a))) (q (q (w 0xf6c0e7813108a2 0x52602680a7037e 0x162c2a3866b01cd 0x1364033801d0306) (w 0x67412280f104c2 0x5245d58257013a 0x28a073c02d009a 0x67413280670422)) (q (w 0x7a413b837e80cf 0x17400e808900ce 0x3c401184df09b2 0x2740ce80e3048a) (w 0x5245d580e704ae 0xd22033c02d009a 0x38c033819d08a2 0xb40268149174a)))) (q (q (q (w 0x1bc4db80a6809b 0x19e0168141009a 0x9143fd862d10c5 0x50402681010332) (w 0x1fdc026406f805a 0x28e12082e28113 0xe2c18683e700b9 0x740c1858b0b92)) (q (w 0x93c4a080e102fe 0x27c09881990046 0x10c405989790146 0xb40a080670202) (w 0x13404483a300de 0x1bc033897905d2 0x642044c0670f7e 0x11fc55680a38246))) (q (q (w 0xb40a080a30112 0x1be0378067009a 0x4041748225016d 0x1fdc4c0828b0686) (w 0x4043fd85530146 0x224128812c8113 0x1fec2278839078e 0x1bc01681410202)) (q (w 0x13602680670aa6 0xb40cc82450809 0x19e0268a9b112e 0xb454d8ba51721) (w 0xb6033804d112e 0x225a026c1651671 0xf0444b4067893e 0x2bbc0ea406f970e))))))) (q (q (q (q (q (q (w 0x19a044c24504ae 0x58428680890782 0x225c17682ae80cf 0x55c037849b059e) (w 0x11ac233841915fa 0x94412a81ab035a 0xb4000850d0f86 0x5840ea406780ce)) (q (w 0x91412b82a314c2 0x4037806704ca 0x225a033cb87005a 0x2e94086406f95de) (w 0x94412a80671056 0x79a044c02d0002 0x5840d58129042e 0x2fc2a5880d0466))) (q (q (w 0x53404080b78b0e 0x3c412b809d0046 0x2c7404480e3048a 0x19c415810d00de) (w 0xb4000825104aa 0x6ec0db82a280cf 0xb4000806700df 0xb4037800080cf)) (q (w 0x459a82a280df 0x2261288255005a 0x274071804d016d 0x40448b1d04ae) (w 0x914018806f005a 0xb4000808900ce 0xc4126408980de 0xb4000806f112e)))) (q (q (q (w 0x67c044824500ce 0x4a402684148063 0x193424d82171592 0x3c43208b1d01f2) (w 0xc436b89c9036e 0x954128824500ce 0xc601680010046 0xc454d80ff11dd)) (q (w 0x34455a80b280cf 0x25c53081610466 0x2a6c58e802304ca 0xb400080a70376) (w 0x20340338031013e 0x57425040678a96 0x447280a680df 0x292044c031005a))) (q (q (w 0x2c74026854d100e 0x40dd81311536 0x25e01880a7005a 0xac405989390739) (w 0x63c54d845b15c6 0xe7204ec0310146 0xad424f80b3091a 0x27421382eb0562)) (q (w 0x152c3e4811b012e 0x6c4225854f1006 0x5e40a1823b02c2 0x29c0dd84490c22) (w 0xb400080890046 0x266204bc03100ce 0x1ef41538047808e 0x43c0ec8593091a))))) (q (q (q (q (w 0x25c0ca8551161a 0x55c3088aa902f2 0x19c044844b0892 0x6ec0c78a9b0046) (w 0xb40008031014e 0x13407b40678236 0x2a6c58e81310113 0xb400080a70376)) (q (w 0x1fa033c03100ce 0xc405381bb1282 0x1fe033802d0002 0x19c018819705d1) (w 0x169c05f81dc812f 0x4c454d804d01fe 0x82203fc07f0062 0x52c0d58129030a))) (q (q (w 0x8fc04f807f02c2 0x405381bb0046 0x15344038067005a 0x4c454d804d01ee) (w 0x6ec24f80970062 0xc40168001014e 0xba404b899a80ff 0x2a6c03f81011282)) (q (w 0x401880a70376 0x3a4016c067005a 0x1b42033c0810063 0x25e05c807f805a) (w 0xc204ec98b0039 0xb4105409f8126 0x1be0dd806e8147 0x72052c4dd00b9)))) (q (q (q (w 0x75c00e40a789ba 0x2de268801c8167 0x72070c4cf0039 0x1fac00e40e3897a) (w 0x3a625b801c81cf 0xe42078c4b90039 0xb427840f9805a 0x4c601684f2825b)) (q (w 0xc8a0a0c3190039 0xc7c00e4143894a 0x53625d801c8293 0x140a0abc02d0a01) (w 0x12940ef415d805a 0x5960ed801c82bf 0x17120bfc31b0039 0x129434a4185894a))) (q (q (w 0x5b6016816c8313 0x12ba0c7c02d13dd 0xb42664191805a 0x65601684d28327) (w 0x13b20cbc02d09a9 0xb427f419d805a 0x68e0168510833f 0x21fa0d8c4a5144d)) (q (w 0x13ac00e41bd894a 0x72625282c2837f 0x28aa0e5c4a513ed 0x129450941cf894a) (w 0x74e25289e683a3 0x2bfa0eac02d0a59 0x129457a41d7894a 0x776016857c83b7)))))) (q (q (q (q (q (w 0x23220efc02d0add 0xb414b41e9805a 0x7f6016854483eb 0xf7a105c02d07b9) (w 0xb42e04213805a 0x86e0168b00842b 0xcca114c02d0ba5 0x12943ed424d805a)) (q (w 0x97e01684b284b7 0xb4a019c02d0065 0x12940f14261894a 0x9de016830e83c7) (w 0x1aca13ec4a50671 0xb40774281805a 0xa16016848481df 0xcea148c02d0815))) (q (q (w 0xb43094297805a 0xb42528074853f 0x26e016809a80eb 0x72151c02d0da9) (w 0x129422042a7896a 0x87e252821e8553 0x142a155c02d0f31 0xb413142ad805a)) (q (w 0xabe01682de84c7 0x72159c02d1785 0x12940f042b788c2 0xafe016858883c3) (w 0x72016c02d01bd 0x201c0c9401d814a 0x6742008b66814b 0xb0e39c873b01bf)))) (q (q (q (w 0xb3e38281d50e05 0x4ea169c1010099 0x73422b42d58746 0xb86063827685bf) (w 0xd8433783c90de1 0x1b8c1b082d485c7 0xb5636d86e706e6 0xe8c16a85770de1)) (q (w 0xb96237815685ab 0x1a3a174c3610275 0x28c37082c501b6 0x2f405d86ae81b7) (w 0x1c41cf80f5095a 0x22a4376812d087a 0x14c410c8619108a 0x11a40b681970326))) (q (q (w 0x6412286f10982 0x24d41bc802701b6 0x1b6c37386d90d1a 0xb54115866f06c2) (w 0xf2200cc4df0dd2 0x1bc2013c66f06c2 0x643718027048a 0x9e14b866e8033)) (q (w 0x28200cc0190dae 0x2cec1cf80010376 0xac4565845908aa 0x6f2038c46f0dd6) (w 0x67448e807112a2 0x290c0e58019048a 0xfbc00c83050dda 0x19bc1d386e10746))))) (q (q (q (q (w 0x26dc5a0407185d2 0x1b840cb89bd0d12 0x1741b086db0dce 0x28603886e30032) (w 0x2d0205dc1011681 0x1b9c0e582611302 0x1b8c05083c10db6 0x1b5a038c01900e2)) (q (w 0x65c422824508e6 0x1b82038c0710cde 0x1b9c2c683ad0862 0x19bc5a081010db6) (w 0x1bc400c816d0c52 0x1c4171401980e2 0x1b8c00c803080e3 0x1b9c23d401980e2))) (q (q (w 0x124c37640718db6 0x93c0ab82651566 0x1864314812d01fe 0x1304234816d0422) (w 0xc2050c01906c2 0xfc437840db9682 0x64a050c0190142 0xf5450e41bd905a)) (q (w 0x1b9c06d81cb81fe 0x137c5a042118db6 0x1c603882108433 0x642108c7b90339) (w 0x5cc0a5422b92da 0xa5434442618236 0x94459e4295861a 0x1b9c36d850484a3)))) (q (q (q (w 0xbf437180b11682 0xb8e310866e85ab 0x1b9c06a87bd0d1d 0x641e5827f10be) (w 0x28bc09640d5857a 0x1e8427d83610982 0x1b6c06a83af0326 0x17c40c740d58dce)) (q (w 0x35606a86ec831f 0x63a13fc0a10755 0x1b6437283b30982 0x1bc412b8018831f) (w 0x9fc06a81388033 0x1b8c1b086170dc2 0x57a00cc0190142 0x13040cf40a183e2))) (q (q (w 0x67e454819281ab 0xb840f8c2450e01 0xaf61e0882a84ff 0x48c08f85770d6d) (w 0xe5a170c3a3024a 0x11e2174c41d0506 0x1a8c1748779025e 0x48c0178b450e32)) (q (w 0x29c3738125023e 0x13245af81931252 0x210c1d1815d098e 0x47c09186b7032a) (w 0x2c2097c2e1024a 0x1adc09787490aee 0xe8c0928123023e 0xd845cb867c825f))))))))) (q (q (q (q (q (q (q (q (w 0xabc32e89cf13da 0xac3ba42af861a 0x1adc20c81cf05c3 0x48c08f81250922) (w 0x5840168700839f 0x73c0d8846715f6 0xa1c20c82af0eae 0x4bc35b841d0512)) (q (w 0x215c0c9882d03b6 0x48c08f8125032a 0x5ac3ba41b1868e 0x4380862d005a) (w 0x5ae16083f8805b 0x51a0e7c36106d6 0xe6c0a18007054a 0xb8423389c70476))) (q (q (w 0xa1c1418419005a 0x1adc20e841b0512 0x47c09281fb0922 0x90c33e402d8246) (w 0x1d5c3ba83ad0c5a 0x6c42c6802d0056 0x4bc35b834702ea 0x65442181db03f6)) (q (w 0xb6091811f024a 0x14c410b836102d5 0x1d2426f8b450a66 0x76c0c987a1005a) (w 0x4bc091811f024a 0x85c3fb865c805b 0x2d1402e81cf08be 0x7ec016802f0162)))) (q (q (q (w 0x4bc0928123023e 0xb401186e6805b 0xb620e841b146a 0x215c1f280c703e1) (w 0xe8c141835d032a 0xb415e87571056 0xf342de412f8eea 0x49426f8b450802)) (q (w 0x24a41438123023e 0x1cdc59887790326 0xb415e8775025e 0x4bc13f869a825f) (w 0xd74091811f024a 0x1d5c41583a30506 0x7c2091c02d057a 0x119c15881610c12))) (q (q (w 0x106409281230442 0x1074141835d023e 0xaf43ab882b0746 0x70c071411f805a) (w 0x484063830703ba 0x65442b82450e02 0xaf41d18757023e 0x1064016882b06ba)) (q (w 0x2992016c41f0506 0xb601687651662 0x2063c355032d 0x15cc140411f83be) (w 0x48e11388048243 0x43601682530219 0x18da092c02d0515 0xb4009412f805a))))) (q (q (q (q (w 0x2601680088027 0x29720a1c02d0c75 0xb453d4147805a 0x6c60168a0282d7) (w 0x2ab20e7c02d15d5 0xb446e41db805a 0x7c6016881e83bb 0x962110c02d0fd9)) (q (w 0xb449c423b805a 0x3e016800e84a7 0x146205ac02d0169 0xb41064259805a) (w 0x9fe0168730841b 0x8d2140c02d0689 0xb42184235805a 0xa1e01683ae8507))) (q (q (w 0x127a016c02d0395 0x6dc128415182a2 0x19620e5c25504ca 0x1b8c112806780ce) (w 0x16c59e42258046 0x89c0334225844a 0x89601186e3044a 0x18040d3802f0119)) (q (w 0x1dac11281cb02da 0x8940e5876f0056 0x542046c7690ed6 0x6ec132806f02aa) (w 0x7fc098408d811a 0x17405884c100ea 0x21143d08a0b01ee 0x12840cb8193087a)))) (q (q (q (w 0x8c0dd86e30ede 0x179411481f680eb 0x19ec0cb80bf108a 0x1b8c12282570dfa) (w 0x7d203ac0750046 0x19ec05f843502c2 0xa0459e86fd049e 0x6ec04684a11796)) (q (w 0x17202dc05b00ea 0x23d402e4075813e 0x65c42286e31416 0x1dac122876f0f76) (w 0x16e011876900b6 0x21140a8c4df02b1 0x188433d4155832e 0xc4040865901f6))) (q (q (w 0x8c3718197108a 0x16e046805b0dfa 0x14e16c80530155 0x65a046c35714a9) (w 0x137c38741598d2e 0x14f4127810c834f 0x9b4485410d8376 0x17c0d341cb84d6)) (q (w 0x67e0cf81ca834f 0x17e058805f0e1d 0x84472419f833e 0x67c379817915f6) (w 0x69c02f818503f6 0x9b4108842e8043 0x8435e813304ce 0x1152010c1a70e3a)))))) (q (q (q (q (q (w 0x24a448e84291156 0x9b41338193033a 0x69c38e80210e42 0x8442de402184d2) (w 0x84392826d04ce 0xfda010c1a70e3a 0x8c36c405f84a6 0x1ec58240218042)) (q (w 0x19b4007407b8042 0x4ce0bc81530c1a 0x4ea0a9c2c702fd 0x46c0a2419f86e2) (w 0x23c0a782048237 0x11540c5816f0ab2 0x100425483870522 0x24a440381950f92))) (q (q (w 0x8406580cf0326 0x11602281888197 0x7f20a2c845032d 0x25c1cd83a30a5e) (w 0x2c43b5874f0292 0xf0c52d81a2829f 0x25c1cd814f0126 0x1bb4058874f0292)) (q (w 0x118c153414f814e 0x53c00a800701ce 0x3404b81490742 0xa9c01785cc8313) (w 0x5400380e70312 0x3404b8149029e 0x1c1c18a8682829f 0x18c0e180ad01f6)))) (q (q (q (w 0x1c006801513aa 0x8c0a7815f03de 0x1dac1b480f880c7 0x57e2bb8790815b) (w 0xe6c1d180ad03ca 0x1ac04b816d0b9e 0x282031c063029e 0x14a2050c14f09c6)) (q (w 0x274410481ed026e 0x18a056c0210126 0x57c0a740638142 0x18c48383a3048a) (w 0x27c376406b80d6 0x67440e86388143 0x28601180a0826f 0x62618e815f8e9e))) (q (q (w 0x246c0008b9d026d 0x53a0c5c0970312 0x198c040870705be 0x624031806d00e6) (w 0x1cc3318217012e 0x18c0c4809700da 0x1b610b866280c7 0x1b407d81090469)) (q (w 0x18c03c82df0316 0x1c1a031c707029e 0x18e0318683052e 0x18e03180230dd9) (w 0x62448383a30aed 0x1b61228791029e 0x10043c4406380c6 0x21142aa86628213))))) (q (q (q (q (w 0xc820a7c6ed032e 0xc240a7809900e6 0x1cf404b8197108a 0xc74035806d00c6) (w 0x29c376406b82be 0x1cc04f88ca80e7 0x1d7430e870680e7 0x273c2df87d10486)) (q (w 0xd841bc874f061a 0x8c376806b0eba 0x2bc3a7407380e6 0x1ce07e80730142) (w 0x1bb404cc04d0061 0x1d72039c0730046 0x1ac03986830146 0x1ce04981a280d7))) (q (q (w 0x14aa001c0210005 0x842cb40a18042 0x3f6010884c815f 0x148a0a7c0211345) (w 0x84312415f8042 0x62e010861e8313 0x2c0a0b7c02102dd 0x844aa41a78042)) (q (w 0x7b601084088397 0x9320f7c0211649 0x843ec41f58042 0x816010826283ef) (w 0x16b2010c02100a5 0x8c55940498092 0x2ee01180ba80a7 0x87a093c29b024d)))) (q (q (q (w 0xb2400683470086 0x138c12e4043814e 0x49c12940438086 0xe72093c3990022) (w 0x23417742118592 0xff405d8030811b 0x141648127011a 0x4840c8408d8422)) (q (w 0x2344da891b0177 0x10c1cc80010592 0x94c48c8211024e 0x23616480110422) (w 0x61452081d10175 0x4021800d0f8e 0x5fc290803d0732 0x2ec000400d8592))) (q (q (w 0x211450585d0807b 0x24c42040bb832e 0x65c06389bd069e 0x234177828d00ba) (w 0xe84183800d0086 0x27c371400d8592 0xb243e6800c8087 0x345b5851e801b)) (q (w 0x2363de800d0226 0x232063c43d02e1 0x10ea046cae5058e 0x2942b0412187d6) (w 0x1192052c1cd0252 0x10ec45d81af092e 0x9c413782790242 0xbc0878113014a))))))) (q (q (q (q (q (q (w 0x13a052c6930d1e 0x7ec08780a51166 0x4865078186814b 0x48405284df04b9) (w 0x29608782710226 0x43c05284e10db5 0x1ffa090c245014b 0x23c405c84df00e6)) (q (w 0x1ce08784e10d1e 0x1ffc04983670415 0x204c1d284df005e 0x1cc34e84e10d1e) (w 0x16c2093c1211022 0x30606081298486 0x40406089df0529 0x3543288093014a))) (q (q (w 0x137c3ff869d061a 0x138434781211022 0x3060938073021e 0x204406083ad0251) (w 0xbc039869d0242 0x58409b4073814a 0x30635c810e814b 0x211407a80b911e1)) (q (w 0x2c43ff40d5832e 0x43a093c0930243 0xa3c0ac40d581aa 0xad429281210253) (w 0x1a740b080ed002e 0x29406a819d123a 0x1cc2c780c1021e 0x3cc077812680e7)))) (q (q (q (w 0x1a4c011868f01a2 0x1a740cb884500e6 0x252039c16101aa 0x34c48d409582be) (w 0xeb410140c1863a 0x57c2ce40d38aee 0x1a1c101868281db 0x43e1db84d681df)) (q (w 0x18a426083b702b9 0x48c154412182da 0x48434080fb17ba 0x91438240fb8f1a) (w 0x95c34086210247 0x1c12093c1910fa2 0x73434081378486 0x49c3c680fb0242))) (q (q (w 0x2c401186eb09be 0x48605c829e81f7 0x1d34011809f0dd5 0x228c12f40fb81f6) (w 0x18442038180824f 0x85c09341598942 0x3ec33080230dd6 0xc143c481bb0f12)) (q (w 0x49e07d866106e2 0x169a0aec0cf0575 0x85c42d81e703da 0x6c01041718102) (w 0x201c2e7820701f2 0x85c2a685490a82 0x5c406680f706e2 0x49c00087730d52))))) (q (q (q (q (w 0x198401186eb0102 0x6e340813701f6 0x1c1406181690465 0x1e3440680a1048a) (w 0x4ec1e4819503de 0x49c00087730d52 0x1f4042801b06e2 0x3ec33080230dd6)) (q (w 0x132c0f584568043 0x8410b80af0c2a 0x8c37580fb0cc2 0xedc1da83b10ee6) (w 0x19841b882ab0036 0x4ec01186eb01f6 0x1f607d866106e2 0x21607d819f0cc1))) (q (q (w 0x203405580e50305 0x2c7c2bf857b0a86 0x2141db878d0246 0xdc400d802100fa) (w 0x1bac07d8661042e 0xdc148401b8046 0x5cc0004021806a 0x1f63068000806b)) (q (w 0x1ba2042c1330001 0x6cc08d40a1850a 0xdc09440ab8046 0xb64107831101ea) (w 0x4ec04887d1105a 0xde14281910326 0x1d52057ca7d0001 0x31c25040c38f46)))) (q (q (q (w 0x3960da8260818f 0x1c4370881b0cdd 0x41c082819a81f3 0x27c15686d681f7) (w 0x1b940fa410580ba 0x27c12e411b8dd2 0x24c16a86dc813f 0x1b7442080a08247)) (q (w 0x6b400040a184ba 0x1260258048824f 0x27a046c3a30119 0x291402f413389be) (w 0x4de522825280bf 0xbdc0a7836d0409 0x5a6505825c8277 0x68a0b8c0b104b9))) (q (q (w 0x5ce04981218242 0x1fa0bfc25d06ce 0x12447941818726 0xa84349406380c6) (w 0x55a060c00d0182 0xc1425f41838982 0x5c60498170830f 0x7f20cfc0710dc5)) (q (w 0x764178408d811a 0x2e401941af9496 0xbe41ce41b581e6 0x1aa42c886b483cf) (w 0xff2083c1070216 0x404141410b85a6 0x1b5c038802683d7 0x2013c0230266)))))) (q (q (q (q (q (w 0x9c2db41ed80b6 0x8c0c040278dba 0x19a408686448303 0xd9c09041ef8d5a) (w 0x7d60b880308243 0x9e0998023004d 0x1b820dac7af0369 0x120a082c023020a)) (q (w 0x19bc3f48001021a 0x1b8c04686eb0c42 0x173c10c81051012 0x65c42286d702da) (w 0x137c12e81910ae6 0x4cc01180270032 0xc1c28941058062 0x2e40c5839b0b3e))) (q (q (w 0x7f41d180f505ce 0x173c346842106ce 0x65c4de884502da 0x4cc0f586e28267) (w 0x9c0c080230db6 0x2d0404880230dae 0x9e26f802304ba 0x2fc3378121033d)) (q (w 0x1b5c12e81a30726 0x8c08280270162 0x137c0a2825d1416 0x2341b381b4804f) (w 0x4341a04091858e 0x42c1bc804c820b 0x6e00d87688217 0x1b02090c001057e)))) (q (q (q (w 0x16a099c2f50d92 0x8c3768121060a 0x1e1c2388182828b 0x6060b68629004e) (w 0x12c4256832b0625 0x16cc0c08401033f 0x22a4049808f0316 0x73406480d10326)) (q (w 0x73412d8031020e 0x7d401381931152 0x211407a81450036 0x9c3db4107832e) (w 0x124c056821c8303 0x115417d816705b6 0xe8433482b108b6 0xc1c20b832b0446))) (q (q (w 0x73420084b1095a 0x64c4548929100e 0x5a2056c1950f92 0x211405681678162) (w 0x2fc06480cd032e 0x95c52d40ad8172 0x3d40c38181015a 0x5140cb8845020e)) (q (w 0x16e090805b0036 0x29b2056c2d70571 0x2e40c281e7058e 0x54c53641078f06) (w 0x9c01186e902fe 0x48412b81068243 0x1eb444987830172 0x16c0138767004e))))) (q (q (q (q (w 0x6340b0822e820f 0x14dc0c2805b0156 0x2ae0e680270322 0xe4c0f382c71075) (w 0x9c01181850156 0x7d4055c0b900b6 0x974046883a8243 0x173c09083930162)) (q (w 0x16c01180ab02da 0xcc418080fc8157 0x10440ff853308be 0x16cc149819f10fa) (w 0x1e540e5818b0b3e 0x344047843f05f6 0x5b430c80c9019a 0x7340c988a91252))) (q (q (w 0x18c4ca41218062 0x282c02d81070242 0x8c2418197108a 0x210408d4063830e) (w 0x18c05881f50dda 0x9c01180ab09f6 0x2e418181e680c7 0x19ec0c282570ed6)) (q (w 0x65c4228167017e 0x8c03186e30186 0x18e03f805b004e 0x2ae0f48b290411) (w 0x16cc0cf81df0805 0x30e07d818b0bbe 0x15cc45484530192 0x24c04783850322)))) (q (q (q (w 0x16c0c2879b0156 0x40c98807039a 0x3d4011802700c6 0x1eb202dc197108a) (w 0x3d4013800103be 0x18c0cb884500b6 0x16e01185d103ea 0x1004449810d0cbd)) (q (w 0x7bc0c585b3033e 0x1244049808f0102 0x34405f81cd004e 0x64c45480310192) (w 0x18e114805b0036 0x8b406f80ad0521 0x1ec2d185b3033e 0x3440c988a90106))) (q (q (w 0xb9c01880c9019a 0x19bc086864b0272 0xe7c34686e9017e 0x211407a80270046) (w 0x16c00d8063032e 0x1ee082811680c7 0x562031c06303e9 0x1b7401380230376)) (q (w 0x16c011806305fa 0x9c011803c80c7 0x1b2c0d5403d80c6 0x22fc1178161035a) (w 0x1ec0e681bb02f6 0x16c011809304ba 0x14dc06880b9007a 0xc401381850322)))))))) (q (q (q (q (q (q (w 0x4e2031c07f03ea 0x1ee01180b9117e 0xdc01982c70db9 0x1ba403d825d1682) (w 0x2e434686e5004e 0x19bc086864b06e2 0xce0118393017e 0x1a845a080910141)) (q (w 0x19bc08680330162 0x9c01180bf0726 0x1fc031805b007a 0x73404780c28067) (w 0x64c45480c901a2 0x22d201bc1910ae6 0x405582090f36 0x18c049803680c7))) (q (q (w 0x114c0688193100e 0x1fc0e681850002 0x8c013803d0066 0x178c232403783ea) (w 0x60c0c5846f003e 0x1e6c36e81e90276 0x173c34686e50726 0x1014378816d0c52)) (q (w 0x3d40cb85a9030a 0x232031c197108a 0xc40b681230b9e 0x18c1c980b104ba) (w 0x9c02d8033006e 0xce03f803d0046 0x8c371810d00cd 0x1d9c05f867b023e)))) (q (q (q (w 0xcc01186e3004e 0xb3a019c07f00b6 0x5bc14840378526 0x67c0658387022a) (w 0xdc10084ad0962 0x16bc2ce80eb05ce 0x23c045800302be 0x1c0c34886ff0126)) (q (w 0x840c988a90dae 0x8c018870506b6 0xe0cc8033004e 0xcc01181710dad) (w 0x3d40188003006f 0xa4a001c197108a 0x24c047808b01da 0x9c0ef8702807b))) (q (q (w 0x4011805b8dae 0xc2001c0330006 0xcc02d4037806e 0x31c56c405b8046) (w 0x1c0c02d80010376 0xc0c989290e0a 0xe0198027006e 0x64c494803d10f9)) (q (w 0x1bec0608670806f 0xdc06780bd007b 0x9c381869105ce 0x1b5c049825d0e0e) (w 0x16c00080330046 0x3d401980eb0006 0xf201bc197108a 0x3d434881a7019e))))) (q (q (q (q (w 0xc0407e814f0396 0x1bfc10d845f0662 0x1c1c37e87030d22 0x65c422816d0c32) (w 0x24c12e808f004e 0x7fc001805b0002 0x8c01986d7006e 0xde018803301d6)) (q (w 0x3d40b180b9117d 0x21140018037021a 0x1934049825d032e 0xcc01186d70102) (w 0x1b5c0138703023e 0x1c2a01ec0230066 0x1bfc0fb8aef0276 0x6ec08686710d22))) (q (q (w 0x173c01b80030dfa 0x19340cb884502da 0x1bdc01186d70102 0x1c0c08f8033007a) (w 0x8c01986d7004e 0xf9c12e40038062 0x24c02682d3004f 0xce01186d70006)) (q (w 0xc201bcb850005 0xf604f80030216 0xb8a02dc0230dae 0x8c0cb8845007a) (w 0xca01bc03700b6 0x65c0d188450ab6 0x24c01340338682 0x3fc0118071009a)))) (q (q (q (w 0x65c42280f70006 0x11b2001c0370066 0x44039827104ea 0x852013c0150016) (w 0x2019c09b03e6 0x12c000403782f2 0x12e09f8000807b 0x202dc1ab0001)) (q (w 0x5dc00040638372 0x1ee0db800080cf 0x203fc1a50001 0x220c00040818366) (w 0x2460cc85948107 0x204fc1d30001 0xec00040a1828e 0x2ae53080008077))) (q (q (w 0x2056c9270001 0x6c400040bf82d6 0x30e54580008183 0x2063c15b0001) (w 0x2d6c00040c9839e 0x33658a80008197 0x2067c8010001 0x184400040d182f6)) (q (w 0x3e007800081d7 0x2076c5db0001 0x52c00040fb95f6 0x41609e800081fb) (w 0x2083c5510001 0x83400040c5818a 0x43613f80008217 0x208ac2810001)))))) (q (q (q (q (q (w 0x1a4000411b856e 0x47e1dc800080d3 0x2090c79f0001 0x394000412387e6) (w 0x1be037800081cb 0x209cca930001 0x664052413d9626 0x1260248000814b)) (q (w 0x17a000c1330001 0x137c0e482c7050e 0x426084878280bf 0x742099c2dd0651) (w 0xa09fc00309de 0xf40894145848a 0xb1c00081bf015e 0x29c001803700d2))) (q (q (w 0xc16380af030a 0xa053c5390003 0xf406a40af8486 0xac414682f51226) (w 0x1ee420082910b7a 0xc0338161033a 0x1e1c238810e8227 0x5cc378410f8226)) (q (w 0x43c02e806506ce 0x108a087c16d0b9e 0x71c23a811388ee 0x96c06f829d0596) (w 0x1bb43c187910212 0x7b405780ef021e 0x1ee40b685cf0036 0x5840c988a9033a)))) (q (q (q (w 0x100417d83ec81bf 0x43e536819d123a 0x1cf43c881f70275 0x43c37686ad0eee) (w 0x6443e8816d0b9e 0x6c0f680af01de 0x2e3206fc0df02c2 0xa433180a1022a)) (q (w 0x33c2b480cd0106 0x16b40eb81d10092 0x3418286ed00da 0xa6001816d0c32) (w 0x5b4300843f0565 0x44c33c404994da 0xbdc14e82cb038e 0x1e44084825b03ae))) (q (q (w 0x124376873d0f06 0x1ee40b686290b9e 0x3bc0c988a9033a 0x6c0f68029015e) (w 0x6e053814501be 0x8f404f81e114e9 0xa014c0030cda 0x8fc00140498166)) (q (w 0x29e124800280db 0xa059c2470005 0x39c0014037806e 0x36606c800281bf) (w 0xa06bc0d70005 0x8f400140e78472 0xd601a80028213 0xa033c0670005))))) (q (q (q (q (w 0x8dc001410f82ca 0x4ee12580028227 0xa048c0910005 0x241c00141478482) (w 0x27604e80028297 0xa04fc09f0005 0x2fc00140ad815a 0x53e5838002817f)) (q (w 0xa064c0c90005 0x5f400140cd819a 0x3b6076800282a7 0xa05ac0b50005) (w 0xb1400140fb81f6 0x416082800282b3 0xa0adc1d10005 0x43400140c5818a))) (q (q (w 0x45608a8002821b 0xa08dc11b0005 0x47c001406980d2 0x57e3368002823f) (w 0xa091c1230005 0x1bc00140e581ca 0x58e489800280df 0x3a001c0850005)) (q (w 0xe7c25840838106 0x15e045805700b2 0xa9a02cc07d0105 0x1f609180df0292) (w 0x19637880650cdd 0x6c05880bb00b9 0x4bc063401b8046 0x32425081750206)))) (q (q (q (w 0x48c0fc806f015e 0x18c08340838036 0xf44588174810b 0x8c2041c0830117) (w 0xe7205dc05d06ce 0x7741688063170e 0x19c01b80a703c6 0x112c0ec81f0814f)) (q (w 0x2cc0ee80630942 0x2ce07280a7006e 0x3261cf86bf0de1 0x1f7206fc06d0011) (w 0x30c04d803304b2 0x37c08e806300ee 0xc5c06a80a70166 0x173c4de80bb063a))) (w 0x29d4183816d032e 0x6c07281ed0106 0x19c03700ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472370967797806),(1,129202952192046),(4,98967590600839),(6,14698537099),(7,810742502202130478),(9,98967590600851),(11,1053922586415644778),(12,119309226369078),(13,8855473106454880731182),(14,14362230870),(16,58830448975883),(17,183),(19,1925315),(20,579422134675060176569446064174),(21,68727195181163),(22,123709488119965),(23,1892466),(24,22),(25,4665508872173330828221719985938478),(26,11611234350),(27,15771983918),(28,113812943519879),(29,7158129427602614665262),(30,113809051148334),(32,129207784136843),(33,123157516910679),(34,76472675612894111827583091),(35,596758736424455115553405264077),(36,12148170866),(37,92919940833326),(38,123705259122711),(40,70730241089747271422206090),(41,132503232192566),(43,111834272426507672301527059),(44,98967456170030),(45,96768433111086),(46,14362787926),(47,71032915311551844401561715),(48,123709555024025),(49,132503030800430),(50,106394770104841417586827318),(51,11476754478),(52,1035941725963640878),(53,131956496031856),(54,181),(55,16174546990),(56,123707273224246),(57,94018043199622),(58,14362787895),(61,11879653422),(62,4584366846801696243785426157846574),(63,97318255845422),(64,11879686190),(66,1085481320992268334),(67,1657393389933256807),(68,157245263511607),(69,8486434619093878202414),(70,12987566294214371975255),(72,128657021624367),(74,212942008510136900825406062598),(75,155),(76,15100739639),(78,93468824330354),(79,819739803905843246),(80,98967925874734),(81,745501),(82,1400879),(85,101716235460654),(86,8670987648019867975726),(87,157),(88,1761394),(90,8670956116774760235165),(91,134704470073458),(93,103371644043208283000676434),(95,11879473198),(96,98967925932078),(98,8670987648019868229678),(99,128104447197230),(100,916151800031929279537000103990),(101,792726452680319022),(102,8080547699380926505006),(103,932338592495231022),(104,1058470171943985198),(105,702630269064978523),(106,986382336437338246),(107,14698127515),(108,14698111123),(109,14362787992),(110,50583642456093),(112,139104664068210),(113,1099002567986659442),(114,1085493966248714286),(115,1466523),(116,15235440754),(117,8597218666330316947502),(118,129204562903086),(119,1135039057962623004),(120,15235178610),(121,19193348118),(122,2342938),(123,2342934),(124,856722517306436613118012088374),(125,129758144512046),(126,8486322025807008301102),(130,986394982834462766),(132,11946770586),(133,1085466478256726062),(134,96767761915950),(135,12013690994),(136,873796743799586950),(137,1466539),(138,11275608110),(139,981884784526180375),(140,873791246241448070),(141,71031549932690281230909486),(143,1135039063265132590),(144,932341891030114350),(145,873792345753042990),(146,116561924391106),(147,96768432914478),(148,56630687948874),(150,206715971502168),(152,206715971502136),(153,269901155141171480829934780422),(155,69823768112993932202819778),(156,132506721787950),(157,2072749),(158,127005002899502),(159,1288129560395792499),(160,120410819158130),(161,98968060395688),(162,253),(163,173),(164,120410684416114),(165,120960977617043),(166,14161436786),(167,129207314825355),(168,157245666410551),(169,129207784521867),(170,15503638583),(171,208915598835820),(172,120960977658003),(173,819748601005752435),(174,262473514831676750677873877019),(175,12148097178),(177,120410953302163),(182,413),(186,126458199982195),(194,15436898419),(196,1824007879146037254),(199,62477407509958681201685172551951253558),(200,432),(201,420),(203,428),(206,424),(212,13825630351),(215,9298244509318107488398),(222,343),(224,123159128227894),(226,1288129559455817782),(234,517972787932479526),(237,123708749922457),(238,98967590625448),(239,6912663599),(240,950359589014364275),(242,1139534415481421978),(244,647190),(245,123709756555417),(246,128657893621806),(252,16174686254),(254,193520556802135),(265,12987642848257789141079),(272,8302021240799134081227),(277,385066),(285,8670983143871089336523),(297,1013431426891710658),(301,916151800253308249208303517746),(315,517964540790104090),(317,1035948325181448397),(318,579422134970316159343226077299),(337,63779392602162),(339,8338914725095779025010),(353,70730646877534465519370282),(358,8670956114573656211590),(370,208923115102324),(393,12470404365078758055954),(434,68725987041367),(452,1558296054712647754),(463,8634112154473641828406),(484,68725987016733),(492,563013181850222680),(499,123709487841433),(521,8892384612299277197510),(546,1621357445551800360),(564,68727194976312),(635,15906717917),(638,131953609793590),(668,16107962574),(699,8389550172),(706,120410617782426),(710,208915598827612),(711,1035908187906162790),(725,3187027),(726,1080944184179867760),(740,3514715),(742,15705358563),(746,3514721),(754,157236001693722),(761,4612203994514123972650),(779,68725987041368),(847,76473450488742895968469198),(870,188022327492633),(988,3481959),(992,1058466873409683663),(1000,3547423),(1019,15101296793),(1032,1134987379708313724),(1038,3481903),(1056,1008923976489705526),(1058,3514655),(1105,16174678121),(1108,3449203),(1115,12765709907790410670109),(1127,1135037413930401964),(1129,76171219020333934464827560),(1139,113810661818503),(1140,1666400589322010674),(1148,129207784038539),(1160,1135026963334570077),(1246,3514711),(1269,1135039612953878729),(1276,14020088509202183315548),(1285,19193847863),(1309,1135039063265132714),(1314,127007486197961),(1320,1049465171377447046),(1338,8634062630277010899082),(1390,1135033558256984169),(1422,123706870669465),(1440,117659959230487),(1479,108203104088588605979025455),(1504,9298240005716868702286),(1509,16175128745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xca03bc1f911a5 0x9ec0924033812e 0x2ea01cc03d0072 0x7b406a8039037a) (w 0xa9c18381490282 0x173401980b100ce 0x2dc0714083806e 0x21401c80090282)) (q (w 0x141c34f40858162 0x3840ee8063093e 0x2ec18380e30426 0x173c06b80b100ba) (w 0x2140cb89bd02da 0x19c04180d901aa 0x6c07285cd0066 0x17943714063806e))) (q (q (w 0x2e40c887d100c6 0xcc058805d0106 0x7e408240338226 0x6a40ad40638212) (w 0x6c03180e70006 0x54a041c0010066 0x46c166814f01d2 0x50c02d803b0096)) (q (w 0x18c024810f0216 0xcc00d80e50106 0x4c07581388107 0x56c0af81090216) (w 0x7e4066408581ca 0x216019801b010a 0xfc1ce84f70939 0x49c075804b0232)))) (q (q (q (w 0x42c0a1805b0076 0x2140318049021e 0x6c07280330106 0x239c090401b8046) (w 0x28c3b04033807a 0x2bc48880ef0b1a 0x18a40c2811f03da 0xee00d814502da)) (q (w 0x2c400e8a0b00c9 0x1f4401d801d815e 0x5140b685cf0322 0x44401e80588093) (w 0x12e04e815f0212 0x12c01b804903d9 0x25c29c803b00d2 0x10602080ac8077))) (q (q (w 0x106020809f0159 0x1282024cbc10585 0x20e0fc806381d6 0x10201dc03b006e) (w 0x2c403a4041830a 0x1d840518686810b 0x18a405789110b1a 0x7400d814502da)) (q (w 0x5b42e781910fa2 0x8c01d81ed028a 0xd7c03c80308037 0x56411082530532) (w 0x5d400d831d02c6 0x264378401d8246 0x18a41d1858d03b6 0x5b41cd858503ca))))) (q (q (q (q (w 0x740af810903c2 0x48a00ec08b0036 0xa01dc03700a2 0x27c01d8029009e) (w 0xe72014c01d02ea 0x32a01dc3c1008a 0x262007c00f0142 0x6c036800900c2)) (q (w 0xc5c01d80c9006a 0x64c45483070036 0xdc13e8a7506b2 0x1c00e809f02b6) (w 0x2c74044401d8052 0xe6a004c06d0012 0x1f2014c3bd0282 0x12c2e680b10072))) (q (q (w 0x6c014800d0002 0x53c07480d08003 0x94050805a801b 0xc0af800d0236) (w 0x19c03e400d806e 0xa60af8058804b 0x9401cc14d0211 0xee00e800d0b9a)) (q (w 0xec1d0803f0051 0x9404e81090222 0x9600e800d0b9a 0x9401a806d001d) (w 0xa6080810c801f 0x2c4007807f01b6 0x29d401c801b003a 0x40068025000a)))) (q (q (q (w 0x8ec0ba4001803a 0x18a002c50d07ee 0x1408f800d8216 0x3b423680fb02be) (w 0x160c280370082 0x211407b80a3022d 0x17cc3ad400f832e 0x3ba00ec7590ec2)) (q (w 0xb601680258146 0x1741868a0b0191 0x64c4548197108a 0x1ac016801c8073) (w 0x7401c81610036 0x5140b0812300d6 0xb6000801b000a 0xb4019806d0141))) (q (q (w 0x294402388ce8067 0xf403f84a1093e 0x1401981af0826 0x51401a801b0002) (w 0x7405780248067 0x30200ec00502c2 0x134337402580da 0x128402780c68073)) (q (w 0xd401681f900ee 0x14019814500ce 0x1bb2016c0010036 0x211401a801d0012) (w 0x13f2004c025032e 0x1fc07b8029009a 0x1240cb88450012 0xe2004c00502c2)))))) (q (q (q (q (q (w 0x65c42280f7001e 0x1bc080800f81fe 0x514019802d0012 0x992004c01b0002) (w 0x3f401480ab001e 0x21c408400f8036 0x2fc2c780170b5a 0x5140b68601001e)) (q (w 0x239c067400f80d2 0x4a007c00f007a 0x20403d815b02be 0x27c0274017824e) (w 0x1c0ad4017802e 0x14004800f002e 0x19ba002c0010036 0x12003c0710146))) (q (q (w 0x36a002c0090106 0x1ec58e80098162 0x1400d806d03ba 0x1c40e2400f806a) (w 0x65c4228a0b0dc2 0x23e4025401780ba 0x4ec0a180f1018a 0xe001810902be)) (q (w 0x400180f1023d 0xe002800f0212 0x1b7200ec0690095 0x1bac33786f1116e) (w 0x172404286e100e2 0x51400e801b032e 0x1400780010006 0x3c0af8109001a)))) (q (q (q (w 0xac3764001812e 0x2001c6eb0de2 0x282c00140018046 0x1740cb8845028a) (w 0xbc076800109be 0x54400040058002 0x1b82006c197108a 0xe8c183830d0736)) (q (w 0x1bac37889f911d2 0x3431488a90dda 0x140e1816d0326 0x426f805d028a) (w 0x16000802f006e 0x57c0ad81470025 0xbc0028001027a 0x45403740058002))) (q (q (w 0x1600280011796 0x210437183b707b1 0x12006c6f10cde 0x600084e1012e) (w 0x2002c30d01b9 0x61451d400f814a 0x1d6a009c00f028a 0x2e3a00dc02b01a6)) (q (w 0x763c3878d15ba 0x6c2bb83a30295 0x70c001825b003a 0x2bc0ad81090122) (w 0x6743dc800f028a 0x400981931152 0x4e0ef8000801f 0x58400dc2e508cd))))) (q (q (q (q (w 0x4c3c384c10456 0x614000816d0c52 0x2bc05e866e803b 0x4c409680a9012a) (w 0x4d445180550d1a 0x3d40cd816d0c32 0x1bc426083470062 0x67440e8197108a)) (q (w 0x5b4314801b02c2 0x1ba402986f10982 0x6140a28001003a 0xc4a00dc00f02ea) (w 0x17b42f885ab0312 0x4c41518327088a 0x4ac0ff820108d2 0x23c260816d0c32))) (q (q (w 0x282c07a80570342 0x20740cb88450062 0x1a940c988a9033a 0x124400080130f0e) (w 0x15dc09981568027 0x4d400f81d4803b 0xc407a8021003a 0x5b43148197108a)) (q (w 0x1bc41cf84c10dd6 0x1a3437286e90192 0x6c0c988a90026 0x3e0a2800f0002) (w 0x400780a502bd 0x3e0aa8001812e 0x175437180af00c9 0x7ac26f805d032e)))) (q (q (q (w 0x1b740f484df1682 0x1b8400381c08027 0x51400780010026 0x65c2ea808c800f) (w 0xd8c0ae83888027 0x185c186830104ee 0x1b9400986e1074a 0x1740cb85c905ce)) (q (w 0x1bc4000800709be 0x4e2298145001e 0x1f0432583070d99 0x3e416381370fee) (w 0x17244de80130dc6 0x1c26f805d032e 0x51400786f10002 0x3c0a286ed0006))) (q (q (w 0x291405a800c8007 0x1b82006c4df058e 0x1bc4371800d06ca 0x12006c4df00ba) (w 0xfdc33786e10746 0x174006807100be 0x7f2002c01909be 0x1743718841031e)) (q (w 0xfdc12980f8801b 0x18642e4800d13d6 0x140b681970b9e 0x137c02e80030922) (w 0x3c00c86f1000e 0x8c0008421028a 0x22001c0b10003 0x1d2002c0230002))))))) (q (q (q (w 0xf2433740038006 0x8c0a286f11082 0xa003c0010162 0x10c05780070046) (w 0x8c00080b100ba 0x40f580048003 0x8c08083e7002e 0x2c000c001000a)) (q (w 0x1613980008007 0x2003c26f0001 0x5400040098022 0x3613880008017) (w 0x24001800b00e5 0x2601380008007 0x2c2007c0970741 0x65c42284e3027e))) (q (q (w 0x4001800b0e22 0x34002800e8023 0x3cc05c815a800b 0x138436d8093005e) (w 0x1c4c15a81290e3e 0x440cb8845000a 0x2c38680090e46 0xbba000c0010006)) (w 0x68001000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h60 h61 h79 h94 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1355,Z2499,Z3826⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z2783,Z3956⟩,⟨(R u96 Z822 96),(R u40 Z2025 40),(R (R Z3199 u30 30) u61 61),Z4058⟩,⟨Z1071,(R Z2270 u124 124),Z3579,Z4153⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1425 96),Z2594,Z3862⟩,⟨(R Z561 u79 79),Z1790,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4000⟩,⟨(R u82 Z910 82),Z2111,Z3318,Z4093⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3661,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u94 Z1528 94) 96),(R u60 Z2656 60),Z3886⟩,⟨(R u15 Z622 15),Z1882,(R u60 Z2966 60),Z4022⟩,⟨Z950,(R u98 Z2160 98),Z3434,Z4113⟩,⟨(R Z1231 u72 72),Z2358,Z3733,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z434 65),(R u96 (R u94 Z1646 94) 96),Z2736,Z3935⟩,⟨(R Z668 u79 79),(R u98 Z1937 98),(R u127 (R u123 Z3062 123) 127),Z4040⟩,⟨Z1023,Z2223,Z3506,Z4132⟩,⟨Z1285,(R u63 (R u15 Z2392 15) 63),Z3784,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),Z2525,Z3830⟩,⟨Z522,(R u98 Z1742 98),Z2794,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,(R u94 Z3221 94),Z4062⟩,⟨Z1076,(R Z2297 u61 61),Z3594,Z4158⟩⟩,⟨⟨(R u65 Z128 65),(R Z1444 u124 124),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z575,(R u98 Z1827 98),Z2922,Z4007⟩,⟨Z917,(R u34 Z2122 34),Z3325,Z4097⟩,⟨Z1167,Z2335,Z3686,Z1167⟩⟩,⟨⟨Z342,(R u94 Z1533 94),Z2680,Z3922⟩,⟨(R u15 Z630 15),Z1893,(R u60 Z2978 60),Z4026⟩,⟨Z966,Z2172,Z3460,Z4117⟩,⟨Z1242,Z2363,Z3739,Z1242⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z3941⟩,⟨(R u94 Z700 94),(R u40 Z1959 40),(R u60 Z3083 60),Z4044⟩,⟨Z1037,Z2230,Z3536,Z4136⟩,⟨(R u18 Z1296 18),(R u63 Z2399 63),Z3791,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨(R u15 Z530 15),Z1764,Z2859,Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),Z2080,(R u63 Z3235 63),Z4082⟩,⟨(R u82 Z1109 82),Z2307,Z3620,Z4164⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u123 Z2622 123),Z3877⟩,⟨Z614,Z1852,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨Z934,(R u34 Z2131 34),Z3333,Z4103⟩,⟨(R (R Z1181 u95 95) u119 119),Z2342,Z3704,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z406,(R u96 (R u94 Z1539 94) 96),(R Z2699 u124 124),Z3927⟩,⟨(R u15 Z634 15),Z1901,Z3001,Z4030⟩,⟨(R u18 Z985 18),(R Z2193 u59 59),Z3465,Z4121⟩,⟨Z1254,Z2368,Z3759,Z1254⟩⟩,⟨⟨(R Z484 u2 2),(R u98 (R u65 Z1692 65) 98),Z2755,Z3945⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u60 (R Z3092 u59 59) 60),Z4049⟩,⟨Z1048,(R u60 Z2242 60),Z3542,Z4142⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u40 Z2446 40),Z3799,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z1410 60),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z542,Z1777,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3995⟩,⟨(R u82 Z901 82),Z2096,(R u63 Z3267 63),Z4088⟩,⟨Z1129,(R Z2324 u111 111),Z3641,Z1129⟩⟩,⟨⟨(R u1 Z213 1),(R u94 Z1479 94),(R u123 Z2634 123),Z3882⟩,⟨Z618,Z1874,(R u123 Z2953 123),Z4017⟩,⟨Z938,(R u98 Z2148 98),Z3341,Z4108⟩,⟨Z1215,Z2348,Z3719,Z1215⟩⟩,⟨⟨(R u1 Z421 1),(R u94 Z1545 94),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z663,(R u40 (R u34 Z1916 34) 40),(R u127 (R u123 Z3055 123) 127),Z4036⟩,⟨(R u82 Z1007 82),(R u123 Z2199 123),Z3495,Z4127⟩,⟨Z1273,Z2380,Z3764,Z1273⟩⟩,⟨⟨Z512,(R u98 Z1730 98),Z2767,Z3951⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),(R u40 Z2014 40),(R u60 (R Z3096 u59 59) 60),Z4054⟩,⟨Z1064,Z2256,Z3572,Z4146⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R Z2484 u111 111) u128 128),Z3806,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),Z2511,Z3827⟩,⟨(R u15 Z519 15),(R u98 Z1737 98),Z2787,Z3957⟩,⟨(R (R Z825 u72 72) u79 79),(R u40 (R u8 Z2027 8) 40),(R (R Z3200 u30 30) u61 61),Z4059⟩,⟨Z1072,(R Z2273 u124 124),Z3582,Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1426 96),Z2598,Z3864⟩,⟨(R Z563 u79 79),Z1791,(R (R Z2911 u104 104) u128 128),Z4002⟩,⟨(R u82 Z912 82),Z2114,Z3319,Z4094⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2329,Z3670,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u94 Z1529 94) 96),(R u60 Z2665 60),Z3918⟩,⟨Z626,Z1886,(R u60 Z2968 60),Z4023⟩,⟨Z960,(R u98 Z2161 98),Z3437,Z4114⟩,⟨Z1235,Z2359,Z3735,Z1235⟩⟩,⟨⟨(R u65 Z440 65),(R u96 Z1649 96),Z2745,Z3936⟩,⟨Z671,(R u98 Z1948 98),(R u127 (R u123 Z3063 123) 127),Z4041⟩,⟨Z1025,Z2224,Z3517,Z4133⟩,⟨Z1286,(R u63 Z2394 63),Z3786,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u123 Z1376 123),Z2537,Z3833⟩,⟨(R u15 Z524 15),(R u98 (R Z1745 u66 66) 98),Z2802,Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,(R u94 Z3222 94),Z4064⟩,⟨(R u18 Z1083 18),(R Z2299 u61 61),Z3595,Z4159⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R Z588 u16 16),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨Z922,(R u34 Z2125 34),Z3327,Z4098⟩,⟨(R (R Z1177 u95 95) u119 119),Z2336,Z3697,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z345,(R u94 Z1535 94),Z2692,Z3923⟩,⟨(R u15 Z631 15),Z1894,Z2990,Z4027⟩,⟨Z967,Z2174,Z3462,Z4118⟩,⟨Z1247,Z2364,Z3741,Z1247⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u94 Z716 94),(R (R Z1984 u7 7) u55 55),(R u60 Z3085 60),Z4045⟩,⟨Z1038,(R u60 Z2233 60),Z3538,Z4137⟩,⟨(R u18 Z1297 18),(R u63 (R u15 Z2401 15) 63),Z3792,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z1398 60),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u15 Z531 15),(R Z1768 u36 36),(R u40 Z2871 40),Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),Z2086,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4084⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2311,Z3632,Z4166⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u123 Z2628 123),Z3879⟩,⟨(R Z615 u68 68),Z1860,(R u123 Z2940 123),Z4012⟩,⟨Z935,(R u34 Z2134 34),Z3335,Z4104⟩,⟨(R u96 Z1210 96),Z2343,Z3706,(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z411 1),(R u96 (R u94 Z1540 94) 96),Z2700,Z3928⟩,⟨Z651,Z1903,Z3010,Z4031⟩,⟨(R u82 Z997 82),(R Z2195 u59 59),Z3467,Z4123⟩,⟨Z1256,Z2369,Z3760,Z1256⟩⟩,⟨⟨Z486,(R u98 (R u65 Z1694 65) 98),Z2757,Z3948⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u60 (R Z3093 u59 59) 60),Z4051⟩,⟨Z1051,Z2250,Z3543,Z4143⟩,⟨(R u82 Z1322 82),(R Z2458 u16 16),Z3801,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u60 Z1414 60),(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨Z547,Z1778,(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨(R u82 Z906 82),Z2102,(R u63 (R u60 Z3269 60) 63),Z4090⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R (R Z2325 u111 111) u125 125),Z3642,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1481 94),(R Z2643 u119 119),Z3883⟩,⟨(R u15 Z619 15),Z1875,(R u123 Z2954 123),Z4018⟩,⟨Z940,(R u98 Z2151 98),Z3359,Z4109⟩,⟨(R u96 Z1217 96),Z2349,Z3721,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u94 Z1551 94),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨Z664,(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3056 123) 127),Z4037⟩,⟨(R u82 Z1009 82),(R u123 Z2204 123),Z3496,Z4128⟩,⟨Z1280,Z2381,Z3765,Z1280⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1731 98),Z2768,Z3952⟩,⟨(R u96 Z815 96),(R u40 Z2019 40),Z3177,Z4055⟩,⟨Z1065,Z2258,Z3574,Z4147⟩,⟨Z1341,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3808,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),Z2512,Z3828⟩,⟨Z520,(R u98 Z1739 98),Z2789,Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2031 8) 40),(R (R Z3201 u30 30) u61 61),Z4060⟩,⟨Z1074,Z2276,Z3591,Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1432 96),Z2604,Z3866⟩,⟨Z565,Z1794,Z2912,Z4005⟩,⟨(R u82 Z914 82),Z2115,Z3321,Z4095⟩,⟨Z1158,Z2332,Z3683,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u94 Z1530 94) 96),(R Z2670 u36 36),Z3920⟩,⟨Z627,Z1887,(R u60 Z2969 60),Z4024⟩,⟨Z961,Z2166,Z3452,Z4115⟩,⟨Z1236,Z2361,Z3737,Z1236⟩⟩,⟨⟨(R u65 Z446 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨Z678,(R Z1955 u104 104),(R (R u123 Z3068 123) u124 124),Z4042⟩,⟨Z1027,(R u60 Z2226 60),Z3521,Z4134⟩,⟨Z1288,(R u63 Z2396 63),Z3787,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u123 Z1387 123),Z2538,Z3835⟩,⟨(R u15 Z525 15),Z1746,Z2804,Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),Z2076,(R u94 Z3223 94),Z4080⟩,⟨(R u82 Z1103 82),(R Z2300 u61 61),Z3596,Z4161⟩⟩,⟨⟨(R u65 Z130 65),Z1464,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R Z612 u68 68),(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨Z924,(R u34 Z2126 34),Z3328,Z4101⟩,⟨(R (R Z1179 u95 95) u119 119),Z2339,Z3699,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u94 Z1536 94),(R Z2695 u124 124),Z3924⟩,⟨(R u15 Z632 15),Z1898,Z2997,Z4028⟩,⟨Z970,Z2179,Z3463,Z4119⟩,⟨Z1248,Z2365,Z3756,Z1248⟩⟩,⟨⟨Z455,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨(R u15 Z737 15),Z1997,(R u60 Z3087 60),Z4046⟩,⟨Z1039,(R u60 Z2235 60),Z3539,Z4138⟩,⟨(R u18 Z1303 18),(R u63 (R u15 Z2402 15) 63),Z3793,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z1403 60),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z536,(R Z1769 u36 36),(R (R Z2881 u24 24) u55 55),Z3992⟩,⟨(R u18 Z894 18),Z2089,(R u63 (R u60 Z3265 60) 63),Z4085⟩,⟨(R u82 Z1115 82),Z2320,Z3633,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1473 u31 31) u61 61),(R u123 Z2629 123),Z3880⟩,⟨(R Z616 u68 68),Z1866,(R u123 Z2941 123),Z4015⟩,⟨Z936,(R u34 Z2135 34),Z3337,Z4105⟩,⟨Z1212,Z2344,Z3716,Z1212⟩⟩,⟨⟨(R u1 Z417 1),(R u96 (R u94 Z1541 94) 96),(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨Z653,Z1905,(R Z3015 u124 124),Z4033⟩,⟨(R u82 Z998 82),(R Z2196 u59 59),Z3488,Z4124⟩,⟨Z1260,Z2370,Z3762,Z1260⟩⟩,⟨⟨Z498,(R u98 (R u65 Z1695 65) 98),Z2761,Z3949⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R (R Z2010 u111 111) u119 119),(R u60 (R Z3094 u59 59) 60),Z4052⟩,⟨Z1053,Z2253,Z3559,Z4144⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2474,Z3803,(R u94 (R u82 Z1325 82) 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z1415 u32 32),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R Z559 u79 79),Z1779,(R (R Z2908 u104 104) u119 119),Z3998⟩,⟨(R u82 Z907 82),Z2103,(R u63 (R u60 Z3270 60) 63),Z4091⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3644,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2647,Z3884⟩,⟨(R u15 Z620 15),Z1880,(R Z2963 u125 125),Z4020⟩,⟨Z948,(R u98 Z2154 98),Z3412,Z4110⟩,⟨(R u96 Z1223 96),Z2356,Z3722,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u96 (R u94 Z1643 94) 96),Z2732,Z3933⟩,⟨(R Z665 u79 79),(R u34 Z1922 34),(R u127 (R u123 Z3057 123) 127),Z4038⟩,⟨(R u82 Z1011 82),(R u123 Z2210 123),Z3500,Z4129⟩,⟨Z1282,(R u63 Z2385 63),Z3773,Z1282⟩⟩,⟨⟨Z515,(R u98 Z1732 98),Z2781,Z3954⟩,⟨Z816,(R u40 (R u8 Z2020 8) 40),Z3194,Z4056⟩,⟨Z1069,Z2262,Z3575,Z4148⟩,⟨Z1344,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3809,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),Z2513,Z3829⟩,⟨Z521,(R u98 Z1740 98),Z2793,Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3220,Z4061⟩,⟨Z1075,Z2294,Z3593,Z4157⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1437 96),Z2610,Z3868⟩,⟨(R u4 Z573 4),Z1796,Z2921,Z4006⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2119 34),Z3323,Z4096⟩,⟨Z1161,Z2333,Z3684,Z1161⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u94 Z1532 94),Z2679,Z3921⟩,⟨Z628,Z1892,(R u60 Z2977 60),Z4025⟩,⟨Z964,Z2170,Z3456,Z4116⟩,⟨Z1239,Z2362,Z3738,Z1239⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z1958,(R u60 Z3082 60),Z4043⟩,⟨Z1032,(R u60 Z2229 60),Z3524,Z4135⟩,⟨(R u18 Z1290 18),(R u63 (R u15 Z2398 15) 63),Z3789,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1388 u95 95),Z2539,Z3837⟩,⟨(R u15 Z529 15),Z1763,Z2805,Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),Z2077,(R (R Z3224 u125 125) u128 128),Z4081⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2302 u61 61),Z3613,Z4162⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3876⟩,⟨(R Z613 u68 68),(R (R Z1850 u68 68) u104 104),(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨Z926,(R u34 Z2128 34),Z3331,Z4102⟩,⟨(R (R Z1180 u95 95) u119 119),Z2341,Z3703,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u96 (R u94 Z1538 94) 96),(R Z2697 u124 124),Z3926⟩,⟨(R u15 Z633 15),Z1900,Z2998,Z4029⟩,⟨(R u18 Z972 18),(R Z2191 u59 59),Z3464,Z4120⟩,⟨Z1251,Z2367,Z3758,Z1251⟩⟩,⟨⟨Z459,(R u98 (R u65 Z1689 65) 98),Z2753,Z3944⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u60 Z3088 60),Z4047⟩,⟨Z1044,(R u60 Z2239 60),Z3540,Z4140⟩,⟨(R u82 Z1316 82),Z2435,Z3794,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u60 Z1404 60),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z541,(R Z1770 u36 36),Z2898,Z3994⟩,⟨(R u18 (R Z900 u2 2) 18),Z2091,(R u63 Z3266 63),Z4086⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2323 u111 111) u125 125),Z3639,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u1 Z212 1),(R u94 Z1478 94),Z2630,Z3881⟩,⟨(R Z617 u68 68),Z1872,(R u123 Z2952 123),Z4016⟩,⟨Z937,(R u98 Z2145 98),Z3339,Z4107⟩,⟨(R u96 Z1213 96),Z2345,Z3718,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 (R u94 Z1542 94) 96),(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨Z654,(R u34 Z1911 34),(R Z3017 u124 124),Z4034⟩,⟨(R u82 Z1000 82),Z2198,Z3489,Z4126⟩,⟨Z1268,Z2371,Z3763,Z1268⟩⟩,⟨⟨(R Z510 u66 66),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2762,Z3950⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R u40 Z2013 40),(R u60 (R Z3095 u59 59) 60),Z4053⟩,⟨Z1063,Z2254,Z3560,Z4145⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3805,(R u94 (R u82 Z1331 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1421 96),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R Z560 u79 79),Z1789,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3999⟩,⟨(R u82 Z909 82),Z2109,Z3317,Z4092⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2327 u125 125),Z3651,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u94 Z1527 94) 96),(R u60 Z2652 60),Z3885⟩,⟨(R u15 Z621 15),Z1881,Z2965,Z4021⟩,⟨Z949,(R u98 Z2157 98),Z3424,Z4111⟩,⟨(R u96 Z1226 96),Z2357,Z3724,(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u96 (R u94 Z1644 94) 96),Z2733,Z3934⟩,⟨(R Z667 u79 79),(R u98 Z1936 98),(R u127 (R u123 Z3061 123) 127),Z4039⟩,⟨(R Z1021 u68 68),(R Z2218 u111 111),Z3503,Z4130⟩,⟨Z1283,(R u63 Z2388 63),Z3774,Z1283⟩⟩,⟨⟨(R u15 Z517 15),(R u98 Z1735 98),Z2782,Z3955⟩,⟨(R u96 Z819 96),(R u40 (R u8 Z2021 8) 40),(R Z3198 u61 61),Z4057⟩,⟨Z1070,Z2267,Z3578,Z4152⟩,⟨Z1349,Z2488,Z3823,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
