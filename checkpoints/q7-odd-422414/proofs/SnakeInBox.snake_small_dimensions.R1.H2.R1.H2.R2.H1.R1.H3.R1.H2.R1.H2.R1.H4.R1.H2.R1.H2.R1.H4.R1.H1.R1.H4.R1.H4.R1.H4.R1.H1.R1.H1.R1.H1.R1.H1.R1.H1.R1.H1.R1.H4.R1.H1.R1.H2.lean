import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (lf 15637749897) (lf 6241787981) (lf 15772442795)) (node (node (lf 3154239495) (lf 10939990040) (lf 3154239495) (lf 3154239495)) (lf 132503030833297) (lf 1089988771796639890) (lf 134156727763122)) (node (node (lf 1253401) (lf 133052584837166) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 136903761928345) (lf 8658067569)) (node (node (lf 794649) (lf 128657893703776) (lf 794649) (lf 794649)) (lf 4362575921) (lf 15101296848) (lf 3522875))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 5033746447) (lf 139104127639757)) (node (node (lf 936828446616682632) (lf 10469269532) (lf 936828446616682632) (lf 936828446616682632)) (lf 133603213615283) (lf 16443482325) (lf 139104664576213)) (node (node (lf 50029725442067) (lf 12482797626) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 990912328639266970) (lf 3326211)) (node (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (lf 56630687899719) (lf 1892455) (lf 3342663))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 101553901350691461164236816) (lf 131957100691630)) (node (node (lf 12013756563) (lf 11677319203) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 118761685926086) (lf 13872528070710125068344)) (node (node (lf 120409073868939) (lf 15435874368) (lf 120409073868939) (lf 120409073868939)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 56628003266567) (lf 7047094345) (lf 62129454243881) (lf 3408215))) (node (node (node (lf 7453250302387237781643) (lf 95667175669776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 63227757748243) (lf 1085497268139327664)) (node (node (lf 5838659603) (lf 16107462768) (lf 5838659603) (lf 5838659603)) (lf 1396146124410372118) (lf 66526963769369) (lf 68726792364093)) (node (node (lf 846763051944411276) (lf 14362124374) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311901) (lf 139103053717661) (lf 3506479)) (node (lf 1384489) (lf 6107521035) (lf 1117020816129196200) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 14832738507) (lf 62129722712141)) (node (node (lf 95667176464522) (lf 10201071640) (lf 95667176464522) (lf 95667176464522)) (lf 32439284441139) (lf 6241820755) (lf 66528306159701)) (node (node (lf 119307280507029) (lf 12214337590) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023605) (lf 1794139) (lf 8658034785)) (node (node (lf 4362313753) (lf 138553498501216) (lf 4362313753) (lf 4362313753)) (lf 614467) (lf 63229100089443) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 183623408467982) (lf 139104396091565)) (node (node (lf 1204243) (lf 10469507100) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 1761367) (lf 139104933028021)) (node (node (lf 3959644171) (lf 12483076154) (lf 3959644171) (lf 3959644171)) (lf 1531963) (lf 1810525) (lf 3514795)) (node (node (lf 1417379) (lf 133057014022256) (lf 1417379) (lf 1417379)) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3359055))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 132506252353737) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 524323) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 118211594469526) (lf 136905641107641)) (node (node (lf 981886983751221386) (lf 16643981376) (lf 981886983751221386) (lf 981886983751221386)) (lf 846779546229620890) (lf 139103322218715) (lf 3227943)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 66528037642281) (lf 3539287))) (node (node (node (lf 112711552835723) (lf 9664225296) (lf 112711552835723) (lf 112711552835723)) (lf 62126769446959) (lf 102158438020455122562727954) (lf 64329148424243)) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (lf 100617327796375) (lf 123709622509769) (lf 14020102025498287898684)) (node (node (lf 990895282651824268) (lf 136353804124246) (lf 990895282651824268) (lf 990895282651824268)) (lf 95509714830349899516968988) (lf 9298167940976811344028) (lf 3162419)) (node (lf 3825606697) (lf 129207314784459) (lf 59930565173291) (lf 3228003)))) (node (node (node (node (lf 89070240874630) (lf 3309933) (lf 89070240874630) (lf 89070240874630)) (lf 58827026554891) (lf 15906513101) (lf 68727060930637)) (node (node (lf 44531361898509) (lf 123155503644696) (lf 44531361898509) (lf 44531361898509)) (lf 63225878470707) (lf 7852499029) (lf 68727597867093)) (node (node (lf 828746454143238280) (lf 123157516910646) (lf 828746454143238280) (lf 828746454143238280)) (lf 94298575369917379513745432) (lf 1558296054712647706) (lf 8657838145)) (node (node (lf 6510092313) (lf 16241279077) (lf 6510092313) (lf 6510092313)) (lf 11953940565911115726914) (lf 133606435250403) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3309941) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 6510223433) (lf 1135039063399415980)) (node (node (lf 5570256915) (lf 123155772080156) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 47834326425623) (lf 1135043461982617780)) (node (node (lf 50031738707979) (lf 133053390143546) (lf 50031738707979) (lf 50031738707979)) (lf 32439015923739) (lf 53332555816989) (lf 3490079)) (node (node (lf 1482925) (lf 138554706460786) (lf 1482925) (lf 1482925)) (lf 127008023044231) (lf 15638257863) (lf 3490127))) (node (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 1080987069898653896) (lf 13577380161131920359472)) (node (node (lf 954862087250813074) (lf 14631067738) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154581) (lf 53332287348809) (lf 1121530463204868280)) (node (node (lf 51131384569883) (lf 15033172035) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026797) (lf 139103053766861) (lf 3244331)) (node (lf 127005875314855) (lf 14027399305) (lf 136905372803303) (lf 3473755))) (node (node (node (lf 3154255887) (lf 9664503824) (lf 3154255887) (lf 3154255887)) (lf 62126769446953) (lf 133605361361107) (lf 1666395641519685682)) (node (node (lf 100615582834823) (lf 11677491246) (lf 100615582834823) (lf 100615582834823)) (lf 828762948696850582) (lf 119311441666201) (lf 139104597410012)) (node (node (lf 1812127759) (lf 126458467762266) (lf 1812127759) (lf 1812127759)) (lf 139100906021037) (lf 6510321753) (lf 3473719)) (node (lf 12416524455) (lf 128657491853515) (lf 1630362445917470762) (lf 3359079)))) (node (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (lf 90068884532266470469812234) (lf 15906480269) (lf 110016824881924623227781164)) (node (node (lf 114908697043081) (lf 131951596797976) (lf 114908697043081) (lf 114908697043081)) (lf 102816619602099) (lf 14295916693) (lf 112434676557187076642734132)) (node (node (lf 972878684850651272) (lf 133053121708086) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107875993) (lf 121510733439131) (lf 3227907)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 14228750536) (lf 827491) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (lf 11879686315) (lf 62128917192781) (lf 1974447)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 1540278906820018198) (lf 66528305946681)) (node (node (lf 102814874558603) (lf 14362001472) (lf 102814874558603) (lf 102814874558603)) (lf 1414162721943142426) (lf 68725987057749) (lf 3178789)) (node (lf 56628003282983) (lf 5436416071) (lf 1044962122311188646) (lf 3162451))) (node (node (node (lf 13624270987) (lf 83572547584016) (lf 13624270987) (lf 13624270987)) (lf 11745452199) (lf 63227757764691) (lf 16175145169)) (node (node (lf 5838675991) (lf 15436374118) (lf 5838675991) (lf 5838675991)) (lf 30239992635415) (lf 66526426882073) (lf 70926889558125)) (node (node (lf 121508719730843) (lf 16643981379) (lf 121508719730843) (lf 121508719730843)) (lf 68723570860077) (lf 123709890928797) (lf 3359023)) (node (lf 127005875298439) (lf 1663051) (lf 136905372803241) (lf 3277149))) (node (node (node (lf 122891) (lf 133050571571216) (lf 122891) (lf 122891)) (lf 91882494649641645356941328) (lf 133605092909203) (lf 134706483585203)) (node (node (lf 118209782145159) (lf 11677769774) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558581) (lf 136903762026649) (lf 1139544861982818492)) (node (node (lf 532509) (lf 136354072559706) (lf 532509) (lf 532509)) (lf 1135011022429913260) (lf 123709890961617) (lf 3359035)) (node (lf 11879653513) (lf 1679437) (lf 15906726091) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391851) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 385039) (lf 95667712540696) (lf 385039) (lf 385039)) (lf 132503030800529) (lf 1089990970819895442) (lf 133605831098546)) (node (node (lf 3825410071) (lf 136351119769646) (lf 3825410071) (lf 3825410071)) (lf 66524816023607) (lf 9150593986187843240136) (lf 8658067553)) (node (node (lf 532497) (lf 131956428636256) (lf 532497) (lf 532497)) (lf 4362543153) (lf 15101264080) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 183623811153990) (lf 139104127639725)) (node (node (lf 936845489248256140) (lf 95667980976156) (lf 936845489248256140) (lf 936845489248256140)) (lf 133602810945683) (lf 14832803989) (lf 139104664576181)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 833265998702641304) (lf 120960977617050) (lf 3350935)) (node (node (lf 1859747) (lf 133056611369066) (lf 1859747) (lf 1859747)) (lf 6912925767) (lf 56631493189671) (lf 3244363))) (node (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 132506252353741) (lf 1974385)) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 972895731106496662) (lf 13872528070709319761976)) (node (node (lf 981870491076804746) (lf 15704342592) (lf 981870491076804746) (lf 981870491076804746)) (lf 103366643826858) (lf 105181121531399715324264476) (lf 3326245)) (node (lf 56628540137479) (lf 7047159881) (lf 66527500755017) (lf 3424599))) (node (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622121) (lf 63228026183699) (lf 1990771)) (node (node (lf 47832446984211) (lf 16643981347) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 123709622509781) (lf 14020102025498824900700)) (node (node (lf 990878240020267148) (lf 126458199326806) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570810909) (lf 139103053652125) (lf 3522863)) (node (lf 3288670247) (lf 7181262859) (lf 1117024664621220008) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 15906480331) (lf 62129722712109)) (node (node (lf 95667176464518) (lf 10201096216) (lf 95667176464518) (lf 95667176464518)) (lf 63225610018867) (lf 7852433491) (lf 66528306159669)) (node (node (lf 101715094462601) (lf 12214362166) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023593) (lf 51133398278219) (lf 8658034753)) (node (node (lf 4362313745) (lf 15435874405) (lf 4362313745) (lf 4362313745)) (lf 680003) (lf 106993846205060452603936802) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 1712209) (lf 132507057627309)) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 48934106587207) (lf 1135043461982863540)) (node (node (lf 6107127819) (lf 126456320278586) (lf 6107127819) (lf 6107127819)) (lf 33539064487979) (lf 53332555817045) (lf 3547567)) (node (node (lf 1482915) (lf 136355548954736) (lf 1482915) (lf 1482915)) (lf 127008023060679) (lf 1612345298024710182) (lf 3408207))) (node (node (node (lf 5033385995) (lf 3359103) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 123709085524113) (lf 13577380161132188991568)) (node (node (lf 117108257235091) (lf 1335360) (lf 117108257235091) (lf 117108257235091)) (lf 16443187381) (lf 1777753) (lf 136905574121688)) (node (node (lf 1286173) (lf 16912449600) (lf 1286173) (lf 1286173)) (lf 102816283967642) (lf 123709890977949) (lf 3309863)) (node (lf 100617059377319) (lf 13490512009) (lf 108807456308923179341512744) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 120410953392339) (lf 63228563054643)) (node (node (lf 47832446984199) (lf 100067235512366) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 136904298930391) (lf 139104664527069)) (node (node (lf 221207) (lf 138552827412566) (lf 221207) (lf 221207)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3277107)) (node (lf 7046832169) (lf 120410282221707) (lf 59930564976683) (lf 3260771)))) (node (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 14027432077) (lf 68727060930605)) (node (node (lf 3288473615) (lf 10201374744) (lf 3288473615) (lf 3288473615)) (lf 63225610002451) (lf 14564368595) (lf 68727597867061)) (node (node (lf 972861642219094152) (lf 126456051843126) (lf 972861642219094152) (lf 972861642219094152)) (lf 94300641436780481642561560) (lf 1558296054712582170) (lf 3162371)) (node (node (lf 10625756967207180632080) (lf 16643981413) (lf 10625756967207180632080) (lf 10625756967207180632080)) (lf 1679561) (lf 128658297348258) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3342709) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 7583965257) (lf 1080994218401956012)) (node (node (lf 5570453523) (lf 10469810204) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 1540279456911474758) (lf 2039929)) (node (node (lf 85232590957988797898440714) (lf 136351925076026) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001642) (lf 68725718605909) (lf 3522847)) (node (node (lf 98967590600866) (lf 138555109113976) (lf 98967590600866) (lf 98967590600866)) (lf 117661167575174) (lf 128108608413863) (lf 3539279))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 1080978823225868432) (lf 16175177961)) (node (node (lf 954862087519248530) (lf 15033172003) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 66526963769431) (lf 136904768684216)) (node (node (lf 86322065875085) (lf 15435874371) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026781) (lf 121510733389981) (lf 3309867)) (node (lf 127004935774343) (lf 15638143177) (lf 136904835915977) (lf 3490139))) (node (node (node (lf 139279) (lf 126453501706256) (lf 139279) (lf 139279)) (lf 62125695639569) (lf 120410819158163) (lf 1666395090623021106)) (node (node (lf 118207768879239) (lf 117659421818926) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 136903762043033) (lf 139104597409980)) (node (node (lf 157231907782670) (lf 128657491050586) (lf 157231907782670) (lf 157231907782670)) (lf 139100906021021) (lf 6510321745) (lf 3506487)) (node (lf 11342766217) (lf 119860459298954) (lf 1630362445917274154) (lf 3408231)))) (node (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 8707854109071898132620) (lf 139104396091627)) (node (node (lf 114910844559501) (lf 133051108442136) (lf 114910844559501) (lf 114910844559501)) (lf 100617462112403) (lf 14832836821) (lf 139104933028083)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 121510733373595) (lf 3260675)) (node (node (lf 811043) (lf 133056342933606) (lf 811043) (lf 811043)) (lf 1630279) (lf 860261) (lf 3260741))) (node (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (lf 12684992683) (lf 62127843418129) (lf 1925351)) (node (node (lf 10403111059) (lf 133051376877596) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 119311441748119) (lf 66527500640313)) (node (node (lf 120407060603019) (lf 14630469696) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648939) (lf 68725987057741) (lf 3195173)) (node (lf 56628540153895) (lf 5973286983) (lf 1908841) (lf 3293523))) (node (node (node (lf 11476885643) (lf 85771570872336) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 63228026200147) (lf 16175145137)) (node (node (lf 47830433718279) (lf 15704342563) (lf 47830433718279) (lf 47830433718279)) (lf 1396146674501828646) (lf 66526963769429) (lf 70926889492573)) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860061) (lf 139103322218701) (lf 3408175)) (node (lf 6715398561535624495238) (lf 6107537483) (lf 132506789159081) (lf 3342685))) (node (node (node (lf 3154239499) (lf 136349106503696) (lf 3154239499) (lf 3154239499)) (lf 97318524526737) (lf 133605361344659) (lf 133605898215603)) (node (node (lf 819738705199775878) (lf 126455514972206) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772813337) (lf 136904298930377) (lf 1139544861982818492)) (node (node (lf 794653) (lf 138553095848026) (lf 794653) (lf 794653)) (lf 1135011022027194524) (lf 123709823844560) (lf 3391803)) (node (lf 15637815465) (lf 5436448843) (lf 15906726059) (lf 3228009))))) (node (node (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 7315628109) (lf 1941613)) (node (node (lf 96216999387275) (lf 100065759117336) (lf 96216999387275) (lf 96216999387275)) (lf 1080961229026328744) (lf 1744981) (lf 2007157)) (node (node (lf 84122774184073) (lf 138550143057966) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136297) (lf 8265118743802991411352) (lf 8658067521)) (node (node (lf 794641) (lf 133055940280416) (lf 794641) (lf 794641)) (lf 11806492703664571351088) (lf 123709823844560) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 183623811153934) (lf 130307900154029)) (node (node (lf 936845489248256136) (lf 100066027552796) (lf 936845489248256136) (lf 936845489248256136)) (lf 102816619585683) (lf 16443416725) (lf 134706483601589)) (node (node (lf 3959644179) (lf 119859250413626) (lf 3959644179) (lf 3959644179)) (lf 1116994424628740264) (lf 120960977551514) (lf 3449251)) (node (node (lf 10773348927599370633250) (lf 136355146301546) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 5839052807) (lf 1612345848116297798) (lf 3293515))) (node (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 123709085556881) (lf 62129722695761)) (node (node (lf 14161436819) (lf 12482723875) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 118761685926038) (lf 136905641238745)) (node (node (lf 981886983818403986) (lf 16107044928) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643826842) (lf 123709890978005) (lf 3162407)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 66527500754985) (lf 3473751))) (node (node (node (lf 112709673787531) (lf 102264245534736) (lf 112709673787531) (lf 112709673787531)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 64329148555347)) (node (node (lf 3691175943) (lf 16644333688) (lf 3691175943) (lf 3691175943)) (lf 101717107957911) (lf 136903762043093) (lf 14020102025498824900668)) (node (node (lf 990895282651873428) (lf 128657222615126) (lf 990895282651873428) (lf 990895282651873428)) (lf 95507501207548606221221916) (lf 9298167940976811344076) (lf 3211569)) (node (lf 3825541159) (lf 58829979607051) (lf 1925227) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 13758980237) (lf 68726792478797)) (node (node (lf 95667109314694) (lf 117657945423896) (lf 95667109314694) (lf 95667109314694)) (lf 63225878454323) (lf 6241853525) (lf 68727329415253)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023577) (lf 50033349713947) (lf 8657969249)) (node (node (lf 6510092317) (lf 15704342629) (lf 6510092317) (lf 6510092317)) (lf 811075) (lf 106994141352965631956762658) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 6510223437) (lf 139104127393965)) (node (node (lf 5570224147) (lf 117658213859356) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 48934106587159) (lf 1117027414004367540)) (node (node (lf 6107389979) (lf 128655343566906) (lf 6107389979) (lf 6107389979)) (lf 33539064487963) (lf 53332555817037) (lf 3383707)) (node (node (lf 1417385) (lf 138554572243056) (lf 1417385) (lf 1417385)) (lf 118210990497927) (lf 15638257891) (lf 3440975))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 132505178546321) (lf 13577380161132188991536)) (node (node (lf 99516339658901) (lf 1335363) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 53332287348821) (lf 136905574121656)) (node (node (lf 4093878299) (lf 14362001475) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 139103053766869) (lf 3326247)) (node (lf 96218610196615) (lf 14564335817) (lf 108807751456828358694338600) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 119856431841296) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 133605092925651) (lf 1666395641519816786)) (node (node (lf 100615582834835) (lf 102266258800686) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 123709622509721) (lf 139104664395965)) (node (node (lf 221199) (lf 123159932829786) (lf 221199) (lf 221199)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3408183)) (node (lf 7046897705) (lf 129206375243915) (lf 58830516477995) (lf 3309923)))) (node (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 5435957263) (lf 126454038577176) (lf 5435957263) (lf 5435957263)) (lf 92487031301390908245950482) (lf 14832804051) (lf 112434528969722038816768052)) (node (node (lf 972878684850667668) (lf 128655075131446) (lf 972878684850667668) (lf 972878684850667668)) (lf 101717107974297) (lf 1558295504352788506) (lf 3187075)) (node (node (lf 319523) (lf 16912449637) (lf 319523) (lf 319523)) (lf 1745097) (lf 133056343859362) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 7584096337) (lf 1974507)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 1540279456911474710) (lf 66528306077785)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001626) (lf 68725718605901) (lf 3178785)) (node (lf 1368103) (lf 126457260597382) (lf 15504007367) (lf 3211601))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 1728595) (lf 16175177937)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (lf 31339772796967) (lf 53332287348761) (lf 1121530463204868280)) (node (node (lf 103914386186389) (lf 15704342595) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 139103053766813) (lf 3326251)) (node (lf 100617059360903) (lf 14564270217) (lf 136904835915945) (lf 3178845))) (node (node (node (lf 3154255887) (lf 128652524994576) (lf 3154255887) (lf 3154255887)) (lf 62126769446929) (lf 133605361377491) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 119858445107246) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 136904298930389) (lf 139104597278908)) (node (node (lf 237593) (lf 131956025983066) (lf 237593) (lf 237593)) (lf 139100905971869) (lf 6510288977) (lf 3522871)) (node (lf 15637749927) (lf 128656552321162) (lf 1630361895557480490) (lf 3424615)))) (node (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 5436432455) (lf 132507057873101)) (node (node (lf 114910844559497) (lf 136349643374616) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 16443449557) (lf 136905641320661)) (node (node (lf 3959660571) (lf 138550679928886) (lf 3959660571) (lf 3959660571)) (lf 136901614297241) (lf 120410684874907) (lf 3285391)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 5839069255) (lf 893029) (lf 3293509))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 62127843385361) (lf 1925295)) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 119311441649815) (lf 13872528070710125199448)) (node (node (lf 120409073885339) (lf 15033172032) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 68725718556701) (lf 3227941)) (node (lf 30239724199943) (lf 7047028807) (lf 66528037642343) (lf 3342675))) (node (node (node (lf 13624369291) (lf 9663963152) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 63228026216531) (lf 132507057856721)) (node (node (lf 47832447000599) (lf 15704809578) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828630) (lf 66526426865689) (lf 68727329366109)) (node (node (lf 121508719730837) (lf 119861129461846) (lf 121508719730837) (lf 121508719730837)) (lf 68723839311925) (lf 123709890863261) (lf 3440943)) (node (lf 8486285992611741450374) (lf 7181279307) (lf 136904835670185) (lf 3318163))) (node (node (node (lf 3154239495) (lf 138548129792016) (lf 3154239495) (lf 3154239495)) (lf 97318524493969) (lf 1089990970954121427) (lf 134156727894226)) (node (node (lf 963853893275631750) (lf 128654538260526) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279136309) (lf 123709622395033) (lf 3129472)) (node (node (lf 204817) (lf 15033213024) (lf 204817) (lf 204817)) (lf 35738222010417) (lf 123709823844560) (lf 3473723)) (node (lf 12416524425) (lf 6241755211) (lf 130307900334251) (lf 3309929))))) (node (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 14027432139) (lf 68727060930667)) (node (node (lf 96216999387271) (lf 102264782405656) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 5973385299) (lf 68727597867123)) (node (node (lf 101715094462613) (lf 102266795671606) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136281) (lf 9150562459341049888920) (lf 8658034801)) (node (node (lf 794689) (lf 136354475212896) (lf 794689) (lf 794689)) (lf 581699) (lf 1859683) (lf 3326269))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 183623811121166) (lf 139104396091597)) (node (node (lf 936845489248239752) (lf 102265050841116) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213631667) (lf 9003002018649834406036) (lf 139104933028053)) (node (node (lf 6107127827) (lf 123157785346106) (lf 6107127827) (lf 6107127827)) (lf 1116994424494424216) (lf 120410617757850) (lf 3482023)) (node (node (lf 1384611) (lf 138554169589866) (lf 1384611) (lf 1384611)) (lf 6912794631) (lf 1612345848116297766) (lf 3342667))) (node (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 132505178579089) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 118761685827734) (lf 136905641238713)) (node (node (lf 981886983818403978) (lf 16241279040) (lf 981886983818403978) (lf 981886983818403978)) (lf 103366643761306) (lf 123709890977997) (lf 3211559)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 66528037642313) (lf 3490135))) (node (node (node (lf 112710479093899) (lf 9664200720) (lf 112710479093899) (lf 112710479093899)) (lf 35737416622097) (lf 102158438002440724053245970) (lf 64329148555315)) (node (node (lf 5838659591) (lf 16912449571) (lf 5838659591) (lf 5838659591)) (lf 101717107859607) (lf 119311441764505) (lf 14020102025498824769596)) (node (node (lf 990895282651873420) (lf 131955757547606) (lf 990895282651873420) (lf 990895282651873420)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3244337)) (node (lf 7046766631) (lf 99740291233316286277107722) (lf 59930565173323) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 14832771277) (lf 68726792478765)) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 7852466261) (lf 68727329415221)) (node (node (lf 119307280490633) (lf 119858981978166) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 1558296054712647754) (lf 8657969217)) (node (node (lf 4362280977) (lf 16107044965) (lf 4362280977) (lf 4362280977)) (lf 630857) (lf 106994141370980030466244642) (lf 3473729))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 7583965261) (lf 1135039063399416012)) (node (node (lf 3422773267) (lf 119857237147676) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 48934106488855) (lf 1135041812513849524)) (node (node (lf 50031738707987) (lf 131953878499386) (lf 50031738707987) (lf 50031738707987)) (lf 33539064422427) (lf 68725987057755) (lf 3244315)) (node (node (lf 1482921) (lf 136355683172466) (lf 1482921) (lf 1482921)) (lf 127007083520135) (lf 128108608643271) (lf 3457359))) (node (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 132506252353681) (lf 13577380161132188794928)) (node (node (lf 117108525703317) (lf 14630469667) (lf 117108525703317) (lf 117108525703317)) (lf 16443220149) (lf 66526426882133) (lf 136905573990584)) (node (node (lf 6241361947) (lf 14630469699) (lf 6241361947) (lf 6241361947)) (lf 35738222026805) (lf 121510733455517) (lf 3162411)) (node (lf 100616656707719) (lf 15638077641) (lf 108807751488355205353373736) (lf 3440987))) (node (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 62125695672337) (lf 118211795902611) (lf 1666395641519816754)) (node (node (lf 118207768879251) (lf 11677466670) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135830) (lf 136903762043081) (lf 139104127525053)) (node (node (lf 188431) (lf 14630559834) (lf 188431) (lf 188431)) (lf 103916399599773) (lf 1843297) (lf 3424567)) (node (lf 11879653543) (lf 129207314768011) (lf 1630362445917470794) (lf 3342691)))) (node (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 14832738445) (lf 110016824868412175078228012)) (node (node (lf 5436219409) (lf 128653061865496) (lf 5436219409) (lf 5436219409)) (lf 92487031319405306755432466) (lf 16443416787) (lf 112434676543674628493180980)) (node (node (lf 972878684850667656) (lf 131953610063926) (lf 972878684850667656) (lf 972878684850667656)) (lf 136901614297269) (lf 121510733439179) (lf 3195139)) (node (node (lf 352291) (lf 128658296356966) (lf 352291) (lf 352291)) (lf 1745101) (lf 133056612294818) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 7583965201) (lf 1974503)) (node (node (lf 10403094675) (lf 128653330300956) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 1540279456911376406) (lf 66528306077753)) (node (node (lf 120407060603027) (lf 548928) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 68725718605853) (lf 3277089)) (node (lf 30239724216359) (lf 1646665) (lf 15504007335) (lf 3342673))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 50033618231379) (lf 16175177905)) (node (node (lf 3691192343) (lf 15435874339) (lf 3691192343) (lf 3691192343)) (lf 31339772796951) (lf 66526426882121) (lf 2072701)) (node (node (lf 121506572230797) (lf 16107044931) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860085) (lf 139103322218709) (lf 3457325)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 136905372803273) (lf 3244381))) (node (node (node (lf 3154239499) (lf 131951059927056) (lf 3154239499) (lf 3154239499)) (lf 91880723694654925561987088) (lf 120410953375891) (lf 134706483716275)) (node (node (lf 118209782145171) (lf 123156980039726) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 123709622493337) (lf 139104060407996)) (node (node (lf 237585) (lf 133055537627226) (lf 237585) (lf 237585)) (lf 139100905906333) (lf 12987084341976316444752) (lf 3211577)) (node (lf 12416589993) (lf 128657491845258) (lf 15906726115) (lf 3457383)))) (node (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 5436432399) (lf 132507057873069)) (node (node (lf 792713258540826760) (lf 138548666662936) (lf 792713258540826760) (lf 792713258540826760)) (lf 102816485367955) (lf 14564368533) (lf 136905641320629)) (node (node (lf 6107144219) (lf 12482773050) (lf 6107144219) (lf 6107144219)) (lf 136901614280857) (lf 120960977617098) (lf 3293443)) (node (node (lf 1400995) (lf 138553901154406) (lf 1400995) (lf 1400995)) (lf 6912811079) (lf 958565) (lf 3342661))) (node (node (node (lf 900812294652502150) (lf 3506553) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 62128917192721) (lf 1892527)) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 118211661586583) (lf 13872528070710125199416)) (node (node (lf 120409073868947) (lf 827456) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3260709)) (node (lf 56628540203047) (lf 5973352521) (lf 62129454243913) (lf 3359063))) (node (node (node (lf 13624500363) (lf 10939924496) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 50033618214931) (lf 132507057856689)) (node (node (lf 3691175955) (lf 16107044899) (lf 3691175955) (lf 3691175955)) (lf 1396146674501730326) (lf 66526963769417) (lf 68727329366077)) (node (node (lf 121508719730829) (lf 123159664394326) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311917) (lf 139103322218653) (lf 3457327)) (node (lf 8486322021408760414342) (lf 7181393995) (lf 1080992019110232232) (lf 3375457))) (node (node (node (lf 122887) (lf 85772107743256) (lf 122887) (lf 122887)) (lf 132503030849681) (lf 981902380739747986) (lf 134156727894194)) (node (node (lf 963870385950048390) (lf 131953073193006) (lf 963870385950048390) (lf 963870385950048390)) (lf 35737953558569) (lf 136904298930329) (lf 8658067577)) (node (node (lf 532505) (lf 126458870415456) (lf 532505) (lf 532505)) (lf 4362575929) (lf 15101296856) (lf 3506491)) (node (lf 15637881001) (lf 7315497035) (lf 15772442827) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ba4dac4750981 0x219a4dbc26b04ea 0x26de4db886104d2 0x16924dcc4350845) (w 0x169a4ddc387071a 0xe624dec1950336 0x26dc32849bf879a 0x270e42687f09383)) (q (w 0x261a4e2c83d0eb9 0x1e424e3c97f0b7a 0x46c1a247918e56 0x272e41e883a9393) (w 0x273641d883d1035 0xe624e7c12d124d 0x21343ac49d189e2 0x274e2de86bc8eb3))) (q (q (w 0x27564b8812d1255 0x275e396884b0df9 0x212a4ecc84d106d 0x1bf43ef89db909a) (w 0x277e4e1883693bb 0x27862de89d30b4a 0x1fda3bcc84d0ef1 0x27962d589e38e4e)) (q (w 0x1bf44edc9db106d 0x27a617b82ee93cf 0x205a4f5c407137d 0x194442589ed909a) (w 0x106c1cc49ef8dfa 0x1cce395873293e3 0x185c3cc8835101d 0x6fc12849f38722)))) (q (q (q (w 0x27de3ac881693eb 0x1bf24fcc2a70685 0x1cc439489fb90aa 0x1bf4395885693fb) (w 0x280607682ee93ff 0x2702501c0f3098d 0x83c12949c18b7a 0x61c0c1886e940b)) (q (w 0x6841558010940f 0x1da642087689413 0xa560d282950e72 0xe12505c30305b5) (w 0xb2c3584a0d86aa 0x1a4c1ab86e4941f 0x17243264a118dfe 0xf342634a1384ca))) (q (q (w 0x27b43f84a15878a 0x27261a689c8942f 0x1bca50cc2bf0559 0x95250dc23b047a) (w 0x15244a54a1d8eba 0x27aa50fc93b127a 0x148c2bf85810926 0x20d43cc4a218a4a)) (q (w 0x14fe29f83910fae 0x1b4a511c4f30da5 0x1a6c3404a2589fe 0x252c1b9891e944f) (w 0x28ae1b983449453 0x1f8a516c3190221 0x207c3d74a2f8fca 0x1bf421388531463))))) (q (q (q (q (w 0x28d622485829467 0x28de44487111121 0x1d843d8c7e50f61 0x1c96392876e8ec3) (w 0x1e3642388490f19 0x28e609b813b0021 0x1f7c51dc84d0f95 0x1dfe394877e947b)) (q (w 0x1f4a51fc8490ef5 0xdcc4c4477f8efe 0x1c444934a41924e 0x1c144c44a43923e) (w 0x25b4388893a948b 0x231c51c8924948f 0x234646880109493 0x292409e81350272))) (q (q (w 0x292e51d88449493 0x42526c8e90021 0x235400848cb9196 0x231e463801091ab) (w 0xe44527c7230f3d 0x214437e4a518e86 0x27fe4ff877494a7 0x29562ad85570731)) (q (w 0x1d7a4e8c4e713a1 0x1e3c12a8a578e4e 0x51c00581448f1f 0x51e1438334828b) (w 0x15242c089eb0a3d 0x296e41e87c294b3 0x208a52ec84d0f7d 0x214a411c6510e56)))) (q (q (q (w 0x1d7e37e875f103e 0x1cac3b14a5f84aa 0x298e3e4825514c3 0xbd2532ca5b0f59) (w 0x15441cc4a6783ae 0x2434269891a94d3 0x21244234a6b9222 0x1ca6394873094db)) (q (w 0x244449e8303130d 0x1ddc421873a8e63 0x1c743b54a6f834a 0xe4238ec73f052e) (w 0x23a40d9476b8f2a 0x694391874291d3 0x1d0e34d86ce8e47 0x1312538c05b0685))) (q (q (w 0x1a6c33f4a7388ee 0x29de42687a894eb 0x252253cc8490f99 0x15ea53dc7050dfe) (w 0x175c52a83990886 0x29f636786d30d4e 0x1b2a4b4c70b12d1 0x1c3c4a44a7f8d36)) (q (w 0x110c2c04a818e0e 0x1c0c37f89869507 0x1c1c3868986950b 0x24f43848948950f) (w 0x1c4438589869513 0x27143b74a899512 0x128c0ae80d28edf 0xd4c45f49c5859a)))))) (q (q (q (q (q (w 0x11744a34a8b86aa 0xd844824a8d9276 0x16f42d44a8f9146 0x2a4e46180109523) (w 0x34a54ac5891301 0x154c0b14a978586 0x139c23784c49533 0x2a760ce81dc9537)) (q (w 0x26aa54fc7e510a9 0x2a1e54389830e12 0x2a8607682a505dd 0x240a393c7271039) (w 0x2002551c8f309a6 0x83c19b4801909a 0x20f44134aa586b6 0x14402b809e954f))) (q (q (w 0x1e363c686e680a3 0xf5a554c8011089 0xb1c1a24aab83fe 0x1dbc12b4aad857e) (w 0x2abe42087128edf 0x2ac60d280030e72 0x1b02559c2090422 0x21244124ab58d12)) (q (w 0x2ae61078256956f 0x2aee4d283031285 0x1c4e38a87130005 0x19c238aca6d1031) (w 0x21243ad4abd8d0e 0xc04181889c957f 0x1cae39587809583 0x1652561c1bf0b55)))) (q (q (q (w 0x1de442245958346 0x27b64f687a88ef3 0x1bc2562c6850de1 0x15345344ac78c36) (w 0x1ab2564c51f14d3 0x3bc2614acb893a 0x16ec1eb4acd93a2 0x209655f8824959f)) (q (w 0x2b4633686051589 0x201a28cc519068d 0x1df63be8807903e 0x17ca569c2910669) (w 0x1df419b4ad5841e 0x2124401477d8be6 0x201256cc76d15af 0x17bc413c827107a))) (q (q (w 0x1cac1994adb8cda 0x27de4fb825295bb 0xb6a401cabf1005 0x128437b4abf837e) (w 0x1ee642087b895bf 0x16ec2d24ae18f2a 0x23fc133887695c7 0x1ba2133c24b04d2)) (q (w 0x8141a54ae58c0e 0x297652e881695cf 0x149a574c3071291 0x181c3274aeb88ea) (w 0x2bbe41e87f495db 0x22a2578c5470731 0x126c1cc4af386b6 0x27664ec87a895eb))))) (q (q (q (q (w 0xe6257bc49d0731 0xe6257cc49d07aa 0xe6257dc4e309d2 0x6b41934afd89f6) (w 0x1b4c16586ae864f 0x15145784aff8d96 0x2c0e42487c09603 0x250a582c4d90d81)) (q (w 0x17ba583c9410b12 0xafc1914ad195a2 0x1b3c0ff85de8647 0x201c2f94b098d96) (w 0x2c3652b82529617 0x2a723b1c8230ec5 0x2c3e177882383e2 0x22040084b1185ea))) (q (q (w 0x2c4e40d86509103 0x1cb639688450dd1 0xe440018aaf0f29 0x18fc31e8592955f) (w 0xa241478ab0962b 0x2c6616786b0962f 0x12542bf4b1b8dda 0x4258fc4c5163b)) (q (w 0x11241cc41a7834e 0x2c8e2c3867e9643 0x15fa592c2a705e9 0xd2a593c583081e) (w 0x29440d24b29854e 0x16041e6857e94a3 0x2cb624e86f09657 0x2cbe22186550732)))) (q (q (q (w 0x1b2a598c3cf0b05 0xe41cc4b338bba 0x1c0c388894a8073 0x15a41cb856a966b) (w 0x15ae3f288208ad3 0x2cde2a883e90a49 0x19f2501c9d11405 0x13bc3654b398942)) (q (w 0x7fc3674b3b8bba 0x1c740d241ff8d96 0x149c20485228e3b 0x2cfe1538682967b) (w 0x16025a0c29b05dd 0x276c3604b43888a 0x2d1634389db8dfa 0x143c5a3ca79109d))) (q (q (w 0x14bc5a5c6fd1693 0xf845574b4d8e06 0x164433e4b4f87b6 0x147c02e83f496a3) (w 0x1c3c37e4b538a46 0x17d4198867296ab 0x143c39687ca96af 0x12fc25e84a68e5b)) (q (w 0x12fe30385ee897b 0x3843e5c457155d 0x1f2a5acc4b70966 0x17040e247cb88be) (w 0x1bf25adc5ab0b4a 0x2d7e40f8b5d90a6 0x1d2c5ad87f78fee 0x39c001871f0fba))))))) (q (q (q (q (q (q (w 0x12e407083e10746 0x109c00b85bf0f96 0x1fd43d785ab0b4a 0x214c41e881f0f86) (w 0xf6c1f083a310a2 0x13f427b839896c3 0x2bf627a8afc96c7 0x144a590c4431641)) (q (w 0xd0a5b2c3df023e 0x21fa5b3c2c5059e 0x144a5b4c85902ee 0x1f944154b6b8a5e) (w 0x1f8a415c7d30cda 0x9c4326456b8ad6 0x2dbe153867e96db 0x2db25b8c4350c9d))) (q (q (w 0xa1c3404b6d8b92 0x27fe4ff82dc96e7 0x23dc5bac18711dd 0x2de65af87ae96ef) (w 0x1a145b94b7b8852 0x2df61a288ec96e7 0x24125bfc1791145 0x187c0d94b818c36)) (q (w 0x7fc58482bf1707 0xbdc16e4b858d9e 0x1bfc5c088fe970f 0x5ec4514b818e0e) (w 0x2e2e1a588ec9713 0x1825c6c4350c95 0x8945944b8f80c6 0x1fb42c785a49723)))) (q (q (q (w 0x2e560c088829727 0x21245cbc84f0df9 0x1b945cdc8471733 0x1bf454f87c6973b) (w 0xe8c5cfc4b7153f 0x2e8e1b988a29743 0x2e962978531120a 0x73c5d3c31905e5)) (q (w 0x211c424884e9753 0x2eb65cd86e29757 0x220a3cfc79f0721 0x12dc17b8103022a) (w 0x212441c87c10d82 0x241429786e3108e 0x1a1424e86a1094a 0x187c0e781b28207))) (q (q (w 0xbdc47f80d505e6 0x1f0c36089d3096e 0x2144426883d106e 0x1a1435286fd1096) (w 0x2c0c25b461f9186 0x40c37180d5108e 0x1a1435089050a5e 0x1a9601781108207)) (q (w 0x240a41cc0e9173d 0x187e33e869d0c3e 0x16f43fbc7f70b49 0x2e0c5844b0391fe) (w 0x2e7e1508b8383fe 0x1b2a5d7ca190d9d 0x17dc33e4bb18cba 0x13045dac49d1767))))) (q (q (q (q (w 0x23dc27a8b84976f 0x2ee634e8bb2970b 0x285e3258a170b49 0x5ca5ddc7e50f8d) (w 0x2eac3744bbd80fe 0x40c5d94bab8dfa 0x28225dfc6050746 0x2a8c5df4bc1844a)) (q (w 0x20e25dfc90311e6 0x2f0e47d88eb0746 0x12845e2c49d0afd 0x2ee45df88f71766) (w 0x23ec47a83b5176e 0x2ee6250857e976f 0x108a5dfc4cb1766 0x1cac42b4bc78856))) (q (q (w 0x13025e4c6fd0672 0x1de43744bcb876a 0x504476835b066a 0x46c14380c10022) (w 0x1a044618a391146 0x14a42a684a1120a 0x18145db85270a3e 0x273432547798bf2)) (q (w 0x23ec47f85bd13a6 0x1dd63c98774939b 0x2eaa51cc35b1145 0xa42624bb786b6) (w 0x2ed65da8bcd8982 0xe8c3bc86770c3d 0x17dc341461f91f6 0x23cc5d9861f179f)))) (q (q (q (w 0x23cc5e18779176a 0x2eba30fc779176a 0x2e7e34e88c3173e 0x1a045cf831d0d9d) (w 0x2a8c26a869d1106 0x1de45da88f3000e 0x2efc47b47798996 0xcd230fc61f0ef2)) (q (w 0x10d44e6477986b6 0x15ac2bb49cd91fe 0xd0c476456b8c96 0x15fa5cfc34d06b6) (w 0x18ec30f4baf8996 0x2ed63ba82e08c3f 0x2c243868afd11ed 0x1c0c5c24bbf91fe))) (q (q (w 0x16445df861b120a 0x240c34e867d0d02 0x230c1cb861f1702 0x2d565aa88ee8c3f) (w 0x21825c2cbcd1795 0x1bc049825d0146 0xac01482f28127 0x2f2e18d86d29787)) (q (w 0x1c0433e86851759 0x21545aa4bd1920a 0x132c2bb87e30fca 0x20725e9c8ff1612) (w 0x2f563258b5f96be 0x10d45e989030b7a 0x23fc3808bd10cee 0x1814482852f11f6)))))) (q (q (q (q (q (w 0x187c1cc86210c3a 0x7f405389b697a3 0x240c34f86d30366 0x132c2dd85bd04ba) (w 0x10d42bb864b0c9e 0x211c42487e11032 0x2f4434086850dc6 0x104430288c30a5e)) (q (w 0x23fc38084190c4a 0x1884482861d11f6 0x2c2240cc61f0732 0x13ac2bd4bd189d6) (w 0x1f0c06c84b697af 0x220c37e8851107a 0x23cc26584ff0746 0xb143588bd70af6))) (q (q (w 0x23fc5d989050e02 0x104440c88f711f6 0xe64310861d082a 0x279c4e948198c3e) (w 0x2f660138a9c9767 0x2f3a5edc2ed05de 0x4b45e448199032 0xbbc0d78bd8979f)) (q (w 0x2f6650786b105da 0x23d25eec5bb142d 0x105420588190a3e 0x187e31d861f0732) (w 0x23fc386867917a5 0x21244278b549033 0x1c3434286e3108e 0x17dc40c867e96ab)))) (q (q (q (w 0x187c302843516aa 0x132c2bb45f791fe 0x241429785f69033 0x125c58445f78c42) (w 0x17dc1cc849316ab 0x10d45ea45f78c3e 0x240c2de86050e1a 0x23ec47f88f70bee)) (q (w 0x192c52e84b28bef 0x297638684350746 0x1b3c5c1831f1729 0x5944514b839186) (w 0x14441a6811b029a 0x20f442287cf0dd2 0x12cc3df87c3109a 0x23cc5c18aa30746))) (q (q (w 0x12642498497092a 0xe64381852f08da 0x17dc30d861d120a 0x23ec30f84550c0a) (w 0x16f452e45f791ee 0x12ca52ec9031546 0x24c2134b838746 0x20f440b87ad0c9e)) (q (w 0x12cc3df87c3109a 0x163c5ee4093886a 0x1f7419087ed0da6 0xe4434f879d0366) (w 0x13542668b091106 0xe8c04984cb09a2 0x230c46088f1086a 0x18142f2866311f2))))) (q (q (q (q (w 0x23fc47d861f08aa 0x241438183f90c4a 0x104420c861d0c42 0x11d447984710732) (w 0x23dc30f85f711ea 0xe6430e88ff14ba 0x23d423a847111e6 0x115430288f70bee)) (q (w 0x15ea049c8fb0c3e 0x189620a85f78822 0x297623684eb0732 0x215642a87010df9) (w 0x132c25987c70fca 0x105420889050af6 0x1f1e47984550c42 0x2d561cc8afd16a9))) (q (q (w 0x2d5447983a30f8d 0x187c0498a5d11fe 0x2ec42bd47c791f6 0xe6457e8497092a) (w 0x24c30f87c70c3a 0x29764f386c28f8f 0x2d0c4304bb1860e 0x213440b864b086e)) (q (w 0x240c2de86fd1096 0x104420a858097a7 0x1f9c420879497bb 0x2f7404947958722) (w 0x124c24a857a97bb 0x187c0498bdd0732 0x163c26b87948127 0x108c50b84b307b6)))) (q (q (q (w 0x21343e287a90746 0x192c40e8817103e 0x23d447980930856 0xe64242847108da) (w 0x23c447f85bd17ba 0x179433188f91182 0x2e0430f84550c0a 0x18d447d87c71206)) (q (w 0x187e2de85a48127 0x10ac2c247958b0e 0x20760fb82f28f8f 0x23ba50bca9f0965) (w 0x10d42bb4b818e0a 0x1e663cc839097bb 0x2f725efc0e905b9 0x1f8642388490fc2))) (q (q (w 0x211e32587150dc5 0xcdc3bdcb990ef5 0x2f7616783449733 0x1b2a049c63b0125) (w 0x125c3654be18ba2 0x27764ee857697c7 0x14a44ee4be58a5e 0x2f94482869b0de2)) (q (w 0x10d45c284cb0126 0x1a6c3784be591fe 0x10d426589dc97cf 0xfa428f8529170a) (w 0x23fc1cc8be511ea 0x2fa62758b8497cb 0xbba5f2cbe511ee 0x4b419c4beb8d92)))))))) (q (q (q (q (q (q (q (w 0x23dc52a8be697db 0x2fbe380870d120a 0x1f2c5a780e30971 0x1fb42c785ab0386) (w 0xf841c8879d0fba 0x15dc4dc84d1099a 0x1f7c3e187f50f5e 0x214c426883d103e)) (q (w 0x10d41d1884b10a2 0x23044788bf18dfa 0xe641fc85e511f2 0x23cc47588fb11fe) (w 0xbc0504bf38a5e 0x147c2a98b8897eb 0xe645f988f507d2 0x2fce26585829713))) (q (q (w 0x10ac47d83a31072 0x2184222858297ef 0x109c41c84cb00e6 0x214c40f87af0746) (w 0xe645fb88fb0dfa 0x23dc47588f317ef 0x2fbc5f286631712 0x147a5c4c09311fe)) (q (w 0x23d45fcc3e90a8e 0x23d45f888f697f7 0x2f9c2948a690ab6 0x23c44758b89120a) (w 0x179433188f91182 0x2f94479839907f2 0x23ec04988ff17de 0x2d6c00b85aa9713)))) (q (q (q (w 0x1f743f6874b0b1e 0x134426683910f3a 0x1fd43d78577084e 0x213441e881f0fbe) (w 0x23c4425885110a6 0x10d41d188f91182 0x16fc3ee8b9296b7 0x5400187cb0e3e)) (q (w 0x12cc25b83e108be 0x1ea43df89b9084e 0x1f7c3f2884d0ff2 0x10d41d185770fc6) (w 0x2e4e0fa85de8f7f 0x2d6c37e4bf18da6 0xfe42f2866316b7 0x23ec04988ff17de))) (q (q (w 0x2ff629788f305a6 0xfa428f852916b5 0x17943318bfd11ea 0x2f94479839907f2) (w 0x23ec04988ff17de 0x144a5adcb8905a6 0x39c5ac8b4f0256 0x12cc25b845f08ae)) (q (w 0x1f0c42788490f9a 0x10cc5f98851107a 0x23e446088f10856 0x23ec1d188ff07f2) (w 0x23b41028bec96b3 0x1a0c59f8603050e 0x108c1ec8b610b0e 0x23e446088f116b2))))) (q (q (q (q (w 0x1e4c3c083a305a6 0x214c40f87af10ae 0x23fc5f788fb0dfa 0x1a143734b598126) (w 0x2fce215858096c3 0x15ec222807310c1 0x108c28584b30996 0x2d642948bf3084e)) (q (w 0x20f440f87c30f5e 0x2fbc37e885110a6 0x23ec1d1809311fe 0x2d6c47b8b890732) (w 0x23fc5f78be511e6 0x2d6c47b8bfb0126 0x1efc47b47af8732 0x29a42ad84cb11ea))) (q (q (w 0x1a6c5f38b090a52 0x230447887af120a 0x23ec2f2866311f2 0x2f94479839907f2) (w 0x1ebe04988ff17de 0x144a3e1c5870b49 0xd544774853825a 0x1e763ce839096b3)) (q (w 0x1d042d287dd073e 0x7a433e81a50b0e 0x194434286910d26 0x1fe441089d30d86) (w 0x184c3f187e5107e 0x16f4383856b0aee 0xfa428f47e3886a 0x1f8c294852f11ea)))) (q (q (q (w 0x23c447b8b850996 0xfe447d88f91182 0x1ebc48188ff0732 0x2d6e1868882907f) (w 0x1a145c4c5870cf9 0x20dc3fa89d30b4a 0x212c428884d107a 0x1ac25f2c5bd0e0e)) (q (w 0x2fee33e8683058a 0x1c1c5f2cbe50df9 0x23ec47f8bfd9206 0xe44527874c97ff) (w 0x169c348830f038a 0x20dc3fa89d30d86 0x212c428884d107a 0x23044788bb10dfa))) (q (q (w 0x240c2de870711f2 0xe9c36b8bfb0b0e 0x23ec47f8bff073e 0x2e1426584ed1106) (w 0x1ebc1cc83f9107e 0x1c1c1d187f68feb 0x23ec47f89030b7a 0x1ebc36b8bfb0b0e)) (q (w 0x2c4a3fac7f511e6 0x20ec30b883d0466 0x210435e89cd101a 0x163c33e87e70d0a) (w 0x23e446088f10b0e 0x16f438385e50cc6 0x185e47f843511f6 0x1f7c2bb85290de1)))))) (q (q (q (q (q (w 0x27843f88685109a 0x23ec2de87070b4a 0x2b123f8c8ff086a 0x20dc2bb89d30a52) (w 0x132c4eb87070fbe 0x24c47b8b85086a 0x23fc3d789030e0e 0x1fde3fa890511f6)) (q (w 0x2e1426589e70d79 0x1fdc52a86f10d0a 0x240c2de87070126 0x241447d88ff0f5e) (w 0x185c3f847f78fea 0x23ec0498aa30746 0x2414479890307f2 0xe8c5d78bfc8c2f))) (q (q (w 0x23cc30b88f714aa 0x23ec3fa89050fee 0x185e47f87af0732 0x173a3d7c23313e5) (w 0x1fc62d285ab03ce 0x4b408f8ba311d9 0x185e31a86168feb 0x2e123fbcae10721)) (q (w 0x1ea44dc480d89ca 0x1efc3ef83db109a 0x2f9c482852f0aee 0xe8c21a84cb0936) (w 0x18d447f8bbf1612 0x198c47c88c111e2 0xe5c47d80930bca 0x13e436747a98d3a)))) (q (q (q (w 0x1f4e3f287d29077 0x1ea647b87a911e5 0x2bf43f2c6351611 0x1a741cb880d0f52) (w 0x126c28f47a98c2e 0x203631a85ff1612 0x23d241ec1410a4d 0x1a7433e87a9101a)) (q (w 0x1c4447747a98c2e 0x23fa41fc8f7101b 0x18443df48519766 0x18d447f47bf8a5e) (w 0xe8c08187bf139b 0x23c45c288f31546 0x179433188f91182 0x127447d87a91206))) (q (q (w 0x40e30b86a1120a 0x23ea3dfcb0311f5 0x27644e9485190a2 0x2a8c1d189cd1372) (w 0x147c1ec8b8511e6 0x1ea4481810311ea 0x128424e868511f6 0x15fc47b41038c2e)) (q (w 0x185c250849d0206 0x1f8c308856a8207 0x10d42de88f50a5e 0x18d42ff88ff0a3e) (w 0x23dc47c88c111e2 0x23ec3d4890309c6 0x1bc448284cb0cfa 0x24c08186170936))))) (q (q (q (q (w 0x23fc1d18be48ad7 0x23cc26588fb0c6a 0x15ae3d489030ad6 0x23ec47983a31605) (w 0x19f42c389030bff 0x40c3d48b850c6a 0x33c25341038ad6 0x15ae3bd8334894f)) (q (w 0x1a843bdc5570de1 0x1bfc384890511ee 0x27361d187be8fc7 0x1cc51949d991f6) (w 0x240c3f1810293c3 0x40e04986170f52 0x185e37e8b470a21 0x126c2c147a98246))) (q (q (w 0x29543784a4f8b02 0x2b861d184229547 0x40a581c3a31371 0x273447941038c76) (w 0x1c042c388fb08da 0x40c33a8aa3120a 0x273631a88ff0126 0x14422ffc6350bfd)) (q (w 0x213c42487cd023e 0x4845a74b138dfa 0x1b9c28785110d22 0x213442488450f9a) (w 0xe7c1d3884b109e 0x230447887bf0dfa 0x23ec47f870111f2 0x157447a88a3173e)))) (q (q (q (w 0x161c22a85290a8e 0x2a8c48286010cf6 0x18d404981030cea 0x23aa090c9cd0732) (w 0xbdc18387bf85de 0x212c42688370d86 0x12ec27688830dfa 0x161c2ff857f0996)) (q (w 0x2a8c48287010cf6 0x16f404981030cea 0x48447d863511fe 0x17fe1d18a168243) (w 0x2c245e884cb11e6 0x241438081211206 0x115404986751546 0x18d447f88fb0206))) (q (q (w 0x40c2498b1c8243 0xbd40f881dc8f9b 0x1f345fb41dd85de 0x2fc06281dd11d6) (w 0x230c3e6847f000e 0x2d220eec8f30206 0x2f4c42886fd0dba 0x23fc48184cb08aa)) (q (w 0x1a1442847cd91f6 0x132c3e689051546 0x101c5eb857b1206 0x24c30183d90812) (w 0xe6447a81210c6a 0x1f3608181dd08da 0x228c29484551625 0x77423683990aba))))))) (q (q (q (q (q (q (w 0x192a424c10311ea 0x23b421b83330dbe 0x23ac5a182a710c2 0x20dc3c086c3060e) (w 0x215c4268793102e 0x220c37e88511096 0x16f42bf84cb09da 0x2a8c5e889051206)) (q (w 0x23fc47d82870cf2 0x1e06102846d0732 0x132c27588511205 0x1e0433f86850afe) (w 0x24c0ee87cd1092 0x48609086350206 0x10ac47d83a313c1 0x151c2bd844510c2))) (q (q (w 0x7742658a1683bb 0x11c447983990746 0x40c22a812108ea 0x1c1c481410391f6) (w 0x23fc081812197de 0x2a5a049c0930c6a 0x68c2c940b98172 0x7760d082b08207)) (q (w 0x165a0edc19d03b5 0x68415742b18346 0x89e0cf8226855f 0xab20efc19d03bd) (w 0x68450c42ad8342 0x165e0d18b148b27 0x85a3c0c4a11635 0x1c1c4e94217832e)))) (q (q (q (w 0x172e2cd85ca8f27 0xea234bc59f0d2d 0xe241f343a9870e 0x8660cb821887cf) (w 0x173a2e6c59b0b99 0x167c34c45cf8b36 0x1a562cf86948d33 0x71214bc199052d)) (q (w 0x167430c41c5832a 0x18562ce86148c33 0x1192234c38b08d1 0xe2c23344658716) (w 0x8560cb821488cf 0x71a0e4c1950391 0x66c2c641c7832a 0x162e0cd858a8b1b))) (q (q (w 0x2a6a2c7c19b0b1d 0x3c45d447cd81de 0x212e3838a129093 0x15fa14ac1990529) (w 0x65c559484d8ab2 0x230e1c48b4e909f 0x1f2a4e6c579165d 0x1c7c00147cb8716)) (q (w 0x1c8639080028e3f 0xa38bc7170005 0x1c6c00147198e32 0x1c6e39c81a48007) (w 0x69239cc73b0349 0x1cfc0d2473b8e7a 0x6963a081a48e7b 0xe4211bc757046d))))) (q (q (q (q (w 0x1e6c1c8473f8f2e 0x1bf642b86fc8723 0x1f9a11bc81f046d 0x21043a247419082) (w 0x1d3e420874e8e8b 0x1ce238bc8430e2d 0x210c39f47399086 0x1d5e41a87e88e7f)) (q (w 0x1fea3a4c8350e91 0x20d438c4797906a 0x1cee41a873a8e33 0x1faa3ccc8350f31) (w 0x2054001479b902a 0x1cf640a873c8007 0x1e921c8c8150721 0x1f743dd47a58fba))) (q (q (w 0x1c7e3ee871e8f77 0x1d323cec7dd0f39 0x1e243aa474d8f12 0x1e1e3c487868eab) (w 0x42390c7890e41 0x6ac008419d833a 0x68e0d180108357 0x420cfc19f0021)) (q (w 0x6a400841a18342 0x1e2646680108353 0x423eec8d90021 0x239400847e791c2) (w 0x1fae46e80108fd3 0x6ca008c85f0021 0x340d940098012 0x3e00781b2801b)))) (q (q (q (w 0x162a0d9c38d0b19 0xe342c7458b871a 0x6ce2cc81b28b1b 0x16322c5c5990b15) (w 0x1c14506458d8b32 0x1fee38389c08b1f 0x1e7240ac4491399 0x23aa40fc4d7099e)) (q (w 0x5c421442f185e2 0x296c51885150972 0x2e5c5298b5d14f2 0x24e31d8092906b) (w 0x28c4420c3df15c1 0x23d4479884396ba 0x1bfc47d842b11fa 0x15ec4828903170a))) (q (q (w 0x1274350869d0942 0x215e04981030cfa 0x18143038aa31209 0x24c47e85bd0c96) (w 0x24c42188fc90bf 0x23ec1cc846d11e6 0x1c1c32a88fe919b 0x196436547e38fc6)) (q (w 0x1f8c4818b5511b3 0x125c2bd842b119a 0xe6442b84950926 0x10ac42047e391ea) (w 0x1de609187789083 0x19f242bc2e50b25 0x1afa466c0930206 0x193437288dd86fa)))))) (q (q (q (q (q (w 0x275c3938a6d106e 0x2d4a470cb5d172e 0xe643f184710a8a 0x7c54e47e38126) (w 0x3400481a091cb 0x110c42f88fe9383 0x228c2ae85810856 0x2e5c3938a3f0ef2)) (q (w 0x35c4ff485f96ba 0xa1c15388eb060e 0x274e2088580939b 0x217c482855b1546) (w 0x13b444189cd11da 0x11fc14388f5164e 0x145242fc397018a 0x278609689cd87be))) (q (q (w 0x24c081885f0cfd 0x217e46688fb0fc6 0x157428881231145 0x217c4814a0d8a52) (w 0x1574420858090bf 0x28c451f87791146 0x2e5a420cb5d172e 0xf7c5a54a1394f2)) (q (w 0x110c2bd8529142f 0x23f43f18b0908aa 0x2c444754a198126 0x27ec5dd84b501ba) (w 0x220c00380bf018a 0x13ac27f88f308fe 0x233422a8a190996 0x23d43f1839710be)))) (q (q (q (w 0x23fc3138aa290bf 0x233637f8707120a 0x19fa50ccb270fc5 0x13ac54bc47f018a) (w 0x19f446689031432 0x1f8c1cb810310be 0x156c2bf485f8126 0x2942466c39717f6)) (q (w 0x40c4664a9b877e 0x1902466c0930fc6 0x110c4284ab38886 0x2fec2ad858115c3) (w 0x24c3f183970206 0x233426589030d0a 0x171452848cd90be 0x183c2f74b158b86))) (q (q (w 0x1e743e581a507ca 0xbec0e185a30742 0xb8425b845703ca 0x23ac06e84b513fe) (w 0x2b5c5dd8775054e 0x2e5c4fd86fd11da 0x13fc47988831082 0xa1c50c84cb09d6)) (q (w 0x230447888f90d06 0x1f8c1fc88fb0206 0x241404988fd11ea 0xbee42f88cd0d36) (w 0xd6c2d1cb9b0dcd 0x14a42ae88419146 0x286651c86e6919b 0x89a51cc5290aba))))) (q (q (q (q (w 0xd0c0d88b1b80b6 0x29543c086b1068a 0x1c05f8b10963b 0xd1411d8226965f) (w 0x2c0618b478696 0x2d2e4eb878a9693 0x241458e88cd11d9 0x1a14049839714aa)) (q (w 0x2acc2bd48cd8cf2 0xbec04988cd1567 0x144258ec7e310be 0x29e45a7c6e71392) (w 0x2d564eb8b97108a 0x14a4482845511ea 0x211451d8a0c973f 0x23d45cf88ed1472))) (q (q (w 0x193a506c90508aa 0xcbc2f94a3996be 0x1a6c5068ab2973f 0x1a1404987e3163a) (w 0x283642f82fb0cf2 0x2b8417d88cd0b01 0x1a1450684cb1206 0x23aa466c7e310be)) (q (w 0x2eec25a80dd165e 0x23cc23f888313f6 0x132c46684eb09fe 0xbec22a8679141a) (w 0xbee42f87e3072e 0x241447f855b1505 0x1f8c48186ff0e0e 0x1a6c5c08904919b)))) (q (q (q (w 0xbee42f82fb119a 0x151c28f84070b01 0x23362a38ab290bf 0x23cc46684cb0bfd) (w 0x23ec42f845508ea 0x217e3f182fb0126 0x1044221812111fd 0x151c42f8581119b)) (q (w 0x69217dc7e305f6 0x299421447e384e2 0x283624a8b3890bf 0x2ace33f84970d05) (w 0x1a7448286ff1205 0x1c2c4774b1d8d42 0x27ec3e98b649673 0x2e8e31b88fe9703))) (q (q (w 0x2d744038ba9897e 0x23d42c3890507be 0x16d42604bb191fa 0x155c5d88a0c8b6b) (w 0x4bc10a4bb18a8a 0x1dec5d48904977f 0x2d7440385ef0c0a 0x23d45e283df0b0e)) (q (w 0xe645d888fd16a6 0x2d725d4c09305f6 0x23f447f84bf100e 0x19f45d88bc497a7) (w 0x24c1cc82fb1752 0x1d4c5df87129753 0x8bc202879d0ed6 0x145402283a5073a))))))))) (q (q (q (q (q (q (q (q (w 0x108c2f785f50a1e 0x28c440387d3084a 0x23c447c8b5d13f6 0x18ca5dfc3df1182) (w 0x2f9637a8bc5848a 0x49c38f477b8ef6 0x14543f683a50086 0x1f4c0d984250846)) (q (w 0x2d744fd8bbf1462 0x198c1ef88c111e2 0x23cc24285a111fa 0x23d45d8857b0856) (w 0x1154238846d0926 0x24c17d83991752 0x2ec61af87229753 0x2aba5dfc69d17c1))) (q (q (w 0x2d925f7c3a5073a 0x11545c44bf78a6e 0x2ff65938ba89713 0x11fa5ffc5371701) (w 0x7641794c01817e 0x1e4054871e9807 0x1fb4212847f00fe 0x6cc2ae8bf317f6)) (q (w 0x2f4c45187b10b0e 0x23044788bff13f6 0x1b5c28483970cc6 0x1fba5ffc8fd07be) (w 0x2de42124c058e42 0x15745a14c0780e6 0x302460388609813 0x5d4451855d17e6)))) (q (q (q (w 0xf7c5ff84ed1106 0x5f44304bf391fa 0x5d44518c0917ff 0x16845f984ff1106) (w 0x24c5fe8ba905f6 0x2ff60bf88ee97e7 0x245494c079106 0x1a02605c00d001e)) (q (w 0x2ffc4414c0d88aa 0x303e1ce87ca97ff 0x2fce17d863717e5 0xf7c3d880730849) (w 0x10ac222886113f6 0x24c2c08c1191fa 0x2fcc4828ba90ab6 0x304e21b864e97e7))) (q (q (w 0x294260ac30713b5 0xa1c5914c178416 0x30663038baa9647 0xa5260dc8fd11fe) (w 0xb5c05582b50b92 0x20dc25a89db0d7a 0x30764fd8bbb13ae 0x2dfe477813d16fd)) (q (w 0xcd41c286bb1839 0x2a8c37b8685069a 0x1944303860b120a 0x28fc3c588170c9e) (w 0x2dfc4768b9713ae 0x198c47c88ef136e 0x23d42a3809311fa 0x2dfe08d8ba917e6))))) (q (q (q (q (w 0x23ca51cc6071471 0x23fc22a847516fe 0x1044221851f0a4a 0x151c2158445080e) (w 0x240c5d48bf311ea 0x307622a84b496ff 0x23d460fc5470b01 0x2dfe5bf8ba917e6)) (q (w 0xbb2610c0f50989 0x13fc5934c2383de 0x1114430818f1106 0x46c22a8522831f) (w 0x23bc0c78c1e984b 0x2ea45f988f516fe 0x23fc5df8902831f 0x155c48287010dfe))) (q (q (w 0x13d45df4b7f8936 0x1bfc47f89031753 0x2ce44814bf38e02 0x24c3bd8ba91673) (w 0x2fcc4828b1d16fe 0x24e17d818f0732 0xbec20a81211745 0x23342c0818f0126)) (q (w 0x23ba049c18f0126 0x2a3c2d141218e1e 0x156429488ef031f 0x241404989010d0e) (w 0x1eb217dc3990aae 0x230a466c66d154e 0xe6c2114b1d88c6 0xbee17d890296ff)))) (q (q (q (w 0x2c4a5d1ca4b0a21 0x126c5844b1388ba 0x2ea617d83990942 0x192c28787d31041) (w 0x18ec47e860707be 0x208622e842b0a52 0x1cb630383df0e59 0x1302410c8211209)) (q (w 0x208447985b18b62 0x2ea436585830b76 0x128424a85570936 0x24041cc854511ea) (w 0x208647f82fb0126 0x169428787d30ff1 0x23ca5d4c3df0746 0x24c4808b1317d2))) (q (q (w 0x151447a84950a52 0x20845f085591146 0xbec1cc84a10936 0x48c5d186e685f7) (w 0x19a4288482186b6 0x1b9a3bcc6e70ef2 0xbec2bf4ba38cd2 0x2adc143867085f7)) (q (w 0x2fce4768b9716aa 0x1bd260fc45d0c2d 0xdcc37a4c27892e 0x30ae5bf84c09853) (w 0x2d12616ca790a29 0x12d2617c8ef061a 0x3644fd8c319776 0x230a619c8830996)))))) (q (q (q (q (q (w 0x1ff261ac3a5073a 0x1c843ff47fd8f3a 0x30e606c84b4986f 0x8d430a879d1021) (w 0x204631b8b848c2b 0x1f12602cc050b15 0x162425985ef100e 0x30ee22e83df0746)) (q (w 0x13145e680bb1525 0x147c291805d1527 0x1a1c31d8850987b 0x30fe31a8b5290a3) (w 0xe6417d84f7180d 0x208629b882085f7 0x301e309861114a1 0x1bc2620c6070c95))) (q (q (w 0x310e3538be597ca 0x1de2622c6a70de1 0x23ba3bcc5370246 0x1442623c6e7151e) (w 0xbea624c11f0a6e 0x3145974c4b964e 0x23f453c8b64965f 0xb3c3564b65972e)) (q (w 0x46c1438344989b 0x1f3e55387ce989f 0x1322415c82b0a1d 0x20845f94c51804a) (w 0x157445185290d0e 0x13b461788829043 0x132c410845d11e6 0x2b8431d8c109043)))) (q (q (q (w 0x1a1c2c082fb0996 0x24c48082fb1042 0x313437b48219206 0x156c4e94ae18de2) (w 0x24c1cb8ae105f6 0x208448282fb0ab6 0x119a410cc4b11ea 0x2e9437b47f78fee)) (q (w 0x641d449d38a52 0xea621a84251372 0x172a5d2c43513b9 0x172e4ed86bd03da) (w 0x10c00c87210f41 0x26e421283a908c6 0xea621a850f0a26 0x1e862b085630731))) (q (q (w 0x115450b4bf38dee 0x1fd45f988a29823 0x2fce28987f5823e 0x144c617c16d0849) (w 0x1a8423684a6989b 0x3156391881298a7 0x2cb25d3c1d1174d 0x48c5be4b2d8936)) (q (w 0x2cb45704b7d8236 0x2d5e5ab851498af 0x1afa62cc6871759 0x316e2e4865103d2) (w 0x130262ec6070dc5 0x143c62fc39b08aa 0x2fc2414c619372 0x1fb2631c4c70982))))) (q (q (q (q (w 0x119e0d984670f76 0xe9425b80150851 0x1b0c15d86968f77 0x3d426346978d7a) (w 0x319e351867e98cb 0x31a620083fd0845 0x108c02380150e41 0x1f5c2a04c6b884e)) (q (w 0xb5c3df45418f32 0xbdc06a8671050e 0x19b405984648f33 0x1fb42c547bf8cde) (w 0x31b607984c88faf 0x109c211804707cd 0x103620680a098df 0x192c32884050f5d))) (q (q (w 0xe6c2634c718b7a 0x10141fe85ee98e7 0x30f623a8c3c98eb 0x12d23cbc797101d) (w 0x1c8c3ff47998f32 0x31de1d584c0901f 0x109263cc68718b9 0xdc41134c7b87b2)) (q (w 0x4f41a24c7d8696 0x32061d884c698ff 0xd2c1a382c1055d 0x321614382dc9907) (w 0x894643c139068d 0x322e06480c69913 0x323629280c30901 0xe5c2a383e917f2)))) (q (q (q (w 0x220c5b1857e991f 0x2ff65ba88f717fa 0x1a1c294854b1081 0x21065ba88f71206) (w 0x30c5ba8a2111ed 0x21045fe4c918902 0x24045ba88f7191e 0x208447b4841920a)) (q (w 0x2c842c04bfd96ea 0x23dc5958bfc9927 0xcb43734bfd96ea 0x29e453686710a22) (w 0x14a45298b97154e 0x210447a845d17fa 0x2414480868711e6 0x1e6455a432d9206))) (q (q (w 0x2a0c47b479988b2 0xe54648484196ea 0x23dc42082fb16a6 0x120428f484196ea) (w 0xbec2038137072e 0x228c59585811442 0x23fc30386e506b6 0x240c48086871082)) (q (w 0x23dc47e8b9714da 0x152c50c484196ea 0x2dd447b88410a52 0x29b448189010d0e) (w 0x11744f04841972e 0x2e5c53c884111ea 0x2404479832d11fa 0x163a196c8ed120a))))))) (q (q (q (q (q (q (w 0x23da420c2710616 0x28661ca8b751926 0x23dc55acb2b0125 0x17a41994bfd96ea) (w 0x171433f85a5050e 0x18dc47d81030746 0x1a4c348879f0e46 0x1b9c307860d0d0a)) (q (w 0x1cac5778a6d0dd2 0x23f437e8a53172e 0x230447888f90c6a 0x24c1db88f31206) (w 0x152c451835b0a52 0x2dd447b832d17fa 0x27622f4c8ed120a 0x1fb464ac58d0c76))) (q (q (w 0x1b9c30886910f3a 0x17945cb8a6d0dd2 0xd6c2f488ff1836 0x2ff4294854b1146) (w 0x241448188f111f2 0xedc33188ed11e6 0x2dd447b832d0126 0x2ff60818bfa8bd3)) (q (w 0x14a450b84550c6e 0xe542f488f51432 0x2dd447b832d0126 0x2fea64bc63511fa) (w 0xf6c40f4c9988aa 0x2fec22a84b30a1e 0xe8c2c3858d0fda 0x179431d88fb13b2)))) (q (q (q (w 0x23cc48188f111f2 0xcb404983950cc6 0x17a447a8b7511ee 0x2e5c53c8a5314b6) (w 0x2e7c2894c9b992e 0x23f460d83df0c0e 0x23d447689051936 0x2e5c56b8a790bd2)) (q (w 0x32525cfcc9711fe 0x198c47989030bca 0x14cc3ce87ed192e 0x2e7c29a88f111f2) (w 0xedc2f488f5120a 0x2dd447b832d0126 0x14542c38c98973f 0x23f409683df097e))) (q (q (w 0x2e5c53c8ad7173e 0x17a447a8c9711fe 0x23b41968093072a 0xcb64828b7511ee) (w 0xbea2f4c6050cc1 0x117450b4a839506 0x2a0c294854711ea 0x23dc17d863511fa)) (q (w 0x2a0e48088f316ea 0xe541c98c91187d 0x14a42a58c46973f 0x240c4808687173e) (w 0x24145418b7511ee 0x28625cfcb9714da 0x23d422e8a170a52 0x2a0c31a88fd173e))))) (q (q (q (q (w 0x230a50cc90111e6 0x11542594a8381ce 0x40c1d18bfb173f 0x23cc265863711f6) (w 0x294c52d8583072a 0x286404984490c6a 0x1202224cb7511ee 0x101c28f8525027e)) (q (w 0xbec1cb85470b02 0xcb45ba88f71042 0x31e442888fc9043 0x2cac2c185290996) (w 0x2e5c536890511fe 0x28660628b4890a3 0x694603881f0f31 0x228c11a83630c22))) (q (q (w 0x14a42a586e70dc6 0x21442158c5b1656 0x23cc46088f111f2 0x272c5538a5b11fe) (w 0x1c9c5cb8a6d14a6 0x2414480868716ba 0x14a45a74799876e 0x117433882871656)) (q (w 0x23dc410879911ea 0x2a9c19688f316ea 0x2e5c5368a7914a6 0x241448086870892) (w 0x2d6c5a2432d9206 0x23dc55a832c8f33 0x624451482196ea 0x160c27e888311de)))) (q (q (q (w 0x20842a5832d0126 0x23ba428cb7511ee 0x112c43088a30316 0x152c196809310a2) (w 0x21465ba88f71042 0x1c6c5e987410365 0x1ba447e835f07be 0x1a4447d8c070c76)) (q (w 0x276c2de85c90d26 0x13f4441830d0d86 0x230447888f90996 0x294c4e589051206) (w 0x198c47f8b9714da 0x2dd447b8093076e 0x18ec30388fc90c3 0x1fec4db88fb0c9e))) (q (q (w 0x160c55ac42b0896 0x241448188ef10c2 0x24c47f8b5d0e4e 0x23ea430cb7511ee) (w 0x11244304b498c76 0x23d419688210a52 0x2ad4049432d90a2 0xc2c13883848893)) (q (w 0x1b9c3498691180e 0x184432548218dd2 0x15fa430c42f10a3 0x1e6255acc9309c6) (w 0x15fc3ccc4cb09da 0x23bc5ba88f7065a 0x2d3e48189051202 0x2d3c294854b031d)))))) (q (q (q (q (q (w 0x1a1c4778b7511ee 0x63e48189051202 0x2d6e1ca83c518c5 0x306e1ca83ab18c5) (w 0x160a2f4c5bb0bd1 0x157417d8c4796b6 0x1e6453686e7151e 0x63c5a78529172e)) (q (w 0x241448189010d0e 0x23bc5ba88f7065a 0x160c5af8448831f 0x13a44818a3511fe) (w 0x23dc196818f0126 0x19c20c7c90516ea 0x1126143832d88aa 0xbec208839715c1))) (q (q (w 0x311a3cccb2b0b02 0x23d458988f309d2 0x29542af85491146 0x23dc0c787990a52) (w 0x2b823ccc90116ea 0xfd42924a8f8c4e 0x120400580c3169f 0x18d45b24c9196a6)) (q (w 0x23d42af88a30a52 0x1e640498b2b0a92 0x32560c78b7511ee 0x23f431d87fb11f5) (w 0x160c215844b1702 0x157c45185291206 0x24c595854911ea 0x63c5ba88f70f32)))) (q (q (q (w 0x325447f8b5d0e4e 0x36c3a681c48ff7 0x12dc3f7830f060e 0xe8c2c686c30b52) (w 0x18ec47d89d90b7a 0x1e6433189030bca 0x294c4e58aef14b6 0x23cc4418b6511fe)) (q (w 0x1fec26584e909fa 0x23d42af88a30a52 0x1e640498b2b0a92 0x32540c78b7511ee) (w 0x63e15382ec81b7 0x45c08c80b501a5 0x154c2a78398816b 0x1cec3a88216861f))) (q (q (w 0x1e661d684c68e9b 0x1bc23fdc7fd0b99 0xf6456849d98c4e 0x2b46291852508aa) (w 0xbd417982bf03b9 0xbdc26586ce96cb 0x118407084b8992b 0x13bc2728398992f)) (q (w 0x14e426685769933 0x140427c83989937 0x32762508afe89f3 0x26fa5f0c5d117c2) (w 0x2bfa4dfc49b081e 0x30aa64fc3950bae 0x147a615c3d90a2e 0x7ac3fd4c8d991a))))) (q (q (q (q (w 0x131c2d982f29943 0x328e09b85228b67 0x9c0f882e703b5 0x1b32652c4c70b72) (w 0x1d2a653c6a9062e 0x1bda654c1c50e3e 0x71a655c62306e2 0x3041574cad8e8e)) (q (w 0x1652657c343068e 0xf3c57f4cb18c76 0x15fc5bb4cb3872a 0xbec6598582996b) (w 0x2ddc47a8cb50a8e 0x15242bf4cb581b6 0x2ddc47a8cb5196f 0x294c553866c996b))) (q (q (w 0x160265dc5891973 0x13d465ecc8d13d6 0x13ac47a8afd0a8e 0x32d65bb80db196a) (w 0x1b3a65fc2a505e9 0xb3c3574cc1862e 0x188c1bb86f69987 0x331e2ea8bca998b)) (q (w 0xbea664c035022d 0x31aa665c395072e 0x1e741ce84b90156 0x32a2635c7ed0fde) (w 0x78c00d82d907c2 0x12e42d484230156 0x19c4635858b0746 0x194432586dd0cda)))) (q (q (q (w 0x23e429485330f8e 0x218422e88c111e2 0x32a6215858298d7 0x12e46548171084d) (w 0x144431d88fb0746 0x1f4c5778aa718d6 0x294c40b87b11776 0x23fc2dd89d713f6)) (q (w 0x36c2f2863515fe 0x11744828b771996 0x1aba635ccb51202 0x2f44666c5df035e) (w 0x318c1e486350c76 0x142463588f315fe 0x2ddc66580db196a 0x220c06e88ea98d7))) (q (q (w 0x1b3c18f83171107 0x17746054ccf8d52 0x3346310862305f6 0x19c414382d905e1) (w 0x6d406a86850d8e 0x334e1ec860285e3 0x14a4605850f1436 0x334417886f103fe)) (q (w 0x16ec2d4845d199e 0xc6c190888285e3 0x48c1ec85149107 0x8ec45188ed0c06) (w 0x188c37b8cc51956 0x14445be88a2998b 0x3314294855f0dda 0x19c414388831816)))))))) (q (q (q (q (q (q (q (w 0x333c36586d30d0a 0x2a9c25c82f108ba 0x294c5dd87d315de 0x23ec2ca83a313f6) (w 0x240465a845d0c76 0xbc663580db16ee 0x32d42848c471895 0xbc65bb82f111e6)) (q (w 0x10d43038665108d 0x285c1ef88ff17a6 0x23f44808cb50a5e 0x1243068aae908f) (w 0x17d42f783a7073e 0x174447d85890b4a 0x2bbc56b8b6b108e 0x2e5c22d84630fa6))) (q (q (w 0x23e450b89fb14a6 0x240406d88c111e2 0x32d429788fd07be 0x204447f48478b76) (w 0xe5434286e30c0e 0x21144798aff0d96 0x285c4eb845508ba 0x14bc47e890101b6)) (q (w 0x23dc4828847196a 0xddc605484785e2 0x14c445186f706ea 0xeec1d448838a52) (w 0x220c50b8ba508ba 0x10d44dc864b0c0a 0x16842e885d511fe 0xf7c06d88c111e2)))) (q (q (q (w 0x205c2dd884711ee 0x27ec3e987b113ae 0x240465a82f111fa 0x84c23187208753) (w 0x274c3cf88ed16ae 0x23c447c852d0a56 0x17bc30285f51182 0x1d4c096821496af)) (q (w 0x144c23180490e3e 0xe7c1178b57142e 0x16942fa85ef074e 0x2b5c1d488fb0b12) (w 0x2e5c3e98aef154e 0x230447889fb14a6 0xbc447e83df1202 0x16ec42388f7196a))) (q (q (w 0x192c1de8ca0842b 0x23fc21a89b90c9e 0x23c447c86050c6e 0x2dfa1d4c5a10d66) (w 0x7c42dc4b578856 0x23fc4dc839b1106 0x14b436983a90c6e 0xc745ca48838a56)) (q (w 0x1a14337829111d6 0x274c47686cb0da6 0x23ec2c485ef0c0a 0x1ec45538ad71106) (w 0x27ec5298b97102e 0xf7c158890113ae 0x23dc65a82f111fa 0x220e10a80db108e))))) (q (q (q (q (w 0xe641fc83a917e5 0x117422d88f31836 0x285c40b87b10fa6 0x240428489d713f6) (w 0x32d417888fd07be 0x1b2c353888311ee 0xea642380db042a 0x19bc14383311715)) (q (w 0x46c10286cb0d0a 0x2a9c56b85130bea 0x27ec5298b970fa6 0x220c1d488fb0b12) (w 0xf7c48080db042a 0x85665a82f111fa 0x1b8a198c5290f8d 0x192c1988a170cca))) (q (q (w 0x275c5e98817108a 0x85465a83df1202 0xbc447e88ff0c0e 0x36c57f85bb0ba2) (w 0xea648282151996 0xe6c1d18c6311e5 0x16942dd8afe8ba3 0x16245298aef0ba2)) (q (w 0x240428483a911f6 0x36c65a82f111fa 0x14521d4c2151996 0xf7c480845d0fea) (w 0xea465a82f111fa 0x2f5c5ab8c628feb 0x1f4c2fb87f511e6 0x142406d89fb0f62)))) (q (q (q (w 0x32d417888fd07be 0xea452a82fb1996 0xbee06d85d3042a 0x285c2fbc5290afd) (w 0x32d410a890108ba 0x2f5a3fac2f111fa 0x329452a839b178e 0x1ec43fa88f31836)) (q (w 0xf7c158850913f6 0xea465a82f111fa 0x36c10a82fb0da6 0x1fc43cb861885f7) (w 0xf042018645045e 0x108c2d285ef0bea 0x2e5c3d88aef15ae 0x16242e889fb14a6))) (q (q (w 0xea436b82fb11f6 0x23f41ef82151996 0x36c35988f905e2 0x8564808cb50a12) (w 0x144a117c45b1639 0x11745c142f1947a 0x117427f8c3285f7 0x36c5bb84eb11e6)) (q (w 0x85665a8901042a 0x294a1d4ca9f05f5 0x2fac33f45d1954e 0x1fd634f8cc08f2f) (w 0x211e153821f0685 0x1982441c47b0d05 0x1bd2475c62b0502 0x28ec63049d3848a)))))) (q (q (q (q (q (w 0x102c28f4a3d94ee 0x3c4601440b882a 0x2c76207839894ef 0x31025abc2a70689) (w 0xa843404b7d886a 0xe8c5a44b7f8d3e 0x1bcc1b985669693 0x1bca5c5c69b17ce)) (q (w 0x2a5c33e4b958c52 0x24c27d8b30952f 0x2f4e06d821516ee 0x180a5f5c4fb0b05) (w 0xa9c5ed4bf38b0e 0xd145ac88ec9807 0x115433c85110236 0x36c04984fb0982))) (q (q (w 0xd344fd87d311ea 0x1a144eb88450dce 0x160a5accb77042a 0x1b2c5ac8c0b878a) (w 0x85404984fb17a6 0x2d6648280db16ee 0x1f2c25c81710a21 0x108c21383e100fe)) (q (w 0x23f45ac88f31692 0x1f4c37186110c0e 0x27ec42287b11776 0x230447c88f513ae) (w 0x1b2c3428905076e 0x2ddc04984fb17a6 0x23b25acc0db042a 0x2a4c0a088a306b6)))) (q (q (q (w 0x30f461585270a96 0x38c4ff48a388ea 0x1cec0e28721056e 0x16942d585c1002e) (w 0x1d5c3a488fb0b1a 0x11c3d187a70c76 0x2d24211842718de 0x181c47e88a311e6)) (q (w 0x1b8c37386110c26 0x294c42287b115de 0x2d6428489d713f6 0x198c46088f111f2) (w 0xbdc3658685120a 0x24c27d8bd30da6 0x71606d821516ee 0x8545bb8beb0125))) (q (q (w 0x7160e2842b01b6 0x13ec0e28a3511fd 0x36c5bb82150126 0x2ddc04984fb0bee) (w 0x1b2a0e2c0db042a 0x1d2634d85f79662 0x36c10a809309f6 0x1de206dc1c516ee)) (q (w 0x7ec2ef41c586b6 0x1d5e39c8764842b 0x1d961ca86a71611 0xe623bccc430731) (w 0x14923d1ca69188a 0x4b40b948a3861e 0x32e06580c69183 0x1322476c6870dcd))))) (q (q (q (q (w 0xe542b348f988aa 0x9b413887229527 0x17140dd85a69663 0x2d6633482dc9693) (w 0x2f4e3ce88310d29 0x2f4a5f5c40915e9 0x1312247c2bd091e 0x1b8a615c47901ee)) (q (w 0x149a247c6e9091e 0x32b2619c47b027e 0xf4c2814c3d83c6 0x3106155834a8a07) (w 0x328a418c79d1061 0x124c2414c4388f6 0x311e41b86bc988b 0x1b4a547c397151d))) (q (q (w 0x2f12625c5d50642 0x2f1637a86f10822 0x31862ea831b0d99 0x12d2635c3970c65) (w 0x11742594ca188ba 0x32b650483449947 0x323265ac77f066d 0x330657e84eb0a8e)) (q (w 0x160c2c084fb14a9 0x332e37586ca998b 0x1bc2667c6a30de5 0x2c8435385570cba) (w 0x33463d888088cbb 0x2c84353865d0d95 0x1b6436d882a8cbb 0x240422e8c3b0b12)))) (q (q (q (w 0x13ec275809311e6 0xf7c37f89030996 0x18d447d88fd0b06 0x36c38088ff0c6e) (w 0x1b6466289048db3 0x23d406d883f1672 0x13d45dc86ca8db3 0x23fc4818b210cb2)) (q (w 0x1b6e06d87010dfe 0x2bf427f844517fd 0x205447f87071206 0x20ae36d890501b6) (w 0x241432e812111fd 0x20fc36c882b0db6 0x155c2bf412181b6 0x1c1c47f865d9642))) (q (q (w 0x241441581211206 0x36c41f86d90db6 0x1b662498b528243 0x1b6e313861b0732) (w 0x2bf427a85471925 0x1c0437f88ff1206 0x20fe06284809057 0x152404986db18ad)) (q (w 0x23ce2a485808db7 0x2dd447b882b120a 0x323247dc12101b6 0x2bf427584f5080e) (w 0x1b6c38388fe91fb 0xf3404988fd1206 0x20ac482854911f6 0x48406d8b7511ee))))))) (q (q (q (q (q (q (w 0x20342c188f68127 0x15fa36dc09301b6 0x23dc47f8b210a8a 0x36c48287030e02) (w 0x32dc36d80930242 0x36e5bb80930242 0x169a090c49d0d5d 0x178a36dc1b50b0e)) (q (w 0x301a406c3d303f6 0x1442415c6930d22 0x1cc435f48f78246 0x9c05f819c91f7) (w 0x23fe110834691fb 0x246a480c4ed098d 0x16c0cf4903861a 0x2ce61ef8512920b))) (q (q (w 0x2dd62e385c9180d 0x2dde12f82630e35 0x2ee6093812b0e3d 0x2ffe2ae85590731) (w 0x19f265bc13d068d 0x15da66ac49d0926 0x11fa178c12d05e2 0xb0437a4cd78926)) (q (w 0x2bc624d8af099b3 0x336e29280c30a3d 0x17d2600c4931801 0x217c17d4cdd87be) (w 0x20c434b485f8746 0x337e15583449063 0x277e36189df0b51 0x33860b380b702d1)))) (q (q (q (w 0x338e11f82410ded 0x3396150869f0cfd 0x12fa673c6b50dc5 0x3041a14b899712) (w 0x9ac1294ce9868e 0x2a960918aa499d7 0xc0439884f31121 0x33b653485228603)) (q (w 0x2c2264ecc9d0d95 0xaba666caff199a 0x23f426342af858a 0x205c3284cef8982) (w 0x1d8e3b1825499e3 0x27de576820f13ed 0x131a679c2e90695 0x2f40d04cf5988a))) (q (q (w 0x149424a8b1c99ef 0xb141564b1d8a4e 0x1b9267cc6830cfa 0xf1c1da4cfb8c1e) (w 0x320a67ec4c9098a 0xc044884cff8442 0x34062c385f48603 0xbba401c8030be5)) (q (w 0x2a740d781f103ba 0x9ac4324d0396ca 0x341e14886709a0b 0x9423a7c74f0e35) (w 0xa4416d4d0994c2 0xe342cc8ab09a17 0xf4c1e484c69563 0x343e12683329a1b))))) (q (q (q (q (w 0x330a688c1bf0b15 0x132c6394cc38dda 0x344e55b867298e7 0x193a63ecc7d0689) (w 0x12542924d158856 0x120268bc83d0902 0x6fc4bf4d19892a 0x15346138cec9a37)) (q (w 0xd5c199454d872a 0x18b437b4c278512 0x34762c4866e99db 0xab268fc69b16dd) (w 0x102416086030676 0x348631086f10de6 0x1bcc28b833b0c05 0x1bbc28c45178de2))) (q (q (w 0x348e19e85248a33 0x17e42fd85190dea 0x2a5c36685930a2e 0x34841cc8c9907a6) (w 0x1a6c33f867d018a 0xdc4379451799aa 0x164c15f89c10c46 0x31428b86cf03fe)) (q (w 0x145e34d867f0cfa 0x109a28cc17b1171 0x10dc32845f98746 0x34863af82568bf7) (w 0x244252fc1bf14bd 0x3a425a4d1b9a36 0x24f40c288669a4b 0x349e0538a07940e)))) (q (q (q (w 0x24a694c0830849 0x6044474093957e 0x34b60c0889e9a57 0x26b2697c1f70d99) (w 0x10d42124d318e1e 0x2e363868b8c9a67 0xd5456ecadd0df9 0x3400488c69a6b)) (q (w 0x27b42124d37801e 0x1bcc25086ac93db 0x1d042c64d398dee 0x3400788ca9a77) (w 0x3c417a4d3d8012 0x2acc5074d3f83aa 0xe8c49c4a0f8cfe 0xb1c1a14d419282))) (q (q (w 0x35161b88cae9a87 0xfd26a3c49508fd 0x1ab26a4c527167a 0xcc0894adf95be) (w 0x105431c86328067 0x286c37a86f3044e 0x274e4e986f09a97 0x350a6a6c4d31705)) (q (w 0x7c412d4d43857e 0x2b7c3554d4f83ee 0x14bc29888be8d57 0x35460ce82f495bf) (w 0x33f26a9c5970cfd 0x1fbc0d94d558c7e 0x108a6acc7231aaf 0xf7c2124d5b87be)))))) (w 0x357e23c8cfc9abb 0x40a6b0c1d505e9 0x6b1c6350c6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(25,7969898747490334834823),(28,954875282531164297),(40,792727552393306248),(73,93699757690744714754973746),(90,65289816507438526236926088),(92,116560246309013),(101,64383048328715367900954771),(109,1425454),(129,15705358563),(144,1135041812513890484),(162,119859250954395),(163,1414228693312036890),(199,1094477526137757862),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,194621209362531),(226,7708172398800220013494626989596701),(227,10847144907794660253702),(228,10847144912192706764806),(237,819750800968704134),(238,1089973376486105234),(239,1035927981128999046),(255,136905573990569),(266,1080992019110232241),(267,10994736874783114616842),(268,10994736881380184383498),(275,1053937981860438154),(279,284756435538809090376894529542),(283,128452353101016640017219596),(307,1080943079768596527),(330,282280554095039643588122443794),(331,11289920815357093109778),(342,837769598330101906),(343,1103514961828012178),(344,16242262243),(376,316941969902793790644191576123),(381,12618090917005437370455),(384,67707852753721205614714937),(391,121510733349021),(401,833265998635532440),(403,1116994424494465176),(406,1666447868389384242),(408,123709554401361),(456,14794739153262386675778),(468,4722884453457749278807),(499,12175328519691929477130),(517,130306826453197),(518,7674768884196946591880),(548,1666447872617250931),(562,12470404365078758055954),(563,34458149440711615975153682),(564,12470512453668838203410),(583,4237315833064303522959802078134545244209348674),(595,73752592536779443454320793),(606,73752592532275843088703636),(607,13356005721448725102666),(636,136903761952921),(641,9150634522432981614804),(651,9335174031210683580598),(652,131951865233505),(671,2028478672963555933725056765018140),(672,2515266406971510306941989988876316),(678,1139531116543705242),(692,1135030266232520860),(693,576493741612089370),(709,194620672491619),(710,194621209395299),(711,11806479192865622130736),(713,837771247731761298),(714,16242229475),(715,1859759),(721,576529479565541436),(728,1049465721267609810),(729,70428452361209932601024662),(730,1040456322989613266),(741,7627077366491404415415201427030088),(742,13282196222757367775272),(743,13282196226605859799080),(744,3039360),(756,1085481871217631337),(763,1121530462735106249),(764,1504258906229702670),(765,13577380161131920097297),(767,576517383058546770),(778,2271899778577775247328590166507581),(779,576511335945879578),(780,13429788193594314162220),(783,13208413754460270772294),(786,130307229155533),(814,1139543211977146577),(842,13724918087124272185396),(843,7627107077052457967525339046019156),(844,13724936103172250435636),(850,6789090952341408063623),(853,9150688575525389566132),(876,8634067138825179275468),(877,1612413472376422503),(894,3539072),(905,14351864145614343323654),(906,3121521),(907,14499438098204019736582),(908,14647012050793696149510),(909,14315123789751604543522),(910,2312442300355490579888528234397714),(911,14942159955973048975366),(912,15089733908562725388294),(913,15089887040847405711394),(914,3449143),(915,3481969),(916,3514655),(917,3547451),(918,316950433158366403938015133756),(920,1117015865104793657),(921,3547423),(924,14499591230488700059682),(925,14647165183078376472610),(926,14794739135668052885538),(927,14499591248083033849922),(928,3187043),(929,1139547611231617208),(930,3186983),(932,9335174031210012410057),(934,2150183021712667094620374800023562),(935,11031603344631304355874),(938,3350827),(939,11252964273515818975266),(940,3383599),(943,2482304),(944,2744623),(945,316946806048744545341571121166),(946,9335174029561080512725),(948,3186995),(949,14315123807345938333762),(951,1400645325454360590),(954,3547447),(956,76473745650166570851860680),(957,626471413208890032881827225804),(958,32644945066126123295129626),(959,2842939),(960,136355885326525),(963,3350845),(964,80273610948675),(966,11843386224801097678908),(967,1445681871819423758),(968,3547457),(969,13872496542763753201752),(970,13208891140419489685574),(971,75264598406563314047271062),(972,972895730502123655),(973,3285347),(974,14942313105852063088706),(975,15052993570294320398402),(976,139103053611165),(977,9335174027361318961352),(978,3318091),(980,4722780864068645773341),(983,2515288693821595292415957181939761),(984,3514703),(988,3187027),(989,12619077197077225750535),(991,916177787583101432530488442964),(993,1612413468148555846),(995,123709823844433),(997,2028466291749516060052333485178886),(998,118211795427475),(999,3039579),(1001,3514715),(1003,222108463186019),(1006,1035908187906162790),(1008,14056995507047899037784),(1009,1000289707586632952700958244898),(1010,9187577556224488177864),(1011,1080944184179867760),(1012,1116972981198831736),(1013,1053922586415644778),(1016,7302553858654636807934968194465862),(1018,1121529912375042229),(1019,2312442308819152052944432278290450),(1021,2434149150677748508063339809095720),(1022,13318999627365622546498),(1024,3383659),(1025,1364650067902414890),(1027,3481963),(1030,1117024664621359281),(1031,13318999609771288756258),(1032,1085486271882215624),(1034,1139543211977154769),(1036,12987485179385918226512),(1038,824256049930616982),(1039,122408203798455938494070850),(1040,34714232180086052712446159812967899255549509206050),(1041,1035929630799093894),(1042,3039535),(1043,3039595),(1045,20771641895413477735266988153133924386),(1048,4192714342501109059612010883309064809450373186),(1050,4722776358269995270214),(1052,576509136654090295),(1053,1121530461929537689),(1054,986403780672577675),(1055,1089988771796639923),(1056,96718677800186443045756969),(1057,4722848424660730306640),(1059,8966176069101918019757),(1060,100616656593031),(1061,13577348635934796931113),(1062,123709555384477),(1063,2170465435547780508135207559380998),(1064,111225898334040836526440525),(1065,1558296054712582203),(1066,28723617905),(1067,837771247530205330),(1071,34760417753075723381850126),(1072,13577380167729594302541),(1088,684627416971264024),(1089,1094498968963268755),(1105,986399382491603098),(1120,1288079525166628878),(1121,247615514018863101733507317766),(1123,837749804301860922),(1125,80273610948672),(1126,1508769654561849426),(1128,981864992377716826),(1130,1008886590141939808),(1132,1121530463808848081),(1134,930969599633468175431185702961),(1136,316950433453554853060027416641),(1138,1035923583082487945),(1140,1135006073687965820),(1141,8892375593004521857169),(1142,114852675792889122835365948),(1145,139103322202320),(1147,12765561280206010277917),(1148,118210788769875),(1149,7626800096939074717809861051875424),(1150,116009685147786),(1151,846779546028163211),(1152,1013428126947156118),(1153,9150404751430072582169),(1154,94018647244934),(1204,1117010363989803073),(1242,1094495120471548102),(1243,95667176218673),(1244,1504264404458881094),(1245,196819561537603),(1246,196819561537571),(1247,14832836817),(1248,810746350761476242),(1249,3383655),(1250,121508719665298),(1251,9150621011627119288416),(1252,102816283074587),(1253,3449209),(1254,1558304301049856026),(1255,1008908577555570715),(1256,119311441690777),(1257,139104597278893),(1258,1035947773545725979),(1259,3383424),(1260,1139544862318362829),(1261,576527280542253112),(1262,576514084792107088),(1263,316949223900487379383126261798),(1264,1558304301049856059),(1265,3481959),(1266,1914086473058533414),(1267,3088512),(1268,100617260548153),(1269,119311240405195),(1270,202865264640014),(1271,576522881690370096),(1272,71334740879533037279838348),(1273,2515288693821595292415957181939756),(1274,11142297321521979711530),(1275,2596457948433337526999429979430926),(1276,1094478076094898346),(1277,3506304),(1278,2351232),(1279,576491542320398358),(1280,828762948696744083),(1281,968386083359498375),(1282,11142315338119512449038),(1283,1835152),(1284,1094477525801844870),(1285,11437526296992653131814),(1286,133605831188693),(1287,9298276039463032791218),(1288,14020088512500382261301),(1289,2842752),(1290,118211527385238),(1291,576519582350270546),(1292,1053958323832209555),(1293,139104596893867),(1294,1891538234929102862),(1295,995363693812990016),(1296,123709823869082),(1297,1121523864993988761),(1298,1121523865665077401),(1299,1139547611231568050),(1300,851266649557827642),(1301,1139513522008596634),(1302,6752269523437428572296),(1303,3514721),(1304,3481935),(1305,70374113460238),(1306,132506252411081),(1307,123155503915032),(1308,4722929494952654798896),(1309,3383643),(1310,1022603762376592208827599511626),(1311,3416379),(1312,8264992611671437213754),(1313,123157785616442),(1314,1135030260057505857),(1315,123159933100122),(1316,707150362641645626),(1317,3121499),(1318,1134987379708313724),(1319,15101239504),(1320,2028448957264014187371642338213922),(1321,3440768),(1322,139103322218696),(1323,3481903),(1324,9335065931624279081170),(1325,3449175),(1326,576527279736946744),(1327,4722830383871055749134),(1328,3547439),(1329,1544761063621574670),(1330,2810191),(1331,1040432131183337622),(1332,139103053766856),(1333,9150593984536427307062),(1334,3416445),(1335,11548112178695171801122),(1336,846779546229497995),(1337,986407080079573139),(1338,1139547611231699122),(1339,1040432681274515591),(1340,3416411),(1341,16644055165),(1342,9335174030110500782264),(1343,1139547611231748312),(1344,16644055153),(1345,2028466291749552949036881277018130),(1346,136354475286653),(1347,136355549806721),(1348,16644833409),(1349,1134992872366907451),(1350,1089990962430238784),(1351,9335169527061703000269),(1352,13208413754460270542886),(1353,8265136760399987286172),(1354,8634085096041432768608),(1355,9003105606939157643476),(1356,8080597228530393317516),(1357,16617155289764583561958767352223170594),(1358,1035923583082487942),(1359,2809984),(1360,842274297670213779),(1361,1139544861982859464),(1362,94905289007702009469853725),(1363,3449203),(1364,3121515),(1365,65289669010057027776749704),(1366,102816753819802),(1367,2028448957264014187361744988487686),(1368,245127845437653925773738852358),(1369,133605831123122),(1370,132506252443863),(1371,3416435),(1372,11142315338119445266446),(1373,1117021357562339383),(1374,13651153631026661179442),(1375,11437445227251558137903),(1376,1116976274834137143),(1377,13208332681418425950255),(1378,139104060407925),(1379,1139544862318485724),(1380,1139531116342493384),(1381,1117027414004408500),(1382,7933045819780329840787),(1383,7969930299079226622057),(1384,7505387898412236316570225952514146),(1385,11585073225236054728730),(1386,13355929156954310008879),(1387,3416427),(1388,2974007),(1389,35063092006408789468790858),(1390,576493741612089386),(1391,1134992874514653275),(1392,9335169527061367455956),(1393,1612416766616289350),(1394,114852675792884724251983932),(1395,102816283836459),(1396,1116927895785627673),(1397,1094495120404332698),(1398,111225898334040836727767088),(1399,3449191),(1400,1013431426891849928),(1401,702630265642000443),(1402,121510599164104),(1403,134704738697416),(1404,134704738697353),(1405,123709622509772),(1406,136904298930380),(1407,9298280542513307254996),(1408,123709890977992),(1409,12322934004627232448586),(1410,113643749955257344492765209),(1411,1053968764360220736),(1412,9187577558973267247304),(1413,1914089222441615402),(1414,1914056233065988110),(1415,69519986937908557633470598),(1416,8486326530506415587462),(1417,4722884447410435317789),(1418,20106703344301110340738612848971055138),(1419,16616688732438838669006218255830958086),(1420,1135043461982617789),(1421,1053937981860438171),(1422,986403230916870298),(1423,1013428677844312214),(1424,132506252378321),(1425,134156726853683),(1426,1094477526070509718),(1427,15101264077),(1428,1094477526070542490),(1429,15101296841),(1430,139104060383445),(1431,1035943925054292115),(1432,123616834470152191827386402),(1433,1121530462131003561),(1434,16912490593),(1435,1139539913039519898),(1436,1558304301117038618),(1437,1121530462063894697),(1438,120410617782426),(1439,1094498968359362743),(1440,828762948898046099),(1441,123709823754385),(1442,4722929499351238246456),(1443,8633918497494601515146),(1444,13208413748962376736809),(1445,2629760),(1446,563003285842837578),(1447,8634067138824306376842),(1448,1099011915513651410),(1449,1053963273782313164),(1450,463043376614634570411462582354),(1451,1094478076094898330),(1452,93696068076206599713513494),(1453,8929206035155875668169),(1454,3473536),(1455,3022976),(1456,14020628948305098539068),(1457,123709622419609),(1458,8929061901822569136274),(1459,134702725243050),(1460,85772108693528),(1461,12765709902292852490266),(1462,111225898316026438285271081),(1463,1099011914909311159),(1464,13577380161132188934192),(1465,133604756594739),(1466,20771641885508748347590385332159676450),(1467,117269494144196338226946082),(1468,2744448),(1469,70373710807054),(1470,111225898334040836727963745),(1471,1121529911972421813),(1472,576519582350270493),(1473,1540287703315832914),(1474,1035946675981140168),(1475,1396217593001820182),(1476,896342341883292443312474710090),(1477,5132066197314388150353245138157755),(1478,1657386792527921249),(1479,61057026490673648194666635),(1480,8966176068551893532811),(1481,1080992019110232231),(1482,1139544862318100653),(1483,3408000),(1484,576493741612023834),(1485,3121280),(1486,576529479565672508),(1487,1540347076943732806),(1488,576517383058546710),(1489,940873120095320660024565923891),(1490,576522881220706392),(1491,1040432130579177622),(1492,264950604278852041718247383122),(1493,576529479028670524),(1494,576529479565672540),(1495,15101296729),(1496,1012672734756945604285477224482),(1497,4722911482203815600216),(1498,1950088878576943126),(1499,4722929492202868924445),(1500,14942272563556993163270),(1501,3514711),(1502,157231907782663),(1503,9187573055923462799573),(1504,8966176068551625236614),(1505,109413756493959),(1506,9335151511563212128465),(1507,183632468197446),(1508,576493191252230170),(1509,1121523865061089449),(1510,118761685926023),(1511,576510784042319914),(1512,75264635363109005894017224),(1513,2434178864865468816033824912195636),(1514,576522881959002192),(1515,1121520017039089872),(1516,623996742240588306150480822446),(1517,8486331036855090659496),(1518,1103484725191131290),(1519,1396163716999209010),(1520,76171514204273961841959128),(1521,1121523865061335251),(1522,9335151511563212128460),(1523,1139547611231781084),(1524,9187514500331140169928),(1525,121510599155912),(1526,1414180314733232170),(1527,2028456387322249135360833805762570),(1528,75264487744112721684529319),(1529,1062978718233084003),(1530,7674534665130284777607),(1531,1558314197728321565),(1532,1058469622188753101),(1533,9298276039463033012434),(1534,76171477315285565692346578),(1535,123709890822301),(1536,981904030141407383),(1537,73450729886136926427529384),(1538,262474119589653374185372729350),(1539,20771479616325677961960456857401491490),(1540,123708816728209),(1541,123709555286215),(1542,134156727500883),(1543,2028466291749516060051783729364998),(1544,950329897300754523),(1545,13577380161132188532753),(1546,4722911482202137485337),(1547,145657470096019569166547312004427082432546),(1548,4722929494952654897212),(1549,8929264583050610270409),(1550,1540347076943732758),(1551,4722884447410435317786),(1552,972895731106373785),(1553,828762948696940713),(1554,120960976576539),(1555,11585118260682304167978),(1556,1139544860908806301),(1557,1094493471136735379),(1558,1878051077896093722),(1559,183623811153947),(1560,1932092624492707862),(1561,1094495119531794579),(1562,247615514129584100224161562642),(1563,13318846477486608433158),(1564,1540279456911474713),(1565,34760602292582301121052759),(1566,14462706747891402465286),(1567,1085488471173906636),(1568,1094477525197996179),(1569,1094495670428213395),(1570,1089990971155439762),(1571,15200693644017212915800),(1572,1558314196654506013),(1573,1121523315305160857),(1574,12766651151866193903690),(1575,103366642786331),(1576,968389378673074311),(1577,626471110239484295984830455961),(1578,13466573562360965169186),(1579,9335169527061367455961),(1580,4722929499351238410332),(1581,931042135440921994812029796393),(1582,114852675792886373922201692),(1583,118761684885575),(1584,1121530463137489065),(1585,8929206035155875692742),(1586,972895730301067417),(1587,1139544311555596466),(1588,183624683593798),(1589,1080994218402029740),(1590,968389381894381703),(1591,100957481266341228285886534),(1592,33615965075103633936962293803352315611877976113218),(1593,118207567044679),(1594,1630361895557636173),(1595,1040450275608510665),(1596,940873120095347694268727517276),(1597,183632065593358),(1598,76473192009122789901680778),(1599,986391685037965469),(1600,1040450275608019079),(1601,8929066404872709161106),(1602,1396214294534086678),(1603,846779545692643467),(1604,1058449279075721355),(1605,63475173277808086433841299),(1606,8929215044004330766538),(1607,8929282601297611768013),(1608,73148646153823890047664332),(1609,132506252443860),(1610,136905572950073),(1611,1540294300318351379),(1612,136903762043084),(1613,106390195055573522593783888),(1614,9298280542513307295960),(1615,9298280542513911234761),(1616,12618090910408166268950),(1617,12618090910408166268998),(1618,574474002033400409435051335854),(1619,1139547610493149365),(1620,15101263953),(1621,1139539913106481325),(1622,8965964399367460831366),(1623,8929070911221921120426),(1624,16242270435),(1625,9298280542512233455817),(1626,1562782060006162458),(1627,986391685037899933),(1628,576524531696156754),(1629,4722888963655520280658),(1630,73148314112430563477078228),(1631,842273746773524627),(1632,75264561508572668794405066),(1633,1103514964445528253),(1634,139104932864208),(1635,1121523315305275561),(1636,7969822195092963901585),(1637,9335174027911947329752),(1638,623997044361407791259610415304),(1639,1139544312226742453),(1640,2974031),(1641,1062978719843696715),(1642,133605831155925),(1643,981904030141407378),(1644,1139544860908757171),(1645,120960977551507),(1646,1630361895557619754),(1647,1094478076094660755),(1648,990895282651816076),(1649,139102986313901),(1650,1121529913046163637),(1651,940873120095347690419899826265),(1652,103366643761299),(1653,11142342353119804006414),(1654,1139531665762648237),(1655,972895730300936330),(1656,15200693639618360901680),(1657,6899906535768877908119),(1658,73148055835491134084399250),(1659,98416425255046),(1660,8966135548799832473746),(1661,114852675792886373519163437),(1662,1035946125889290374),(1663,73146911988719982226849931),(1664,1630427866859126826),(1665,599232499111764944048062873734),(1666,6862837375892594237487),(1667,13651113095329265180727),(1668,1950085030084952102),(1669,11437499272096421175334),(1670,128107534688406),(1671,94902890714777104454901799),(1672,13060772240176380764199),(1673,1878064273109434418),(1674,13577744960948678787120),(1675,599229175598864247485581377675),(1676,1089992620221554834),(1677,8486511180284925698087),(1678,13651113095330943262770),(1679,9335174031210079281335),(1680,576486593645559822),(1681,8117553791813956362419),(1682,1540279456911474743),(1683,1008920677552586888),(1684,183623811153967),(1685,119856968769626),(1686,138548666663009),(1687,1121530463204548777),(1688,1135039056150757441),(1689,1504264404458881038),(1690,4722929468561154261034),(1691,837768498281513018),(1692,9335169527061367193780),(1693,213862662881379),(1694,98967590600768),(1695,824256600088977543),(1696,126458199072832),(1697,102816753819818),(1698,76473487157030168680571050),(1699,995415378779332754),(1700,1053962723422060682),(1701,9335151508261589835914),(1702,12618117938603604238418),(1703,833262149740863630),(1704,6752310054184538947718),(1705,134156727500975),(1706,968389380350853254),(1707,224308023312483),(1708,282281160255261575416230772770),(1709,1504261105521393734),(1710,1504261105521393678),(1711,8966153565944704819334),(1712,824256600088952967),(1713,1974499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35962bf8b270ad9 0x1f2a6b3c69b0de5 0x18ca6b4c3e107b6 0x1a146064d6b882a) (w 0xe4c1ca856c981b 0x1bcc6b586f48adb 0x13145e680fa9ad7 0x734043825a9adb)) (q (w 0x112c1cc4d6f84fa 0xf4c5c94d71888a 0x2fc25c9c6cd0d9e 0x2e4c357849d072a) (w 0xae42008a9a97e3 0x1b8c325823103d2 0x2a6e380864d0dca 0xfbc6b9c13b0a49))) (q (q (w 0x35de2de864c9aeb 0xdc0894d7984d2 0x12cc53284229af7 0x32de1b98cb69afb) (w 0x17826bfc5d70cc1 0x1bca2f0c6610c6e 0x15ea6c0c6a906da 0x29e459c4d839642)) (q (w 0x11341cc4d85972e 0x362609e85229b0f 0x120c63180070769 0x1c043038bd49b17) (w 0x36361ba86f497ab 0x9526c7c20f0be1 0x283c1774d918ec2 0x1da63b4871a9b27)))) (q (q (q (w 0x5226cac5d30731 0x1c244d94d9780ba 0x24f2542ca851312 0x1bea522cb35148a) (w 0x2d7259ac7a106ee 0x221a4f2c58913ca 0x23da6ccc93309b2 0xe8c2d44d9b88ba)) (q (w 0xe541cb84529b3b 0x36861ef89a69b3f 0x13126d1c8170c95 0xf245c24da58186) (w 0x2f40ee4da78982 0x1bea6d4c2f305da 0x36ae1cb85570c66 0xf26d6c3b5098d))) (q (q (w 0x3cc08b4daf87a2 0x2d8c51a4db18062 0xf243694db38726 0xe743fd4db58982) (w 0xf23fdc59b070e 0x20c0b9403d8796 0x28862a58a209b6f 0x4626dccafb0b05)) (q (w 0x13e418f8dbb819a 0x2bc62748af09b7b 0x330a600c4bb1801 0x111c4754cc38942) (w 0x2bb63808aec91d7 0x23b24e0c00f1381 0x1c0457248ed8dfe 0x358607c8d6095cb))))) (q (q (q (q (w 0x2d6a629c4e718a5 0x66c5584b5b879a 0x35e63838d789563 0x1fda6dac4ef1b69) (w 0x167c5e947f78716 0x2df63868b7c97a7 0x2eca3fdc3a30ff5 0x1bfc5a24bb38e0e)) (q (w 0x2e963868ba4968b 0x301a62dc70718b5 0x166c5ba4c078b3a 0x20ae2ce882a96eb) (w 0x330258ac59b1629 0x1bfc4704cc189ea 0x224002808a91c3 0x22e2b08c528113))) (q (q (w 0x2182629c7031935 0x1c1c63c48618e02 0x326e0058cfe98f3 0x27da67fc7051a69) (w 0x1c1c63849f78e02 0x34d611e863298e3 0x1ac655986b10cfd 0x1632628c02118a1)) (q (w 0x1c54e4dbf8fde 0xe8c4cf4dc183ba 0x371601082f29b87 0x1a0a6e3c1d71725) (w 0x1ddc1884dc98186 0x16f44d94dcb8e72 0x10d44bf4dcd933e 0x173640785cc9b9f)))) (q (q (q (w 0x203e4cd85bd135d 0x266e4cb85bd1349 0x366e2948d9b143d 0xd126e8c0bb0285) (w 0x2c6c1a24dd38176 0x2ec54e82ea9637 0x3d41774dd5800e 0x283e1538a0e9baf)) (q (w 0x2b9a6ecc6290ded 0x11743364ae78236 0x18a43558b949bb7 0x2e562a486f68d57) (w 0x2bb26eec55d15f5 0x7bc0c74ddf886e 0xb8c1a14c039806 0x3c0d14de184b6))) (q (q (w 0x27026f1c009001a 0x3c0ce4de58532 0x26b434389a89bcf 0x1e0e39e87829bd3) (w 0x50a6f5c40707e9 0x37b6674834700ba 0x9da6f7c5bd0d7d 0x11d45e642778eae)) (q (w 0x37c609e85248eaf 0x12e2610c4551841 0x1c545764df39776 0xdbc6f2471595ca) (w 0x180a6fac34b068e 0x9c1774cb19962 0xbba6fbc2a7031e 0x37e601381cf1bca)))))) (q (q (q (q (q (w 0x131426483c715e9 0x34e463586ac878f 0x31ae1658af59ad6 0x371228dc51b1bd9) (w 0xf343694dc58046 0xa643574ded879e 0x90469c4dfb854e 0x11745d44dfd95ea)) (q (w 0x37fe07b82ee9753 0x380637f8b9b11d9 0x30362888c0d0dcd 0x27ec4eb87d3108a) (w 0x38161d185aa9c07 0x381e36681210da5 0x301c5ba84d70d79 0xa4416e4e098dfe))) (q (q (w 0xc5c18d8de29c17 0x383e1b683449c1b 0x20825eecbdd16dd 0x2e5c4eb8a6d0f16) (w 0x1e3e3c783849c23 0x1faa709c5d10ce1 0x1fae007800d0012 0x67a70ac21b19d1)) (q (w 0x281270bc00f0012 0xa6c1764e1980ea 0x386e08e88ae8537 0x200e10788031409) (w 0x16246c788270cdd 0x94270ec291104f 0x1b32412c66f104a 0x83c3be4e1f8d36)))) (q (q (q (w 0x38862c489708efb 0x386a711c3df12d9 0x2b6416d4e1b825a 0xa442c481bf1b1e) (w 0xffc24587fc95b3 0x19bc1de81eb0b9e 0x169c2d585f50ce6 0x16241078ad904a2)) (q (w 0x1dc440389e314ae 0xa4416d876d156e 0x18e406d476d837e 0x3a406b888c8ee3) (w 0x2b6606a84c48ffb 0x34007800911a9 0x221406c890c9c4b 0x35c44a47fd8ffa))) (q (q (w 0x243ee490d837e 0x10923eec00d001e 0x1bf23b0c2530ec2 0x6fc4ce4d099a12) (w 0xf344da491b9236 0x1c045ae49b5878a 0x38a604184289c4f 0x3a416f4e2b8746)) (q (w 0x169c3428b229c5b 0x1c9457786bf1416 0xa3c1704b239396 0x79415d81a49c5f) (w 0xc5c07d4e318b3e 0x3ee0058005063e 0x38ce52286a91511 0x1592460c0831181))))) (q (q (q (q (w 0x38d60b2816100da 0x1c7a71bc17f1121 0x1174683407780ee 0xe8c1ef89969a0f) (w 0x251271cc427084a 0x265a71dc267136e 0x9545028915037e 0x269c2c789429c7b)) (q (w 0x163c69883849c7f 0x390e0fb82849c83 0x3916387870b1355 0xa12723c6071b1d) (w 0x392605180a103f2 0x1a02725c17f1129 0x18041134e4d854e 0x6c41934e4f8b2e))) (q (q (w 0x32d665a8512864f 0x394612382410145 0x1e72729c52902cd 0xd745d84e558a72) (w 0x214621c88509763 0x395e29d85390f3d 0x36a272ac53b1ca9 0x1a4c6ac4e598cc6)) (q (w 0x339c2bb4e5b8d0e 0xc1417e872299cf 0x193435b86e49cbb 0x397e03181608d6f) (w 0x1932730c1350689 0x17c2731c6bf0dbe 0x61c49c4e65900e 0x39a609487129ccf)))) (q (q (q (w 0x389a735c4ff0d9d 0x27fa736c6071cca 0x15646b84e6f82d6 0x39ce2c18e718afe) (w 0x22b473acc0916c6 0x60c0bc895f10d6 0x22360bf888d030e 0x11fa2fdc2750bf5)) (q (w 0x303223fc6831566 0x96a606ca6d14f2 0x35c42c14e77836a 0x39ee07287129cf3) (w 0x2d8a73ec0c901fd 0x122c34c4e7f8822 0x3a063a2871a8d33 0x1612196c6850659))) (q (q (w 0x3a0e27f86a71ae2 0x3a1664984f50afd 0x35c2743c49f02d1 0x3a262bf858109ee) (w 0x15aa745c69b0de9 0x1c1c6f74e8d8522 0x3a462ee86d49d1f 0x169c2d583bd0b9d)) (q (w 0x95c0b882e08b9f 0x39a60928e689d27 0xd640de81b70e36 0x2f241998c271d26) (w 0x1bf4395877514c2 0x39ee06f8e7a9d27 0x1b9a74ac4df0aed 0x83c56e4e978a5e))))))) (q (q (q (q (q (q (w 0x2ed65da86fc95bb 0x160a5c3c0d5170d 0x157457e4e9995fa 0x19ca74dc5810b06) (w 0x162c34cc66f0d32 0x1c6c39187411066 0x162c345866e9d3b 0x1da74fc7ed034a)) (q (w 0x81c128407780fa 0xab606282ac80fb 0x3a860d980770fd9 0xe12751c6a10de9) (w 0x17443374b4b9696 0x3a9622785808ba3 0x5ca753c08304ad 0x39fc62b49fd93fa))) (q (q (w 0x39fe2a485810afe 0x16e2754ca550afd 0x3032158c63b0562 0x32d2606c52f025a) (w 0x51c6064eab87be 0xf7c4294147825a 0x361e2238d86981b 0x168a756c20f0665)) (q (w 0x16247364eaf8d0a 0x2e4c1628bf09d63 0xb2c16386f297e3 0x3ad62c486729d67) (w 0x1d0c70f83d30429 0x3a2c1e987a0842b 0x1b3a75bc7431c3e 0x329c35485df07a6)))) (q (q (q (w 0x319e14e8c66994f 0x186262acc550c31 0x16f44f7461987fe 0x174c28086d29d73) (w 0x2b5c2fa4ebb863a 0x3afe2c48ebd972e 0x3b0616082c705d9 0x1c2c2de88dd1aed)) (q (w 0x2b561ef8ad491bb 0x3a6a761cafd0afd 0x3b1e2ac8ec59642 0x24e2764c3151b75) (w 0x117455e488d911a 0x321e1108c869d97 0x3542766c1391be9 0x37940078009001a))) (q (q (w 0x1c6439781329aa3 0xe1c1c584b88267 0xd9e3c183668e5f 0x2bbc3c1c3a31585) (w 0x3b3e04180da9587 0x1b3a768c4a11bf5 0x1c044c14ed39986 0x126c1e985049dab)) (q (w 0x168a282c6cf0d9a 0x20c12945a38a5e 0x2b0448188849daf 0x2b0457488889207) (w 0x2ba60068e169583 0x385e354831f0d9d 0x50a76cc69b152d 0x21ea76dc00f001a))))) (q (q (q (q (w 0xa0c4e0407180e2 0xc546a84edd8502 0xd0a6a8c2ef0632 0xc0c4314b1b9636) (w 0x9a45b84edf90f6 0x3b860ce82ec96e3 0x219a771c4351289 0x14bc50b4ee580ea)) (q (w 0x3ba604184269dcf 0x2de05b84a501a5 0x50a05cc4a50171 0x2552252c34719d2) (w 0x3bae1c5894f142e 0x257e4af87111271 0x17e26a8cde51aa1 0x36726c8c1bf1b22))) (q (q (w 0xa1c2b54eed836a 0x37661bb8dd89ddf 0x1af2778c20f1731 0xbca779c59f0b36) (w 0x94a77ac1b505ee 0x3a44874ef7865e 0x49c5574ef992ba 0x1b9c20186149df7)) (q (w 0x8741a346158dc6 0x3bfe03581669dfb 0x3c060068de51c1d 0x58a05cc0b90231) (w 0x1a9c3674f0380da 0x3bfe1bb8efe9e0b 0x3c1e1cc85d70da5 0x365e20d8ce11b2d)))) (q (q (q (w 0x3c262a780cf02c5 0x3b82785c0cd0221 0xdc44234ee18342 0x332618c8cc8908f) (w 0x3c360cb819504ad 0x3c3e31183771acd 0x3c4618a829d1bad 0x34225e9c3c117a5)) (q (w 0xa947304f13840a 0x4e409a88d49cc3 0x1dbe3b782e09e2b 0x45408883d50f41) (w 0x3c6603180a09e2f 0x59a78dcdfb0d9d 0x5e44584d979b2e 0x3c7e1d1861e9e3b))) (q (q (w 0x144274ac4311d29 0x1b3a117c513045e 0x3672790c31f0d3e 0x2b8c3694d9d837e) (w 0x3c8e3c1899895c7 0x3c9619085d50d99 0x3c9e1bb83751a6d 0x1f9a794c0cf0229)) (q (w 0x3cae0068009001e 0x3cb6148845d0ce5 0x25bc467894f14a1 0x263c4ab8a509e5f) (w 0x7cc4724a5191be 0xde4121816291cb 0xa446878d0a8487 0x19fc06285929a1f)))))) (q (q (q (q (q (w 0x19404f4f318cfa 0x1c7a032c10d09f2 0xc4a098c12f0262 0xa1c170431394de) (w 0x3cce22c8aae94df 0xa9c48f820f179d 0x5ec4544bcf850e 0x2fb61078bec9e6b)) (q (w 0x144279bc3dd0ff5 0x3ce622e8ca102d6 0xf9609583e50a29 0x2ba279dc1391195) (w 0x20c52f4f3d8472 0x2704007847e9e7f 0x3d0e0bd88ae9e83 0x24ac4978def1265))) (q (q (w 0x3d1e4e0847e9e8b 0x26b27a4c2cf0cfd 0x21da7a5c70d0e06 0x219443a887d13ee) (w 0x3416682892e93ef 0x27c203803708a1 0x16246c74f4d8146 0x22640c889449e9f)) (q (w 0x61c0c088889ea3 0x3d561ba8d3c9ea7 0x3d1e0078de31e8d 0x3c006800911a1) (w 0x251c1d489409eaf 0x3d6e0ba88be9eb3 0x9527aec07510d9 0x25d44368f5d04d6)))) (q (q (q (w 0x3b067608da89ebb 0x5840b384a301a1 0x3d864e08a749ebf 0x2c927b1ccd5152d) (w 0x153441f4f658042 0x4f42aa8d89068a 0x13240158cfc8a9b 0x4b44bd483f85e6)) (q (w 0x2d144d44f67926a 0x14927b4c9ab135a 0x245884c7b98f6 0x246f34f6b9382) (w 0x1a6c5c94de7801a 0x3dbe2de8a5c9edb 0x368a7b8c2c503b9 0x2ecc5d289d70dba))) (q (q (w 0x6926d1c4350b7a 0x47c4924f7384c2 0x7b46e54f75914e 0x2d060768b409eef) (w 0x16f421f826b0ca1 0x2f6c6e08da8887f 0x26846f48d1c9b83 0x4b47554d1d9352)) (q (w 0x2b462c48ad09d57 0x33aa7bcc6071759 0x2b944ba4ceb80ea 0x18bc2088e509ef7) (w 0x1a1c5d9462f8c62 0x3df623a8c509ca3 0x38ea05bc2d1016d 0x65471842d18496))))) (q (q (q (q (w 0x38ee1b98f269c63 0x374a2fdc70f0bf5 0xa645ee4dd3817a 0x2146380885097bb) (w 0x3a526bbc7071aed 0x1c1c21f4e958e12 0x1dee2ab877a887f 0x1aaa2e6c59b0b99)) (q (w 0x3046ea46ab8362 0x396e0cd8e5a9bab 0x2c5a62ac59d18a9 0x1c0c2d14b178332) (w 0x15361b9854c8b47 0x339a28dc51b068d 0x3bcc4184ce78e12 0x208638788209063))) (q (q (w 0x1dea74bc7031d2d 0xf34659477b8d42 0x396e2cf8e5a9967 0x28e25b8c70f16e1) (w 0x1c0c0a34a398e02 0x26ac68e8998828f 0x12541cb8b4e8e07 0x33d25a7cd490902)) (q (w 0x260267acc51004a 0x388c42f4d1d8c0e 0x15242bd485f92da 0x3dfe31d897e9e4f) (w 0x293e2c18a4f0a0d 0x248a7c0c3f31961 0x48c45f49239b32 0x3e0e26c89da9b33)))) (q (q (q (w 0x3e1652e8b451b99 0x3a1e2ac8e870afd 0x22e27c3c17d10b5 0x2d8c2c14f8982ea) (w 0x15142a38d711f17 0x5d47c345479d12 0x13dc6494b6996d2 0xe8c4b84f878afe)) (q (w 0x35627c6c4b71942 0x391c4258a110b32 0x10dc2fc4a118c0e 0x21ec4ce80711ab3) (w 0x1cbe397894c80e3 0x3e3e21b80751ab9 0x6827c8c63f01b5 0x3e144074f93854a))) (q (q (w 0x136444a4f8594ba 0x18f406d496392c6 0x3e5e54d86be9f2b 0x3e662c18daf0231) (w 0x22627b4cf851ed1 0x7bc6e04f859f12 0x1cc43e4da99b52 0x3e6e0918b389f13)) (q (w 0x2a6a7cec5291c01 0x11d428f4a9b980e 0x35c457d8b1e9f3f 0xf7c4014445888a) (w 0x2c7e63b83989007 0x72263bca0d17f5 0x1ce414a87470002 0x1f4c59c42958332)))))))) (q (q (q (q (q (q (q (w 0x2f6e6118bda8e73 0x260a611c5891e3d 0x3e864d5896709a6 0x17ca7d1c2a51bfd) (w 0x10d42fc4fa59c46 0x7ce0f98a9c9f4f 0x39464a58e51128d 0x25120f9c1f305e5)) (q (w 0x221a728c9411ca2 0x2d9a7d4c91f0322 0x283c358818f04b2 0x2d9e15385971aa6) (w 0x2e440818bdd0d61 0x2c3c5924bdd854e 0x1a1c2d14b0f854e 0x2a844118cbe9aa7))) (q (q (w 0x61c728482381da 0x13142248b10997f 0x24e4343844981ea 0x1e7a728c94b128e) (w 0x380446b89531762 0x16f46e685c90c22 0x1944327859b101e 0x132c728480f84d2)) (q (w 0x15d44074dcd89a6 0x36c26f84db0ae2 0x2adc6e689d7102e 0x11247d0480f972e) (w 0x2adc4078de91352 0x132c7a9856f172e 0x181c7cb4449997e 0x251c4a185bd0d0e)))) (q (q (q (w 0x24fc46489411296 0xae4603480f926e 0x136c0c3880e9b9b 0x275c4228837102e) (w 0x115465d480f8c7a 0x18f407a84c51342 0x26646f489a91f42 0x32fc2658449101e)) (q (w 0x22a2224cf530ade 0x232c0bd8bdd0272 0x283c770480f830e 0x208c4074cbb8346) (w 0x32fe7a9844916ce 0x35407a84b71119 0xbd40628b649bd3 0x25046d1894a9ca3))) (q (q (w 0x61c4a24f97830e 0x1c4a7cbcf971f43 0x14443b581c1025e 0x278c3e988511522) (w 0x10429789fb0e4e 0x232c49d85bd1c4e 0x23244a0894b123e 0x36c0c38937127e)) (q (w 0x115461584df09b6 0x131423a84c70736 0x132c269888d01ea 0x3d4c65f84491f2e) (w 0x24ec7738942825f 0x14bc57241c19296 0x18f40c381c090a3 0x131423a8455025e))))) (q (q (q (q (w 0x132c269888d01ea 0x4be7a984491f2e 0x8cc1ff81b914a1 0x1a4c37485a90b1e) (w 0x211457786b50d72 0x275c52985a30f16 0x137c26d80db169a 0x14bc49783551332)) (q (w 0x1ba42f385a48383 0x168c4228aef0d6a 0x26845a689d714a6 0xd5429781c10c7a) (w 0x26b44cc892f12ea 0x11d41cd812f128a 0x3d426284c708aa 0x3e5c26584d3111a))) (q (q (w 0x4be7a98cbf0892 0x7061a383711e01 0xdcc6438e611195 0x72c6a7818e8893) (w 0xdc40a080551db6 0x8844fc834b06da 0x87478045e7854e 0x14a45d241c18382)) (q (w 0x68403181670d73 0x22a41b98345054a 0x29462b78a0702f6 0x5ec45481351e75) (w 0x232c66481c0997f 0x134c49c882301ea 0x32fc5288a070996 0x2946097856f1ea6)))) (q (q (q (w 0x67a65fcf13068d 0x353e1a38345054a 0x29467d0818714a1 0x31c2730c7a11dfd) (w 0x20642634edb8a56 0xe7c1ef8edb01aa 0x109c699839b1a82 0x4b40418173086a)) (q (w 0x1f7c40b87290f62 0x247c49d89d713f6 0x1b5c49b893f1282 0x3ae240cc18701b6) (w 0x1647a6843504ba 0x22a42aa80630a4a 0x25047a98a0702f6 0x4bc0c388190ade))) (q (q (w 0x3d4539481994a2 0x134c270888d1112 0x3d540b244e18996 0xd401b87a11dfe) (w 0x1ac1bb816094e7 0x44418a8319001e 0x5ec45480c914e6 0x232c7a98a0701da)) (q (w 0x206640c812f0ade 0x3a76dc0c90221 0x1e8477f816506ea 0x2062773c035006e) (w 0x13144464819830e 0x1be2780c4cb09a6 0x392411f80370f42 0x10ac30280a30142)))))) (q (q (q (q (q (w 0x275c40b8eb91aee 0x9941308dca8df3 0x2ecc15d86850df2 0x232449f82d314ba) (w 0x10fc43381010b7a 0x250406d89d7102e 0x223461085108df3 0x1be426584d30ae2)) (q (w 0x5ec45489fb0fa6 0x5ec454813b1276 0x46c02780551ea6 0x3b6c01a8dd48df3) (w 0x308605d8f53028a 0x219a6e5c1371e69 0x205c17b843f1842 0x3c046e589d714ba))) (q (q (w 0x1be446580bb0186 0x61c06d89410b7a 0x3e8440c812f14a2 0xed450a80a2887f) (w 0x88c152834a8df3 0x29460c38f349033 0x112652881870891 0xb041618e5f14a1)) (q (w 0x61c5464c2183ba 0xbaa6e5c4d3096a 0x15542914dd59dda 0x12d46e584551cbf) (w 0x281c6108dd501aa 0x22342698a510ade 0x15dc63a8c709e27 0x20c433e84390b0e)))) (q (q (q (w 0x12d41d084550916 0x3bcc2de80d51bd2 0x10e6331868509a6 0x19f454b8cd71e51) (w 0x10e477682f28917 0x1f7c7a986d71e26 0x2eec4eb8837102e 0x26ec5cb8ad713f6)) (q (w 0xbdc2de8a5315de 0x22342698bb31ede 0x16a46398f6e9063 0x2d9417781b505ee) (w 0x294c57785bd1842 0x31c67308d3c96cb 0xe6c26384f1030e 0x281c0da81cb0b52))) (q (q (w 0x3d4c07a8a510ade 0x194412e86f898e7 0x3dbc2658575098e 0x3c4463982f305ee) (w 0x2bbc41880f516ca 0x16f44eb8a53102e 0x18c0428f530892 0x11262b78a0714a2)) (q (w 0x112437cc1871281 0x20c60c388ca8893 0xdcc6a744498892 0xbdc7738eda96cb) (w 0x32444684d31ede 0x2d0463982f29bd3 0x39425a0cf5301da 0x31cc2658f011856))))) (q (q (q (q (w 0x2d0417b83151ede 0x16f45298aef1bd2 0x3b4528856f140e 0x29445b286f91ea6) (w 0x10fc09784490016 0x2d0609c8a508893 0x1b5c06a84391b95 0x20dc40b87df1ea6)) (q (w 0x2b5c4fd8bbb13ae 0x294c57789bb172e 0x22342698bb30b7a 0xb0c78b81688873) (w 0x2c6ea81dd0582 0x7764468a511ea6 0x77417986db0915 0x2ecc17b86850872))) (q (q (w 0x2c44684d31ede 0x2bbc2de8a511ea6 0x273449d41dd94a6 0x11540c382c39286) (w 0x16a41cd84c90c7a 0x3d417b82f3036a 0x39dc2d444399ea6 0x131c328839b04ba)) (q (w 0x10e47b784cb0aea 0x1f4c57781dd01ea 0x275c4fd8a53102e 0x4ec37c8f530b7a) (w 0x15402d8b4114a2 0x3dba0eec11b009e 0x30c78086f913d2 0x77441880c10176)))) (q (q (q (w 0x4be21f812f0892 0x3e820eec0370141 0xaa4441412f825e 0x4bc0c389488873) (w 0xe542498dac825f 0x66c339443f8906 0x117475a44498332 0x10fe21f8cfc8917)) (q (w 0x33f22d4cbcf1285 0x10241f946db965e 0x220e1868b0487e7 0x345a4e6c0f5087d) (w 0x353a4f4c05f0016 0x27a41a348ff91fe 0x2b444a149e99a9e 0x2c160d08c7c95a3))) (q (q (w 0x251a162c2c519b1 0x32ea568c94115a2 0xe41eb4b4197ba 0x3d3c4a340398bb6) (w 0x176e4a18941123e 0x33f25b2c0c11b91 0x126c5c24bcf8186 0x61c7ac893a97bb)) (q (w 0x34f2639ce6709a6 0x27347a94cd9830e 0x24ec6a9894a939b 0x38d40c3834d128e) (w 0x353e528856f140e 0xc5418c84f118e1 0x3d45398edb0226 0x1f346a781870192))))))) (q (q (q (q (q (q (w 0x294463989cd0192 0x29ce2b78f53140e 0x31cc07a8bcf1399 0x203a4e6ca731ea6) (w 0x3d4c15388231456 0xd34729480f94a2 0x83c22a8b990a22 0x40c2d489430d06)) (q (w 0x18d40968b9714f2 0x61c031891f1276 0x15bc503812f1062 0x3534446482394a2) (w 0x324063845508f2 0x296c41182a901da 0x294437c880f14a6 0x203e4e680db1ea6))) (q (q (w 0x16a434184550585 0x4bc31a893b0206 0x2e5c53c811b030e 0x16a64e6880f01b6) (w 0x36241a68f9d1451 0x203e194848113d2 0x2744411c3eb1145 0x8746fa49cd89e2)) (q (w 0xa644e68cc91ed6 0x251c40780f51622 0x20c40c380631e12 0x29447a9856f140e) (w 0x395c1ab8e00901f 0x1af40f685c30622 0x275c41b8687168a 0xc4472f894a8623)))) (q (q (q (w 0x39c38b87210eee 0x134c6a084b7192e 0x24dc020888d0902 0x294c52d88c9127e) (w 0x2c42188c91f128e 0x404169831101ea 0x3d4c0318f090df2 0x20c44078c2114a2)) (q (w 0x61c2b785a9140e 0x155431a8ad08623 0xbdc0f98eda8b87 0x2b5c2e1894b168a) (w 0x13845298b97154e 0x29447a980ed128e 0x61c09785a90622 0x15541f78bfc83e7))) (q (q (w 0x17fa188c5230a4e 0x115423a888d09a6 0x3d4c0318f090622 0x1be4528856f140e) (w 0xaa40768c8a8623 0x7cc188883108f6 0x7ce2d48a511ea6 0x7cc09d81371061)) (q (w 0x33720f9c5a914a2 0x24ec4a183118b12 0x18e40f9447b928e 0x118479941f3825e) (w 0x28fc1aa814689c3 0x170e5078df68b53 0x33d2015c02b098d 0x188455145ff800e))))) (q (q (q (q (w 0x8841a547778726 0x273634e8bd0901f 0x28a615484790d05 0x345a539c2a518f9) (w 0x114a568c00b0282 0x5042924b119966 0xf241da4bcf87d6 0x3086134825497fb)) (q (w 0x315a638c2690c99 0x31ce2758afb0822 0x31f61cb847116a5 0x304a645c3ad0985) (w 0xc8c33f4c1384ea 0x24ba191c6cf03fe 0x2fa264bc8650bf6 0x2efe2758bbf08da))) (q (q (w 0x30125f4c3c50981 0x6244534c05871a 0x2b044844cb3910e 0x1c1c37f89ac9583) (w 0x269c59c897a99eb 0x35366cc897a9a2f 0x25ca6a7c40907e1 0x842634d539ef6)) (q (w 0x1c044d54d99804a 0x5e442d4dad8dfe 0x4b42884dc98306 0x37560968d849b97) (w 0x37a62ac8b210b05 0x2bb271aca131b95 0x3cfc4cb49ed93da 0x61c4a14e51922a)))) (q (q (q (w 0x24ea733c9811cc3 0x38dc49e4e77830e 0x214c5258ae49c6f 0x25b44c08e2306aa) (w 0x372a525c93d1306 0x5e44574eb588aa 0x22a40ba88889dcf 0x3c060bc88b69ddb)) (q (w 0x32d2788c17f10fd 0x2eda789c12306b6 0x36b44ba88af0c0e 0x2ce41978ae4976f) (w 0x201c3e988450be6 0x1c0471389fb13ae 0x225a78bc3df0c0e 0x354a794c9430322))) (q (q (w 0x25d43f0893b06aa 0x251421a82f08fc3 0x1f8473383df030e 0x30344ba42f18ade) (w 0x30367778e028fc3 0x380e2c1844f10d9 0x1dc4755c20f1d55 0x22f437f8b969ddf)) (q (w 0x2ce41078a791e26 0x3032789c12d07be 0x22dc4d2835b0dfe 0x3592789c12d1e26) (w 0x15b47898bbf977e 0x3c4e31c80db0a52 0x3c4c45781771c05 0x269c5458eee9c07)))))) (q (q (q (q (q (w 0x380c4bd894b0a52 0x1592701cde90c6a 0x2d32777c393072a 0xd546064f1388aa) (w 0x4b46064f33825a 0x348279dc5291e6b 0x37544a14d21837e 0x36c7558e669e9b)) (q (w 0x380c29483550c72 0x380c52285291e9a 0x3d3673b896c9d57 0x2e12755ce031d56) (w 0x2e5c53c8dcb08aa 0x380c31d8eef0a52 0x3d347018eab148a 0x161c63b4eab9c06))) (q (q (w 0x3d3e6c2898098ef 0x345a7aac4551c69 0x17645e54d179426 0x26240c3894a9797) (w 0x380e7558e031eb3 0x303459c83551285 0x22da755cb9714f2 0x3aaa7b5c8b91e2e)) (q (w 0x3dee2948eab825a 0x30361ad81231819 0x114c1e28eb50981 0x15642ae85831ae2) (w 0x2e5c53c8c0d1ed6 0x3dae7018dad0a52 0x85a3f0cf170fc1 0x1d545e481730106)))) (q (q (q (w 0x1fdc3cf80b3015a 0x136c1f083db06b2 0x4b44298dcb028e 0x26844d28ba51d2a) (w 0x3bac3f08981131a 0x1ccc3958a79145e 0x12a437e8b9713f6 0x14a47b58dad0cc6)) (q (w 0xf7425f40ad9c06 0x9cc2de8f2f1cb6 0x21b41ac8bd51472 0xedc2258d530856) (w 0x29b434986910b06 0x2e5c7bc8bff15ae 0x25d46d68529176e 0x2f520a3c97312f2))) (q (q (w 0x10d45d28f790d6a 0x51c139c96d042f 0x2b44ba897912e6 0x2b67018dad0a52) (w 0x36b42948f331289 0x3ccc45441479c06 0x380c6d68529181a 0x2fec1cd87948eab)) (q (w 0x372c4a084550982 0x156479d83550c76 0x2b429481470eaa 0x294c5778b9714f2) (w 0x160a0a3ce031b5a 0x3ccc4a447558896 0x380c6d68529028e 0x301c36f8c5a828f))))) (q (q (q (q (w 0x2e9474a8b8d09b6 0x250449e85bd086a 0xd5c4648937128a 0x205c41b8f3506aa) (w 0x36b44fd89d7145e 0x25242d48b968f2b 0x51c31d8795130e 0x2b47018dad0a52)) (q (w 0xc140dd82de828f 0x1e941cf8c6e8377 0x1a4c31d81a512e2 0x1b9c1c784330c26) (w 0x1ec442088210dd2 0x2e5c4fd879114da 0x253c2f285290dfa 0x36b41aa88cf12de))) (q (q (w 0x35923cac97912ea 0x15b43d2cb85092a 0x19441358f948fc3 0x160c225842b10da) (w 0x25c42de87e117fe 0x275c40b89790c76 0x1afa3f0ce0312ea 0x20ac60386e70572)) (q (w 0x1d042c685a703c6 0x3a5432884db0ed6 0x25b421a8da3171a 0x20dc57788610fc2) (w 0x294c5368a2f102e 0x14a45cb89fb13ae 0x25bc4a785e50cc6 0x18ec4b885bd119e)))) (q (q (q (w 0x380c4ba8dad015a 0x1b2a056c14712f2 0x51e2ac855d1b2a 0x2d823f0c63b1ef5) (w 0x15b44548b0906aa 0xf1474d47f78a52 0x2ffc6e584550982 0x29e42948c0d0fee)) (q (w 0x3ad23fbcb9714da 0x1fdc7778b850a52 0x380c3f08b9714f2 0x2f442b47e1815a) (w 0x210618e8dd68fef 0x2d8638087051289 0x1b2a3f0ce030fc2 0x16b62508a0d0b5a))) (q (q (w 0xeac6f686751949 0x16b46b24bb78ba6 0x2edc2c145ad815a 0x15745ff8147163e) (w 0x2b431f85ad0ab2 0x1b2c2d7867c8b5b 0x2ede24a84a10982 0x16b63f085ad1e99)) (q (w 0x14a42b68eaf1611 0xd5470189750e02 0x2b43f085ad1276 0x1a143c68e408b5b) (w 0x21b436582f704ea 0x160c6b883cf1bda 0x14a42d6855917fe 0x380c4ba8701015a))))))))) (q (q (q (q (q (q (q (q (w 0x2b63f0893b06aa 0x3d322d6cd9917e9 0x345a056c7e1015a 0x1c3c294863b1a9a) (w 0x1e3670180ad135a 0x1f8650b863b134d 0x31be369863f1949 0x157458f84550fc1)) (q (w 0x25ec294878d0ab2 0x380c05689ad0e1e 0x345e0c389888f1b 0x1e36056894b0f1a) (w 0x22fc5c284550f51 0x1c3c4bd85290ada 0x1e3470189ad1296 0x60c43e478d815a))) (q (q (w 0x1e342ac85831ae2 0x252c68b80ad1296 0x37544d340ad815a 0x353667a89b28f1b) (w 0x223c49d8189115d 0x29ec60688a89bab 0x39060bc8f109c07 0x13ac53d8f331c05)) (q (w 0x2b427685291baa 0x292a6eac0ad1bba 0x132c294863705e2 0x2b46ea863b148a) (w 0x292e0c3898685e3 0x34744c14e039292 0x3d345228eaa9a3b 0x3ad6799893c9d57)))) (q (q (q (w 0x368c5cb85a91289 0x380c31a8eb50df2 0x16a62658529148a 0x16a449d86350f29) (w 0x375405685291d56 0x6444b642f185e2 0x3d422d4c88f1276 0x13cc71b4795974a)) (q (w 0x375417884f31ea6 0xd405342f1815a 0x181c56a45e18bc2 0x3aae1ef84be9bab) (w 0x22fa75ac7951c6d 0x3d6c44f4f118312 0xbc405684ed1bba 0x40c6088bfa9e5f))) (q (q (w 0x18d44d64c11934e 0x1e344bd4f33974a 0x132c2948a851e66 0x2b479782f11312) (w 0x1e342798d2c8f1b 0x2b41788f2f1312 0x285c47b88b6815b 0x21b2178cb9714f2)) (q (w 0x24ec457818b8316 0xf14260845505e2 0x1e3651a8a5485e3 0x14a43aa82f10b05) (w 0xbc6056855f14aa 0x34b64bc870b1275 0x2a065408e451289 0x2a02722c3ad1405))))) (q (q (q (q (w 0x2b452a82f1146a 0x3ca6794898085e3 0x3cbe4c08f9b1161 0x83c09183531969) (w 0x3cce4c088b11c46 0x3c765288f1d1279 0x388c4294f3585e2 0x2f43414f3b9302)) (q (w 0x3d405ec4c519f2 0x2c7a7a8c455098a 0x158c54485291eaa 0x3d447a94f6b8ac2) (w 0x2e5c53c8f3b1b96 0x14a47b581030652 0x3cd41788a89015a 0x3cea178c2f11e9a))) (q (q (w 0x3bc0894f359426 0xe4c5494f3b8192 0x1e6607c87989527 0x29543d4c7a91161) (w 0x3d462948b8508aa 0x160c1e28f550981 0x14a431d8f511526 0x2f27a8c2f1015a)) (q (w 0x130407a839b0f86 0x5fc22a8891098a 0x18d44c189c71b96 0x27ec52987d315de) (w 0x157c49e863b12fe 0x2b419485291ea2 0x18d454047c385e2 0x22bc6b8818a9ea3)))) (q (q (q (w 0x25b42ab855f0b06 0xbc47a887c31276 0x1ebc328418b815a 0x2e942de84db171a) (w 0x22e445a8e95086a 0x23dc45e88b31156 0x27ec3ef88170fa6 0x159c1fc8f4313ae)) (q (w 0x2a4c5c28455092a 0x1b5c29486350c76 0x2b41788f510bca 0xe122b3c18b0ade) (w 0x21441847af84d2 0x8cc1ed89f28f87 0x136c5c6865110a6 0x2e942de88170fa6))) (q (q (w 0x25144eb89fb086a 0x61c49f89371292 0x179436b85290df2 0x1e8431d83b71ea2) (w 0xbc40c585670c6a 0x62e0c58e77015a 0x2954178c3cf1989 0x3c742b3c69b0d96)) (q (w 0x215a4f9c0ad0316 0x40c6d3867f08f2 0x27cc3d085d31a1a 0x1a6c36587430652) (w 0x1f9242bc0ad0316 0x18ec34d85671526 0x1c3438889448fcb 0x260c3878e3493e7)))))) (q (q (q (q (q (w 0x378a549c96d127a 0xc7c18e85171e1e 0x1e842eb8a931ea6 0x369c22a87e50abe) (w 0x1d0c29488570c76 0x62c34d86cb03fe 0x2c7c081418b815a 0x215e7a1896c8fcb)) (q (w 0x295205ec7e50179 0x3ccc49e47e589d2 0x62c3f28f1c9527 0x83c6804e35815a) (w 0x115434280db0cfa 0x285c4ed8ad70c72 0xc344c08e23172e 0x261c49e89d11122))) (q (q (w 0x158c0c584cb0a52 0x2b471a855f1512 0x158c4e88f529a03 0x38d40c580ad1a02) (w 0x16a64e885a89a03 0x157c2b186351a02 0x34060c580ad1c6a 0x2e5c3f28a791e5d)) (q (w 0x3cbe056818b0a52 0x3cbc28ccba50a31 0x340454084cb0a52 0x2dcc2b54f2f8316) (w 0x48c1a984551766 0x22c44c187a912fe 0x14645408987127a 0x132c2948f2f0c76)))) (q (q (q (w 0x62c05687e51a02 0x62c05687e510ae 0x1ea62948f348a33 0x1ea431d8f6f12fd) (w 0x260c4e88891061a 0x62c2658987127a 0x158c2af8d011502 0x1e523d4c0ad0a32)) (q (w 0x14a43d489d10996 0x14642b18d010316 0x157c2b185a9015a 0x14660c580ad0a32) (w 0x146427787a11c69 0x252a056c0ad0316 0x62e53d89b30e16 0x14665b782a717b1))) (q (q (w 0x16a64a18b811151 0x20423cacd650ad1 0x1e562b68795092a 0x1e542768e410b51) (w 0x1e560c585690a52 0x252c4a28c191285 0x390477647a98316 0x2b5c3428b889023)) (q (w 0xf7c5cb8f79142e 0x22fc45b88b910af 0x14a40c585a902f2 0xac58747958f2a) (w 0x18ec3d2402b964a 0x1e563ca856d0ad2 0x1e9645f81791295 0x15a440884ed0f29))))) (q (q (q (q (w 0x29ee5cd8d528f2b 0x2dce45781791275 0x36b46a647958f2a 0x10dc1358cf09713) (w 0x25d47ae886d0eb2 0x2e6e0ba888e8eb3 0x219c1ef80750851 0x1c1449d4bd99286)) (q (w 0x312445b4c1992f6 0x2efa678c50f07be 0x1e542b484eb0ada 0x34060bb8866977f) (w 0x27326a6cb61172d 0x2eb24e6c4eb176e 0x35925dbc6070e02 0x13ac2b68bbf139a))) (q (q (w 0x34822b6c5690f2a 0x6fc43147958106 0x348448449cd90e6 0x27025dfc0831282) (w 0x32b271ac2a10436 0x61c4934cad990e 0xd12776c91f1c83 0x2d1a71ac3471c6a)) (q (w 0x1ac1134f2f9412 0x3e45924f3380c6 0x4d40cf4f3583b2 0x3d0e4fc8b5700b6) (w 0x399a7a8ca171301 0x285c4964f55942e 0x2ffc6ee8a349ebb 0x11547aa8f6b8ada)))) (q (q (q (w 0x2834294818b17f6 0x39027bdc6370206 0x15b4056891f1d8a 0x3dec31b8103141a) (w 0x3b162758de89c83 0x1c9418082870125 0x11545298b850d06 0x24f44bf89111ea2)) (q (w 0x11547aa4f978206 0x3e5c7a984f3170a 0x291477786390a52 0x18dc2b68f7b1d8a) (w 0x1e5e60087969eab 0x5641b7800d168d 0x2f2c01580f91e86 0x3d541538b3f0f2e))) (q (q (w 0x3dec31c8e4119ca 0x1e5e31b81030ada 0xa5c2e282350ed1 0xacc35f8bad0dce) (w 0x2ac33f86b10d0a 0x1c9450582df050e 0xc0c0df8a6d106e 0x243c5cb89d714a6)) (q (w 0x25e431c88f50a32 0x25bc50686630a52 0x24ec492897b119e 0x3d3214bcc1912e2) (w 0x40c3cb82971d8a 0xa5e2b680ad0c6e 0x396a159c4ed0b05 0x211475586e316da))))))) (q (q (q (q (q (q (w 0x1f4451d8727100e 0xf7c396850f06be 0x377458f45c58c0e 0x2df2396c5590aba) (w 0x28bc40b884519ce 0x10d430388091002 0x1da463b8eaa8ed3 0x171422a872d124e)) (q (w 0x24d448f892f1266 0x62c2d08529125a 0x14444e488208b8b 0x275c53c8a6d0f16) (w 0x26944a189a1172e 0x285c4aa88db131a 0x19ec5ff83b70fc2 0x1cb422a818b0a52))) (q (q (w 0x1ea4481878e8e5b 0xcec030811900de 0x32fc1a6815f02ba 0x4e40ed81af0d62) (w 0x32940da8cef004e 0xf3c1e882d10b72 0x62c29485831ae2 0x1cb42ac863f01b6)) (q (w 0x37745ff83ab098e 0x2dbc3c08f4282bf 0x57e396815f1e6a 0x281a0edc1350345) (w 0x215c4c1472d9c92 0x25123b4c9891302 0x62c4a5894310ae 0x14a43b481870f1f)))) (q (q (q (w 0x353c2e2815f0316 0x57e056856d052e 0x2ffc2e983ab18dd 0x13ac0a38b1f0cea) (w 0x2bb20a3c5590aba 0x10d440088170702 0x1da65548ae48b8b 0x26244c089831d56)) (q (w 0xc8401a81188f2f 0x4d40cf83428fc3 0x321c65689c99412 0x10d42e287149417) (w 0x249c06d8eab04d2 0x24b449a891f125e 0x68c09c8f5e8b8b 0x1c5409a8cde8e2b))) (q (q (w 0x76e09c81da8e2b 0x105c2798b7f0e29 0x28450347159932 0x3144264801d803a) (w 0x26fc20b87150762 0x161c2e285b51932 0x15b40af81470c7e 0x16d629480ad052e)) (q (w 0x7238ac1db0689 0x262200ecc811b32 0x17bc7a98a3b9a3a 0x1f444038f2907be) (w 0x13cc1a2811b0a22 0x103c20b8715003a 0x115424a867b0aca 0x18fc2c385c50b6a))))) (q (q (q (q (w 0xa5c2b6815f028e 0x38da2dac529015a 0x3d4c3cb47159ea6 0x2aa629485870f2f) (w 0xc8408c8035140d 0x7441764aa99552 0x1e5a5b6c2a71c1a 0x5741a68aa909e6)) (q (w 0x16d41b7836b1bc6 0x15b40a385870b8a 0x57c29480ad052e 0x13cc51e45b58c7e) (w 0x10d457688171f52 0x249c06d83df04d2 0x24b449a891f125e 0x1e5e79a8f428b8b))) (q (q (w 0xc8a4e4c1391391 0x312c51ecd6d0cf2 0xd1c504821d15d2 0x33944e48cdf068a) (w 0x7429481470b8a 0x1e5c0a38417081e 0x7629481470b8a 0x18451e87e10111)) (q (w 0x1cb2044c00b0696 0x3cbc006808900ae 0x32044c36f19ca 0x33940448f2f198e) (w 0x17542dc408986de 0x141d8800919de 0x5640ae836f0112 0x339420b840f003a)))) (q (q (q (w 0x7629481470b8a 0x132c0a385291d69 0x28342b2801d09e6 0x57c0a3863f0b6a) (w 0xa5c6a7856d015a 0x2260bf888e803b 0x23d41348ca91471 0x24ec4bd8ddd0c7e)) (q (w 0x25e20aec97512e6 0x14a40ae896d042e 0x30644ba897312f6 0x5740a38f4c82bb) (w 0x7614b856d003a 0x5765c485291eb9 0x2ee41af835d0fc5 0xedc28888211cc6))) (q (q (w 0x205c41b85bd0606 0x2ffc53c8a6d0f16 0x26944cb89151342 0x304477588db131a) (w 0x285c3c78b9713ae 0x14a450580130b86 0x2fec22a815d1712 0xa5c00e8103141a)) (q (w 0x2682009c0ad0ada 0x1b9c46d89a51056 0x285c1db81e10dd2 0x3bac5ff89c114da) (w 0xdbc3588b971822 0x2e24294834d06d6 0x40c5068bfb08aa 0x394413489a082bf)))))) (q (q (q (q (q (w 0x146406d8a170f1e 0x57c5c485290026 0x28345fd845502ba 0x2b414b801d0206) (w 0x21c5fa40138ada 0x3d4c7a8415f940e 0x61c7a8415f82be 0x57c505834d0f52)) (q (w 0x11540ae8b890a52 0x2b42b6829717f6 0x4c2b28417081e 0x190400e8103141a) (w 0x2ec2009c297003a 0x3546a9879f0376 0x29b43928691085e 0x2eb45ea890f098e))) (q (q (w 0x170c1d68b9714a6 0x25bc4a78b891416 0x25cc4bd8607119e 0xedc4bc89750b7a) (w 0x14a41a68a7a82bb 0x9a452f890e82bf 0x57447a85190106 0x37745ff893b02be)) (q (w 0x2e240818a0d0a52 0x9cc4b8897512f6 0x24944b9897512f2 0x14a45c4801312f6) (w 0x7414b856d015a 0x24b429488568027 0x57649a892f0e02 0x46c2888a791a99)))) (q (q (q (w 0x11541918679068a 0x282c1d68bcd1406 0x3abc365415f8206 0x57c1a68e9b079e) (w 0x13ac5ff855d0a52 0x36d41438b8682bf 0x11543928683098a 0x269c48e8a1714a6)) (q (w 0x2ffc081852902be 0x317c214415f89d6 0x190210bc3df142e 0x4c056815d02be) (w 0x57e2b68297003a 0x9ce5b08d311295 0x2ca42aec221033d 0x28a47a1864102b2))) (q (q (w 0x57a2dac1030f32 0x13ac5ff85b504e6 0x74056801302ba 0x2c220aec56d052e) (w 0x260a0afcb850cf2 0x399c42b85b59f42 0xa5c0ae82731eb2 0x1a142fb415d8a52)) (q (w 0x14a42758bff1ef2 0xa5c4ba870112e6 0x15b4009815d12f6 0x29b42df848e8b8b) (w 0x253c5cb8ba517aa 0x10d4303870112de 0x17142b2896d07f2 0x1acc50686630a52))))) (q (q (q (q (w 0xa5c4ba897312f6 0x40c009815d12e2 0x21843cf4013803a 0x1b7c2de8d771662) (w 0x3d1449582bd0d22 0x205c41b863b1042 0x2e5c4eb8a6d0f16 0x24a446289070606)) (q (w 0x24d449986ff1242 0x18f4009401d925e 0x14a431a801c82bb 0x765ff83b7123e) (w 0x1d3a14bc63b0025 0xd7c1ae82190372 0x295c410825304aa 0x2d740418a6d0f16))) (q (q (w 0xa5c4958b9713ae 0x10451a892f04d2 0x743cc8c2b118e 0x14a46ee8bff076e) (w 0x231400985e50ada 0x24cc37f89211252 0x2b448f80db126a 0x2b4776401d82ba)) (q (w 0x260a00ec01d052f 0x39d444c435d830e 0x297c06b82d106bf 0xc0c0df808305be) (w 0x21ca06bc999122e 0x35c475c848f8306 0x35c13485830856 0x35e5c48a530e4a)))) (q (q (q (w 0x246c2dfc0831841 0x2d7452b80d71356 0xc0c59140d79712 0x37742ac80d68b8b) (w 0x11545dc851081af 0xe9c2c684c10fda 0x6fc54885a70736 0x25044a489090b7a)) (q (w 0x35c4648937128a 0x2e5c5298a7915de 0x2e242f286630a52 0x3dac31d80db1bba) (w 0x35e2b6801302ba 0x30ac3cc81db1681 0x18ec28c8ddd17fe 0x4c2b6855901ae))) (q (q (w 0x2f7206bc15d003a 0x18d400945f7892a 0x27fc48682da8e5b 0x22123a7ca530e4a) (w 0x240c3a789110322 0x24245608abe8e9f 0x294c392874f1282 0xdac30086b08e9f)) (q (w 0x2fea3c7c3450696 0x14441a184550c02 0x14a43c7811b02b2 0x39bc17b8db08f2f) (w 0x180c10f8bc115d2 0x2e1422a867b0a22 0xa1c5cb8a790a52 0x1be44bf47a98542)))))))) (q (q (q (q (q (q (q (w 0x26aa3f1c0930fc3 0x1f8c1808303174a 0x294c39287a90996 0x14a406d82870e9e) (w 0x1ea60c389108e9f 0x2e5c53c874f0f2d 0x1d3e2fb8a850f52 0x6fc1028bf30b4d)) (q (w 0x25244848bbf0b7a 0x2bbc3a789451282 0x102406d8a8514a6 0x15b42fb8565082a) (w 0x4c31d8eef003a 0x1cb60ae80d70e5a 0x1e3c300815913f1 0x3bbc2b685f70a32))) (q (q (w 0x146615380130c76 0x180624a84a11c99 0x57406b85190e59 0x9a479f401d803a) (w 0x18f406d8a35125e 0x241c275891f0e0a 0x4c05689351256 0x35e2b68bff028e)) (q (w 0x29e41298ae70a21 0x19e437e8b9714c2 0x20c36584c108aa 0x35c41e783c505a2) (w 0x2ffc2ac85291d36 0x28d413980db09d6 0x35c0ae84eb17fe 0x219206bc56d003a)))) (q (q (q (w 0x247c74d8d710306 0x2b400e856d0ab2 0x2ca45c8819e828f 0x1e640a38f4302b2) (w 0x13ac5ff80d71856 0x35e00e80130ada 0x2d547ac4147852e 0x2c240af84550d0a)) (q (w 0x245a0afca45170a 0x3ad214bc999037e 0x14a40af84cb09e6 0x18ec0a3801d0c6a) (w 0x7600980d71dde 0x35e4cc8795122d 0x51e7a58ed51311 0x1d620afc2691dad))) (q (q (w 0x37a44ba85bd0eaa 0x18ec47a8971037e 0x15b46ee8bff02ba 0x243c4bd86ff0026) (w 0x747a6415d803a 0x57600e897902ba 0x35c41e7c18310d9 0x5742b685591d36)) (q (w 0x747a6801d1276 0x29245c888d082bb 0x37745ff8c2b0f32 0x21046954679924a) (w 0x18f44b682a70a32 0x24940ae856d0cf2 0x4e00e8013015a 0x159c499870b142d))))) (q (q (q (q (w 0x24b44928529123e 0x156c2ab80bd08aa 0x1d5464b40bd8fca 0x24bc2de85c51036) (w 0x18ec49581bf0c6a 0x24cc385863d01b6 0x29543a4891f120e 0x2b400980bd0fca)) (q (w 0x85a05ec0ad1dda 0x24ea0aecb5d1462 0x1f943c642178b52 0x1c2c5c045198026) (w 0x3c0450b8ee68adb 0x2c7c22a8a81042e 0x155c2ad85290fca 0x242210bc0130a32))) (q (q (w 0x354642467982f2 0x1bf41e386830eea 0x1cb62948a1708aa 0x1d2608183031e02) (w 0x1d3e45e8b811349 0x2a043a787490b51 0x14642ad8b730a52 0x245210bc013042e)) (q (w 0x85c48788a51702 0x3c7428c8a810a52 0x14662de85c4842f 0xb4421b80750ec5) (w 0x37222d4c94510ce 0x155c3f285831ae2 0x6fc2d445c58026 0x16f42c18d711212)))) (q (q (q (w 0x25044a489450fca 0x2a042ab80db0b8a 0x85c31e863b0c6a 0x260210bcf1d0026) (w 0x38da2d4c96d0e5a 0x285c22a8b1f09e2 0x61c294896d1302 0x1e8454485610ac6)) (q (w 0x171600982170abe 0x171408181870b51 0x1ea41818a890ac6 0x4c10b855f1496) (w 0x20c28c8a1c8b53 0x25fc4c181bf04d2 0x18f406d863b030e 0x292c3d485a90c6a))) (q (q (w 0x4c10b855f1512 0x57464489428a33 0x3cec06d88cb0106 0x13c472280371416) (w 0x24f43d08a071ea6 0x158c29485191276 0x157c54480bd06e6 0x159a0aec013042e)) (q (w 0x4c0ae8f1d09d6 0x14666f18f60842f 0x41c0d0813902c1 0xc8c1558d0d1c8a) (w 0x35ac081824714ea 0x1b2c2e985d71d6e 0x41e34d83731932 0x188c2fe8d431bc5)))))) (q (q (q (q (q (w 0x3adc59d81070a2e 0xdcc3d0869b0ac6 0x158c2b0855f1716 0x4c05e815d042e) (w 0x24b42b68932817b 0x2494294891f114e 0x157c7764107815a 0x41e00980ad020e)) (q (w 0x2d5c4fc87991209 0x2dbc3c08a550fca 0x3d4408415d9452 0x1f941d584c7042f) (w 0x4c0ae810314aa 0x27e20aec107017a 0x3c72123cb5700b6 0x3914193415d82ba))) (q (q (w 0x35846fb8399044e 0xdcc7a189f9048e 0xa9c300815d0ac6 0x41e05e8013020e) (w 0x2b44538179123d 0x7cc7228fa882bb 0x157c3d089270c76 0x2f4009815d0ac6)) (q (w 0x24cc48f870b020e 0x85c0154227815a 0x4c31d863d0fca 0x3c7405e8227020e) (w 0x85e04f8a068057 0x2c94721801f0046 0x3d0c0ab80f91bee 0x157c1b9863d16ae)))) (q (q (q (w 0x89c42386350056 0x7e00980bd020e 0x343408182e514e9 0x32643a186cb0ba6) (w 0x2f40ae85630f42 0xae009801f0d36 0x326459d87f51a6d 0x1a6c2b18f0f0f42)) (q (w 0x2f4056802b02ba 0x378a015c013003e 0x91c1b6837116da 0x11e468f8f350346) (w 0xbba083c69b1c9a 0x211c70687431802 0xa9c72681070206 0x7c015869b1a3e))) (q (q (w 0x3722009c013017a 0x362a00fc583089e 0xae0098b850bee 0xbd46b080f7033d) (w 0x41e08d8514817b 0x2f840abcb010055 0x331440a865c82bb 0x68e4a387051362)) (q (w 0x24e2113cbbb096d 0x2422191c96b0e0a 0x227a2b3c91d0e0a 0x25022b6c8890e0a) (w 0x219a2d4c99f0e0a 0x12da2e2c88902fa 0x17f606e81bf14c6 0x196464984f50b09))))) (q (q (q (q (w 0x324c34e84f50d96 0xd6c75646018346 0x252c4a188a9123e 0x1cb638289a68cbb) (w 0x3d023a4c7051e21 0x19723a7c8eb0506 0x1cac5ed8c03050e 0x2f642fe87b30ace)) (q (w 0x9743a4874f1dca 0x1a7c36286c90cc2 0x18e454b80db0746 0xc8c60c86351ac6) (w 0x15b431b85a90996 0x13d427d8bff09fe 0x160c57e84150346 0x48c65a45678c02))) (q (q (w 0x68c00e85668bfb 0x236200ecc190c02 0x742bc8b210d3a 0x28d200ec6010346) (w 0x742b3cb0109f6 0x358c54b401d8c02 0x15e634d85570a92 0x13ac36585d714a9)) (q (w 0x180400e869b0af2 0x2f8c5a945798346 0x360c2bd83970cb2 0x1dfc47b46018c6a) (w 0x38e44b24337866e 0x17e44ae465d87be 0x3b4c2bd469f92e2 0x1d3e0398d588e93)))) (q (q (q (w 0x58a2ffc0210bfd 0x83c3b0475980c6 0x33cc12d477f87be 0x2b923c0c2210282) (w 0x34342ef478d8a52 0x1e5609e8df48f1f 0x1e5e002800b01f9 0x1e6624480b1155d)) (q (w 0x1b6a3d4c1e504a1 0xd3c1c246db800e 0x83438f81a505f2 0x94c0db81bd040e) (w 0x1f8e3c88a6104aa 0x15843d08d8703b9 0x1c2426989dc83bb 0x58c4df81188feb))) (q (q (w 0x211e0c389469037 0x215e08989bf014d 0x1d5204dc09b02d1 0x104465848c789fa) (w 0x1c141aa8e1091a3 0x21e40c1894691b3 0x5e473a88ba90f3 0x21e44a38847130a)) (q (w 0x58c08780a6908f 0x5fc44d487980da 0x2f22423c947108e 0x8c439148eb841e) (w 0x146e28d8cb091ef 0xd2a482cca11275 0x222205dc2a50176 0x2fc6a4490d82fa))))))) (q (q (q (q (q (w 0x206609f8819027e 0x25223c6c34d0f19 0xa940ce490f83e6 0x67617982ef03aa) (w 0xbea48dc6871295 0xbba48ec5f914ca 0x111c3d1498d862a 0x117428a47a3889a)) (q (w 0x272668088a89363 0x22e24eec1791179 0x5fc44f4a0382f2 0x2bf42218e9a9417) (w 0x3c4452282730316 0x29140c584ff0ada 0x3a6c4544a1d9296 0x110c27f856d02ea))) (q (q (w 0x2914139818b15fa 0x16022b6ca1d0e0a 0x30244334a1d9602 0x1cb639689429453) (w 0x356a51ec25501b5 0x3064215845d119a 0x1b2c300857b0d0a 0xe8c2b68663193a)) (q (w 0x18dc2d485890646 0x9cc00e86350e5a 0x3062300ca450316 0x15ec2948b011752) (w 0x162430085bb0cb2 0x18d464f85a90e5a 0x7433183230c6e 0x15b4522818b04e6)))) (q (q (q (w 0x2ad45f085f68647 0x198c1918c9f1642 0x62c2b68a45003a 0x5742bd45a984e6) (w 0x15b41918c9f0b52 0x9cc0c5801d0cc6 0x1c44712401d948a 0x1c3c49e415d9a7a)) (q (w 0x24220c5c9f31306 0x25044a189470eda 0x2442139c93f126e 0x25fc4c089850eda) (w 0x9ca191c97d12a2 0x572139c3230e22 0x746c086f306e2 0x251c38589ae8647))) (q (q (w 0xd4c09183368adb 0x1c444c288b108ba 0x16a62ec8322866f 0x18064bf87111281) (w 0x1cb6190831f15d1 0xcde19b85fd1151 0x17f64c087111285 0x176c2c487111309)) (q (w 0x17f410786010be2 0x1c4448445db9486 0xc7c36a476d9222 0x1c444a3431f9c66) (w 0x13ec0c546d5930a 0x1c2c4a148cd9502 0xc5c0ae4985934a 0x22a2139c2730636))))) (q (q (q (q (w 0x22224d7c8b90e1e 0x24e2387c8990e1e 0x1ce4404496992d2 0x1c44454847b0246) (w 0x326405685631526 0x14a45238a89003a 0x24fa056c5fd041e 0x30da23dc97d0e22)) (q (w 0x5c0ca838b08c2 0x94425987f100f6 0x298452d8aef140a 0x83c2ed880b100a) (w 0x62c3218a890d66 0x1b542c4832908f6 0x176e30083a30bfa 0x30ec36a869b1ec5))) (q (q (w 0x2a24265801d148e 0x17c568473992be 0x1a6c3758c908fe3 0x57418d85929013) (w 0x29d433e82bf018a 0x5722c9ca89003a 0x164c13949f38636 0x2a2435986cd05ee)) (q (w 0x358c31a86370c86 0x290c0c5863901b6 0x164e3f88d4a84e7 0x164c6a189f3195d) (w 0x20243148c910dde 0x74544818b0c6a 0x1dd4049876c8b27 0xa1c22a84b30f92)))) (q (q (w 0x164c53a867d16de 0x2024366827305ee 0x2a24265801d0c52 0xe8c31c8d630c6a) (w 0x62c31b860112be 0x2a2469783228127 0x1a6c2a688108647 0x24c544801d0646)) (q (w 0x164e11f82728a9b 0x290c2ed869b1ace 0x24c330825d0a9a 0xf4c277895f0e72) (w 0xe4c1ca83b70a02 0x358c54484cb003a 0x18d42fe86370c02 0x24e0c5863901b6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,133605495619799),(14,2064513),(15,1085491219751206977),(21,8486497689285307326664),(25,7969898747490334834823),(28,4888595568657767060404891605606545),(30,896308694488260742),(40,792727552393306248),(50,616559730283776518244101374091),(56,827018908129600988872463540271),(59,14942159963120948363279),(62,11142099159290017587238),(68,119856968712257),(69,9335146994218279608473),(73,8265118740503717748844),(77,66498631664601462463430801),(86,38884462683695399084773672328165285935),(90,65289816507438526236926088),(91,134700644655253),(92,74054676273596627674144904),(93,842273747041968275),(94,64986515114354248252702858),(101,64383048328715367900954771),(107,72544035498877165318299690),(109,1425454),(125,1121498024188764299),(129,15705358563),(131,1558330689328922698),(144,1135041812513890484),(151,74962256289190918019350625),(152,122407096840672632358789126),(153,1825580289944514897476308764278790),(162,119859250954395),(163,138554573062273),(171,8486515705333084250312),(174,1008905284121591937),(175,1360149214235320362),(197,16107962497),(199,1094477526137757862),(206,6899911046515867697290),(207,94018043199622),(208,98416089710726),(209,9187568552323432063090),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,194621209362531),(221,11437526317883373985814),(224,9334894775043940892811),(226,7708172398800220013494626989596701),(227,10847144907794660253702),(228,10847144912192706764806),(237,1022419930287661190),(238,626470505813202230350223360140),(239,1035927981128999046),(249,74961887142613322904313953),(255,136905573990569),(266,76473745663680668939780273),(267,1008903083084841096),(268,10994736881380184383498),(275,1932092624492609558),(279,7017998479299053705291418459914246),(283,128452353101016640017219596),(289,623988277693617491513252724884),(291,1094478076094898315),(307,1080943079768596527),(313,9003056066241597112449),(315,2028399432408039214169089823227920),(330,2312447264809442618846977190068263),(331,8855473083357954695207),(333,828762948898177171),(342,950361788171845811),(343,1103514961828012178),(344,1089998668676251814),(345,123709488234649),(353,12766200861172085293082),(354,139102986346675),(360,131951059410991),(376,1139547610560602313),(381,12618090917005437370455),(384,67707852753721205614714937),(391,121510733349021),(392,13355960682153648021546),(393,2434136759790973803798492227059736),(399,75264192569185943292158081),(401,73753182904653441968513153),(403,136351858401432),(406,1666466566462398514),(408,123709554401361),(411,329430552727725724785435691250074348118058),(430,131956428636225),(431,8855450551618137620504),(435,2515266397298923014271456770277404),(456,14794739153262386675778),(468,4722884453457749278807),(483,995413729243398294),(487,119856431841345),(498,1558304301049856011),(499,12175328519691929477130),(505,121510666264714),(517,130306826453197),(518,7674768884196946591880),(540,1094498968963309715),(543,73148498570861897797746822),(546,1013428127685329041),(548,203417369329699),(562,12470404365078758055954),(563,34458149440711615975153682),(564,12470512453668838203410),(573,15033442405),(575,8966135553199758000274),(581,111829881547431942942285874),(583,126453501706305),(594,8043627195683057139850),(595,73752592536779443454320793),(606,73752592532275843088703636),(607,13356005721448725102666),(624,19109680895795185690677187267669344262),(636,136903761952921),(641,9150634522432981614804),(642,75264635291046463315312792),(651,9335174031210683580598),(652,9335174031206992150696),(653,599234314308446429700265689244),(671,2028478672963555933725056765018140),(672,2515266406971510306941989988876316),(675,123709756219537),(686,842269349062525062),(691,1121528813467705563),(692,1135030266232520860),(693,576493741612089370),(694,136355683246194),(700,1121528813466951794),(709,194620672491619),(710,194621209395299),(711,11806479192865622130736),(713,73753035294652813752541313),(714,16242229475),(715,1859759),(721,563013731606028348),(724,616567892931509490427622809729),(726,65289927295974515405848711),(728,1049465721267609810),(729,70428452361209932601024662),(730,16107962480),(735,1360149214235320358),(737,76171477315281164759916679),(738,10201727040),(741,7627077366491404415415201427030088),(742,297137347494716228791800496162),(743,891425031574052344718489354278),(744,576524531696156722),(752,5030634340138847922045896944132236),(755,76473524050518865519804555),(756,1085481871217631337),(763,1035949424760234184),(764,1504258906229702670),(765,1657386792259166225),(766,128657893892202),(767,1089990971020664967),(768,126458870636646),(778,4237315833064222388369022851401518292576829506),(779,576511335945879578),(780,13429788193594314154028),(783,13208413754460270772294),(786,130307229155533),(791,9298240007368015487118),(814,827014676889547573699134709774),(828,12214255645),(842,13724918087124272185396),(843,7627107077052457967525339046019156),(844,921139219441970303187357696050),(847,100953792421997815033102350),(850,6789090952341408063623),(853,9335169527061702738093),(856,9298276039463032750258),(859,63145794043468081231188187460934246448),(860,121503618965592),(874,133055940403314),(876,8634067138825179275468),(877,8486470648443270512787),(892,15435874401),(894,3539072),(897,7505115550093248009750285254524978),(903,131951596937240),(905,14351864145614343323654),(906,1835160),(907,14499438098204019736582),(908,14647012050793696149510),(909,14315123789751604543522),(910,2312442300355490579888528234397714),(911,14942159955973048975366),(912,15089733908562725388294),(913,15089887040847405711394),(914,3449143),(915,3481969),(916,3514655),(917,3547451),(918,1121498023584948377),(919,188030850195478),(920,1117015865104793657),(921,3547423),(924,4584379233457341385941759571091559),(925,14647165183078376472610),(926,14794739135668052885538),(927,14499591248083033849922),(928,3187043),(929,1139547611231617208),(930,3186983),(932,75264561508571018922795192),(934,2150183021712667094620374800023562),(935,1504264404861640721),(938,123709555286161),(939,1094495120471548039),(940,8117274542246028517515),(943,2482304),(944,2951812344557387202574),(945,316946806048744545341571121166),(946,9335174029561080512725),(948,13392899209596144156732),(949,14315123807345938333762),(950,123157517180982),(951,16624574905800796888285198),(952,1974318),(954,3547447),(955,1139544861915750605),(956,76473745650166570851860680),(957,76473524289237686672859340),(958,32644945066126123295170586),(959,32342123342433154566053902),(960,542274261241364605049249054859),(961,13208332681419566800943),(963,3350845),(964,80273610948675),(966,14020520895449146466411),(967,8855486620552029077654),(968,3547457),(969,13872496542763753201752),(970,8080516178031825715357),(971,117657945956491),(972,16617236416925606785221221818539524102),(973,3285347),(974,14942313105852063088706),(975,15052993570294320398402),(976,139103053611165),(977,76473745654671269923790993),(978,16912711804),(980,11142090152090762821673),(983,96718788444595699669467183),(984,3514703),(988,3187027),(989,12619077197077225750535),(991,916177787583101432530488442964),(993,6457018031068129837153),(995,123709823844433),(997,2028466291749516060052333485178886),(998,118211795427475),(999,3039579),(1001,3514715),(1003,222108463186019),(1006,1035926881885814886),(1008,15436873830),(1009,4828285576670432177931104467669742351640838158),(1010,1139534415615697111),(1011,1080944184179867760),(1012,1116972981198831736),(1013,1053941280395296874),(1018,544988887400505424),(1019,102266997989527),(1021,36271648796553706417479720),(1022,117659959230487),(1024,3383659),(1025,32644945142686766466457614),(1027,3481963),(1030,1117024664621359281),(1031,842270998598467723),(1032,1278104),(1034,1139543211977154769),(1036,66195588530439463898341514),(1037,517514552801962505459857457288),(1038,824256049930616982),(1039,122408203798455938494070850),(1040,4237577169922119083631047376055497164277121058),(1041,8080597252170094690443),(1042,287236849347309189185243791398),(1043,287236849716500806075570077743),(1045,2535600817311215543840439949131810),(1048,80273610948705),(1050,4722776358269995270214),(1052,576509136654090295),(1053,1121530461929537689),(1054,986403780672577675),(1055,8486470663287348846742),(1056,1121514516997619865),(1057,4722848424660730306640),(1059,1982578),(1060,100616656593031),(1061,13577348635934796931113),(1062,123709555384477),(1063,2170465435547780508135207559380998),(1064,114852565058373787260248124),(1065,1558296054712582203),(1066,28723617905),(1067,547222695745580433061920735368),(1071,4543799527835667981839947006664718),(1072,1657393389933232205),(1084,4462667441652123926058495919726737),(1088,684627416971264024),(1089,113643749955257344492838937),(1094,1753174),(1105,986399382491603098),(1120,1288079525166833686),(1121,247615514018863101733507317766),(1123,123708548259985),(1125,80273610948672),(1126,131955959603329),(1128,8929282592500579123370),(1130,1008886590141939808),(1132,20771641885506027784754795814830170146),(1134,7627097171416228316220263823319101),(1136,37783396497502685851615297),(1138,126455515504777),(1140,1135006073687965820),(1141,4722848400468722704410),(1142,14020088512500852293692),(1145,139103322202320),(1147,123616354679158742884614178),(1148,118210788769875),(1149,7626800096939074717809861051875424),(1150,116009685147786),(1151,6936818045462168944774),(1152,1013428126947156118),(1153,1116992773347090489),(1154,103371200875429273300107286),(1158,10201071633),(1159,74961887142613322904117312),(1165,1134973634403524672),(1166,34760417753075723381899278),(1169,9150548933144977547322),(1199,123159664664662),(1201,8486466127797655748697),(1204,136353804197974),(1218,136355146375274),(1222,824258249557745814),(1229,9150639029324163661929),(1239,131951865372700),(1240,12765664862997775466522),(1242,1094495120404390089),(1243,95667176218673),(1244,1504264404458881094),(1245,196819561537603),(1246,196819561537571),(1247,14832836817),(1248,98968060395688),(1249,3383655),(1250,121508719665298),(1251,9150621011627119288416),(1252,10470162496),(1253,3449209),(1254,8486322008206566809616),(1255,1008908577555570715),(1256,119311441690777),(1257,139104597278893),(1258,1035947773545725979),(1259,3383424),(1260,1139544862318362829),(1261,576527280542253112),(1262,136349911810113),(1263,316949223900487379383126261798),(1264,1558304301049856059),(1265,3481959),(1266,4722884455657577693222),(1267,3088512),(1268,599229175598801197092744413318),(1269,119311240405195),(1270,37783101309046965628436494),(1271,576522881690370096),(1272,71334740879533037279838348),(1274,11142297321521979711530),(1275,41875550224941885146564326238527291406),(1276,1094478076094898346),(1277,3506304),(1278,70370489188366),(1279,576491542320398358),(1280,828762948696744083),(1281,131951865233473),(1282,11142315338119512449038),(1283,1835152),(1284,1094477525801844870),(1285,138548666662977),(1286,133605831188693),(1287,76171477315281164759933111),(1288,34714767716475112885402438281566097306805923577890),(1289,2842752),(1290,118211527385238),(1291,576519582350270546),(1292,1053958323832209555),(1293,139104596893867),(1294,123709756670152),(1295,995363693812990016),(1296,123709756252314),(1297,1121523864993988761),(1298,1121523865665077401),(1299,1139547611231568050),(1300,1013422626636824592),(1301,1139513522008596634),(1302,6752269523437428572296),(1303,3514721),(1304,3481935),(1305,70374113460238),(1306,132506252411081),(1307,123155503915032),(1308,563012083009585200),(1309,9298240005718076661856),(1310,1360182748199043086),(1311,3416379),(1312,8264992611671437213754),(1313,123157785616442),(1315,123159933100122),(1317,136354475212865),(1318,1134987379708313724),(1319,9150598488137800417432),(1320,1278049),(1321,3440768),(1322,139103322218696),(1323,3481903),(1324,9335065931624279081170),(1325,3449175),(1326,576527279736946744),(1327,4722830383871055749134),(1328,3547439),(1331,1040432131183337622),(1332,139103053766856),(1333,9150593984536427307062),(1334,3416445),(1335,1396214294466838550),(1336,846779546229497995),(1337,626468388938756412872705859722),(1338,1139547611231699122),(1339,1040432681274515591),(1340,3416411),(1342,9335174030110500782264),(1343,1139547611231748312),(1344,16644964481),(1345,2028466291749552949036881277018130),(1347,136355549806721),(1348,16644833409),(1349,1134992872366907451),(1350,1089990962430238784),(1351,9335169527061703000269),(1352,13208413754460270542886),(1354,8634085096041432768608),(1355,9003105606939157643476),(1356,8080597228530393317516),(1357,2329668603827925542803029412029136331589442111276283396130),(1358,1035923583082487942),(1359,2809984),(1360,842274297670213779),(1361,1139544861982859464),(1362,94905289007702009469853725),(1363,3449203),(1365,65289669010057027776749704),(1366,102816753819802),(1367,2028448957264014187361744988487686),(1368,29922832695026112912244742),(1369,133605831123122),(1370,132506252443863),(1371,3416435),(1372,11142315338119445266446),(1373,1117021357562339383),(1374,13651153631026661179442),(1376,1116992773347082297),(1377,15532622434706970304559),(1378,139104060407925),(1379,1139544862318485724),(1380,1139531116342493384),(1381,1117027414004408500),(1382,7933045819780329840787),(1383,7969930299079226622057),(1384,8929210537655118815371),(1385,11585073225236054728730),(1386,13355929156955450859567),(1387,3416427),(1388,118761685925911),(1389,35063092006408789468790858),(1390,4722848401019082522671),(1391,1134992874514653275),(1392,9335169527061367455956),(1393,108208048306936699987705926),(1394,14020088508102268911676),(1396,98967590625448),(1397,1094495120404332698),(1398,13577366650333239574576),(1399,3449191),(1400,1013431426891849943),(1401,702630265642000443),(1402,626472622208523650349258932396),(1403,134704738697416),(1404,134704738697353),(1405,123709622509772),(1406,136904298930380),(1407,9298280542513307254996),(1408,123709890977992),(1409,12322934004627232448586),(1410,626468388938715869480406302854),(1411,1053968764360220736),(1412,9187577558973267247304),(1413,1914089222441615402),(1414,1914056233065988110),(1415,73450729886136376067539078),(1416,76171514204273410609610896),(1417,4722884447410435317789),(1418,2454431560583041301546289728946210),(1419,2028404386284037923462673126735878),(1420,1135043461982617789),(1421,8633923006042299809964),(1422,986403230916870298),(1423,8523368657785053659340),(1424,132506252378321),(1426,1094477526070509718),(1427,15101264077),(1428,1094477526070542490),(1429,15101296841),(1430,139104060383445),(1431,1035943925054292115),(1432,123616834470152191827386402),(1433,1121530462131003561),(1434,9335151509361906786461),(1435,1139539913039519898),(1436,1558304301117038618),(1438,120410617782426),(1439,1094498968359362743),(1441,123709823754385),(1442,563016481593032760),(1443,8633918497494601515146),(1444,13208413748962376736809),(1445,576496490458316848),(1446,563003285842837578),(1447,73148646149317537614151818),(1448,1099011915513651410),(1449,1053963273782313164),(1451,1094478076094898330),(1452,93696068076206599713513494),(1453,1089990971021205705),(1454,3473536),(1455,3022976),(1457,123709622419609),(1458,133605830647955),(1459,9298276039460415529135),(1460,10470228112),(1461,12765709902292852490266),(1463,1099011914909311159),(1464,13577312604388260847663),(1465,14631010394),(1466,2535600816102142132265419658395682),(1467,117269494144196338226946082),(1468,2744448),(1469,70373710807054),(1470,13577366650333239771233),(1473,1540287703315832914),(1474,1035946675981140168),(1476,138555110064257),(1478,1657386792527921249),(1479,61057026490673648194666635),(1480,8966176068551893532811),(1481,9187577558973266985127),(1482,1139540463198101692),(1483,3408000),(1484,576493741612023834),(1485,119856968712221),(1486,576529479565672508),(1487,1540347076943732806),(1488,576517383058546710),(1489,940873120095320660024565923891),(1490,62128917282904),(1491,1040432130579177622),(1493,576529479028670524),(1494,576529479565672540),(1495,15101296729),(1496,123617277192009961460531234),(1497,544999334170386520),(1498,576490992228941846),(1499,563013732679901276),(1500,14942272563556993163270),(1501,3514711),(1502,157231907782663),(1503,8486321999411614703658),(1505,109413756493959),(1506,9335151511563212128465),(1507,183632468197446),(1508,576493191252230170),(1509,1121528812863414441),(1510,118761685926023),(1511,990912328303599755),(1512,75264635363109005894017224),(1513,2434178864865653283477311055216692),(1514,563012083009781840),(1515,1121520017039089872),(1517,8486331036855090684078),(1519,1396163716999209010),(1520,76171514204273961841959128),(1522,9335151511563212128460),(1523,1139547611231781084),(1524,972895731106586825),(1525,121510599155912),(1526,11585037213481465954351),(1527,2028456387322249135360833805762570),(1528,623997044361407791257462661287),(1531,1558314197728321565),(1532,1058469622188753101),(1533,9298276039463033012434),(1534,128108541304966),(1535,123709890822301),(1538,32040297801453765893636102),(1539,2535581007851665260734022372622370),(1540,123708816728209),(1541,123709555286215),(1542,73446966471072129072193565),(1543,2028466291749516060051783729364998),(1545,13577380161132188672017),(1546,4722911482202137485337),(1547,145657470096019569166547312004427082432546),(1549,8929264583050610270409),(1550,1540347076943732758),(1551,4722884447410435317786),(1553,108203325485551235583762519),(1554,120960976576539),(1555,11585118260682304167978),(1556,1139544860908806301),(1558,1878051077896093722),(1559,183623811153947),(1560,1932092624492707862),(1561,1094495119531794579),(1562,247615514129584100224161562642),(1564,1540279456911474713),(1565,34760602292582301121052759),(1566,14462706747891402465286),(1567,1085488471173906636),(1568,1094477525197996179),(1569,1094495670428213395),(1570,1089990971155439762),(1571,15200693644017212915800),(1572,1558314196654506013),(1573,1121523315305160857),(1574,12766651151866193903690),(1575,103366642786331),(1576,118211594018951),(1577,12987070831177098764368),(1578,307042983687456028022492430370),(1579,9335169527061367455961),(1580,4722929499351238410332),(1581,113652604392412726822567977),(1582,114852675792886373922201692),(1584,1121530463137489065),(1585,8929206035155875692742),(1586,972895730301067417),(1587,1139544311555612853),(1588,183624683593798),(1589,5132063722038993922395282962063532),(1590,968389381894381703),(1592,111225898279994892218802223),(1593,76473487328187847724949713),(1594,1630361895557636173),(1596,114852565094406983399596124),(1597,12323415953562860650510),(1598,1094503367077224661),(1599,986391685037965469),(1601,8929066404872709161106),(1602,1396214294534086678),(1603,846779546028187787),(1604,1058449279075721355),(1605,7969961829224621981831),(1606,8929215044004330766538),(1607,8929282601297611768013),(1608,73148646153823890047664332),(1609,132506252443860),(1610,136905572950073),(1612,136903762043084),(1613,8929066404873044705419),(1614,9298280542513307295960),(1616,12618090910408166268950),(1617,12618090910408166268998),(1619,626472924366146514227314466984),(1621,1139539913106481325),(1623,8929070911221921120426),(1624,1090000867967975594),(1625,837755302798958650),(1627,1139531114798727325),(1628,576524531696156754),(1629,623996742166607659126263726214),(1630,73148314112430563477078228),(1632,9187568543526937108682),(1633,134706416558269),(1634,139104932864208),(1636,7969817691493336531089),(1637,9335174027911947329752),(1638,623997044361407791259610415304),(1639,1139544312226742453),(1640,2974031),(1641,1062978719843696715),(1642,133605831155925),(1643,981904030141407378),(1644,98967590600801),(1645,120960977551507),(1646,1630361895557619754),(1648,990895282651816076),(1649,139102986313901),(1650,1121529913046163637),(1652,103366643761299),(1653,1360149213027319825),(1654,1139531665762648237),(1656,104580717175522187203534930),(1658,138554572284025),(1659,98416425255046),(1660,8966135548799832473746),(1661,114852675792886373519163437),(1662,1035946125889290374),(1663,562985691509047338),(1665,599232499111764944048062873734),(1666,8855274904080005603375),(1667,111829918476942290041921591),(1668,576487143736950822),(1669,11437499272096421175334),(1671,6369444173129812637842476311650351),(1672,13060772240176380764199),(1673,1878064273109434418),(1674,13577744960948678787120),(1675,138553498501185),(1676,1089992620221554834),(1677,8486511180284925698087),(1680,4722830383870988599310),(1681,8117553791813956362419),(1682,1540279456911474743),(1683,1008920677552586888),(1684,183623811153967),(1686,136354072633434),(1689,1504264404458881038),(1690,1080994218401956011),(1692,9335169527061367193780),(1693,213862662881379),(1694,98967590600768),(1695,824256600088977543),(1696,126458199072832),(1698,76473487157030168680571050),(1699,995415378779332754),(1700,1053962723422060682),(1704,6899906536868456636566),(1706,968389380350853254),(1707,224308023312483),(1708,12322934004626560786446),(1709,1504261105521393734),(1710,1504261105521393678),(1711,8966153565944704819334),(1712,968374537145409671),(1713,1974499),(1714,9298172442927037055132),(1715,1139547611231781052),(1716,247615514129579596624601300998),(1717,9335151511563211866284),(1719,788223404620783751),(1720,123709286916241),(1721,990912328102027403),(1722,1058466873409249419),(1723,13577348635934797389872),(1724,111225640025577860217970735),(1725,7969898747490334834833),(1726,3247018815225808371782),(1727,9187564045973885362352),(1730,576519582350270490),(1731,132505379938449),(1732,990912328639144093),(1733,599232500292505206097327055048),(1734,1139544860908757149),(1735,13355929156955920621615),(1736,31133049948863736691679246),(1737,76171477315281164491440278),(1738,1121524415823773900),(1739,4787193425973211725245750300614796),(1740,118761685377159),(1741,7018260929841785696351109249458205),(1742,13208337187767973240879),(1743,131955691233424),(1744,1135035757280059467),(1745,38690238458684245210308696),(1746,972895727415115923),(1747,1049465171511795922),(1748,599232499111769452597506089134),(1749,626471413208890032881357258924),(1750,136355549028477),(1751,941344690761965702),(1753,132506252288153),(1755,157233317101590),(1756,123709488234700),(1757,7969822201690302128264),(1758,9187397382547679944840),(1759,224308023345251),(1760,599232499111769452597506064552),(1761,1135033558256771143),(1762,101167351849095),(1763,75264635363083714307678375),(1764,10470162497),(1765,1558296054712647739),(1766,20771479616320841815933116225465679906),(1767,1035951067181662289),(1768,981870491076845706),(1769,103366643605651),(1770,109412398870107955571154991),(1771,968375087236792473),(1772,1139543211641249949),(1773,13651113095330339184727),(1774,1013431426757615773),(1775,13577366650333239312401),(1776,465521978879489530049099808910),(1777,124806650757288),(1778,842273747646120104),(1779,98967590600871),(1781,128656887865482),(1782,136903225057464),(1783,113643749955257346237980728),(1784,990912328102273181),(1785,1932092074401251350),(1786,6899906535768945041562),(1787,1094477526137757831),(1788,6899911046515666509959),(1789,9298262511619103187123),(1790,626472622208523650349258932401),(1791,968375087236792467),(1792,563016481593065532),(1793,16644833400),(1794,1612345298024849446),(1795,9298280542513306992820),(1796,4192710258614144095408718211193115768867061794),(1797,11437499272096421175318),(1799,1139513522210095258),(1801,576524531696025650),(1802,846779546028318867),(1803,1139547609419391129),(1804,11142315338119512449041),(1805,119857236893723),(1806,287236849716500806075570118703),(1807,1139547611231748280),(1808,8486484121854260568154),(1809,1008926170479853643),(1810,1008905284121591904),(1811,28455182449),(1812,183623408468015),(1813,1504258906229653551),(1814,1396163716999208998),(1815,11437247068317056942099),(1816,1819518574713471015),(1818,8965964399368870363290),(1821,1139514620849135674),(1822,747786514375139103323181146126),(1823,96723363782084074471358512),(1826,968386083560824967),(1827,109412398870107956040917039),(1828,72543223806133316550246540),(1829,126454038577217),(1830,1099011913835569335),(1831,124806113878154),(1833,846763051944345693),(1834,122408351372412926619615298),(1835,123315045737123898500644930),(1836,6863017558368784269427),(1838,123617129618052973334986786),(1839,1139531116342124698),(1840,15704342625),(1841,62481180045575623294736281731837919280),(1842,1914089222441812010),(1843,15705309290),(1844,14351864159359312551942),(1845,1121530462734844057),(1846,563012083009732650),(1848,1013428677441200273),(1849,123709554925713),(1850,123705595469969),(1851,14630527066),(1852,123709555376273),(1853,14351864157160289263626),(1854,64684246671374755394920582),(1855,9335169527060629250201),(1856,10884029392041627942946),(1857,76473745672679621185970321),(1858,136905372737756),(1859,1013427026764472460),(1860,123709823328401),(1861,1139547611231649980),(1862,4722884429816101527578),(1863,13872496542763753201720),(1864,9187577545777181294761),(1865,21270183481367067735327128900281384994),(1866,1585333595798208585),(1867,14020088509750865256508),(1868,136904298856652),(1869,136904298856605),(1870,4125806661722910743014263376384913609589063714),(1871,549957784193497929607120731413282958934050),(1872,282281160218219465731658104847),(1873,1139544311153205436),(1874,132506252443793),(1875,166029410254886),(1876,139103322177736),(1877,13356005721448725102683),(1878,11585037196439035723823),(1880,4612203994514123972650),(1881,139104060121269),(1883,9335174031207529119901),(1884,4722911480553876881456),(1885,1121523314298642585),(1886,576519582752784426),(1887,4722884455657577725994),(1888,8929075414271926919334),(1889,136904298954956),(1891,1121528813467705501),(1892,7969817698090674757768),(1893,111830250545370408986271794),(1894,6899906535768945041547),(1895,1425423),(1896,9298262516566905512115),(1899,166029477404714),(1900,76473745663672971553325268),(1901,6789108968389319221384),(1902,1085466478256726161),(1903,9150404794861318774800),(1904,828762946549137542),(1905,131947905556544),(1906,79169132552207),(1907,119857237147713),(1908,183623811121199),(1910,15033909306),(1912,4722848401019082498074),(1913,1693423836756484184),(1914,100615380738087),(1915,91276150149420264703877134),(1916,981902378725490711),(1917,16617195854582279560451134473835200518),(1918,846779545893945483),(1919,9335043388333347782801),(1921,8117490716677812420753),(1922,1139547609419653304),(1923,9187564034979037544632),(1924,8080633257327412322444),(1925,6789217056979600720008),(1926,166029410197518),(1927,9335174031210683146397),(1929,950328247362216010),(1930,8264983604474263158880),(1931,4612194984015327617083),(1932,7674552679528794251400),(1933,623997043402050974995499638963),(1934,1835164),(1935,13208413754460270772311),(1936,1121529912375025817),(1937,886437612163515885524823236655),(1938,1121530463137374361),(1939,1139534415481471184),(1941,1080962878159519856),(1942,111829881506892948957519927),(1944,9003105606937009922230),(1945,8633859946850014077069),(1947,297137952068374072137322389544),(1948,104584701487576381735501911),(1949,7969961800084342595720),(1950,98967926169768),(1954,7626800101776549144912080545464376),(1955,8966099522201434030248),(1956,1094498966950027442),(1958,15034171482),(1959,70730425165314363635752986),(1961,1245281),(1963,981883686357368922),(1964,16913268860),(1965,138548935098393),(1970,8965959893569615552647),(1971,1135026965348057115),(1972,5111781311528574055189794104475704),(1974,76473745663680668939780263),(1975,4722911480553876947000),(1976,1103514962096447634),(1977,1000289707586574404256400736290),(1978,981886983817609243),(1979,2129900615736198756450881027457048),(1982,1094495120403849351),(1983,129207649484896),(1984,73148720008353628869181578),(1985,4722911482202070384665),(1986,131951865561200),(1987,132506252443801),(1988,138548129792015),(1989,123709018439833),(1990,103371644061172647422779414),(1991,12322934006825852723217),(1992,1892398),(1993,842273747645841542),(1994,1925166),(1996,557138306461838821665126088838),(1999,1094495670428688586),(2000,16107044961),(2001,968376736571383955),(2002,109416051798313061766135850),(2003,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc44e9865304e5 0x9ce0c5801d14d2 0x1ce464c80ad13b1 0x358c544801d04e6) (w 0x18d42fe86370c02 0x290c0c5863901b6 0xa1c5ed876c84e7 0x189c70e88270cc2)) (q (w 0x1b1436483990daa 0x9cc34286a70d36 0x1804544801d1486 0x36c31a85fd0c6e) (w 0x9ce049818b0c72 0x844040839f155d 0x2bbc12882550b56 0x202c402845b14c2))) (q (q (w 0x16241ef85ef15b6 0x176e1b98f1c8a9b 0x24ec329ca690dee 0x180423d89370a9a) (w 0x36c31a85fd0c6e 0x62c31383f90c72 0x291a377c25d003a 0x1c444a8854d0ca6)) (q (w 0x11ec0cc82930dde 0x189c1fc86350bfa 0x18040df825d003a 0x62c31c80db0c6e) (w 0x16ac21085ee8a9b 0x29844f1880704aa 0x1534337882d1052 0x36c5ed876d037e)))) (q (q (q (w 0x18dc30085890c72 0x9740c586350bfa 0x29a469186f68a9b 0x17bc1ec83df148e) (w 0xa1c3378829100e 0x189c2c486610a9a 0x1b1436483990daa 0x7434286a70d36)) (q (w 0x17f431b86011512 0x9cc049818b0c6a 0x196c32b83228a9b 0x16a433043238316) (w 0x1b622d4c18b1512 0x32641cc87390936 0x153419185a90c4e 0x2a2400e809304e6))) (q (q (w 0x17f431b86011ac6 0xcda049c18b0c6a 0x2b41ef895f1db2 0x15445218a47041e) (w 0xe641a685290ac6 0xf4c37986f10b52 0x358c54486610d8a 0x18d42fe86370c02)) (q (w 0x2cb40c5863901b6 0x2b600e80930c0a 0x7419185930de5 0x2092139c18b0cb6) (w 0x1db2191c1bf0522 0x290c10783231b52 0x1b542c4825d01b6 0x1c4443743238c02))))) (q (q (q (q (w 0x94c19bc0751dca 0x3b74337882d14c2 0x153612e818b050e 0x11544af84ef1591) (w 0x19b43c183d9148e 0x2adc57785f519ba 0x9443ad875d15ae 0x15345ed876d037e)) (q (w 0x1a1412e863901b6 0x1b542c486c90d52 0x181405682730d36 0x1804544801d0126) (w 0x62c31a85fd0c6e 0x32646c8895e89df 0x213c1fc84030102 0xe2c059828b18aa))) (q (q (w 0x190c36b866d0cde 0x1b542c4825d08f6 0x36c10481970c02 0x35140ae81e10eda) (w 0x1b2419184ef040a 0x18d42fe86850d36 0x1aa40c586370c72 0x24c30280ad04e6)) (q (w 0x9520f0c01d1512 0x7844168a61066e 0x35140df815d0506 0x97406d86010eda) (w 0x1aa434d86c90646 0x9cc342801d1512 0x17f405680930c0a 0x62c31b86390c6a)))) (q (q (q (w 0x281a0f0c4ef040a 0x1b240f08bdb1dba 0x181405682730d52 0x7431b86390126) (w 0x572049c18b1512 0x247452340ad8502 0x2f9c3d186010daa 0x62c544801d0c6e)) (q (w 0x13944af86550856 0x132c4df8a891b0e 0x78650380930316 0x2cb40c586550125) (w 0x62c00e80931b0e 0x62c3b881e1066e 0x24c57e89848127 0x68e0d1856c83c3))) (q (q (w 0x25043858afd1339 0x205400e42738126 0x358c66a43238126 0x222406e8908866f) (w 0x30ec31b827288f7 0x7842658c570c0a 0x138c4b483370346 0x124c31a8b531a5a)) (q (w 0x13d400e849b072e 0x240c56043378126 0x13962a48c908937 0x29e462b85290a1d) (w 0x30ec22e87c10c0a 0x139469683df05f6 0x7457d827312d2 0x9ce4c280930996)))))) (q (q (q (q (q (w 0x9ca17dc55b151d 0x7417d86350c6e 0x68e04981a3066e 0x68c1918cc50039) (w 0x1c2c4a041a38126 0xc8c2c04273933a 0x28c471542fb8126 0x2da2277c3df0f8a)) (q (w 0x115434186611dba 0x18e406d84ef0966 0xe8c54b86a30dd6 0x25a431b810304e6) (w 0x18d41e98d2d03c2 0x156c2af87e509fa 0x15e417d8a550a92 0xc8c19b81a30cc6))) (q (q (w 0x68e04984cb003a 0x33120f0c17f1289 0x5fc38742738822 0x68c0498a8109fe) (w 0x5f451489ae85f7 0x1c3c1cc82fb02ea 0x2a0446684ff09ea 0x15fa049c0930346)) (q (w 0x1d5452a41a38abe 0xbee00e80930316 0xbec74481750e1d 0x24c0c581a3135e) (w 0x24c2bf4175803a 0x5dc4d742fb8316 0x5d443382fb0abe 0xb820bac18b003a)))) (q (q (q (w 0x1f3c68343238522 0x5e40ba43379b36 0x62c17d855f135e 0x369c3654175803a) (w 0xbee51a8ea88317 0x144223ecd8b08f9 0xa1c08d86710f9e 0x7417d8a8889df)) (q (w 0x198227ec1750126 0x5fc49e454d9996 0x39f22b6ca371ea6 0x80c08c8117004e) (w 0xa0c19080351446 0x3c742b685d91796 0x13f40ba8093140e 0x5d4049801d05f6))) (q (q (w 0x24c17d801c804f 0x2b42a6457982ea 0x1e842eb844d063e 0x13f40ba8093003a) (w 0x15b478e8a07004e 0x385c0ae40ad8af2 0x3c742b680ad1bb2 0x5d4049801d0af2)) (q (w 0x241a00ec02709fa 0x9e71e892b14be 0x2f7a049c45d0971 0xe842d240ad850e) (w 0x295401b80b482bb 0xc7e26c8c3882eb 0x10a21d0c5371819 0x12c63d881730962))))) (q (q (q (q (w 0x29e427ec01d172d 0x259460f89a28a9b 0x1974212456d9672 0x14541f28efa8af3) (w 0xe7453c85350a66 0x20d45cb8a17074a 0x166465c43e587be 0x66c2fa45938b3e)) (q (w 0xe1c1f245a9832e 0x16a422e88350b26 0xf961ef8b9715ae 0x12e22c9cdb701b5) (w 0x108628a81730842 0x2922d4c3df13d9 0x2d722ebc087005e 0x2ffc7c345fd9616))) (q (q (w 0x3c451646019b66 0x744fd40318062 0x1b422380a68ca7 0x195e31c808c8cab) (w 0xf5a32ec0c902c5 0x128c069466d8052 0x6bc0d8828481a7 0x181c3808b9c850b)) (q (w 0x1b1621a8a388947 0x2952364c4f90e85 0x1b6674486d5918e 0x3a0a377c01d13ad) (w 0x385c36786a702ea 0x6c43548d6a82eb 0x173e16a85ce8d53 0x2c6a2fec3df0bf9)))) (q (q (q (w 0x6c431a8d631e92 0x2a3416147018542 0x1c3e580857e8e17 0x1e7a388c61f1281) (w 0x2eaa39cc433085e 0x13ac0ab475586aa 0x15412d476d97ae 0x1e8e07882e919ee)) (q (w 0x115422e8d5512cd 0x294c2c48aa70ce6 0x18f44ba801d1342 0x1f9c14389a90282) (w 0x2664674834313f2 0x1f060ea88ff03ae 0x72c3e0821b1aa1 0xc347c189668f8b))) (q (q (w 0x744a289ab1f46 0x1aa43f386850596 0x2ba411088991ad6 0x1f043e282230436) (w 0x3caa111c1d50396 0x72c111836d06e2 0x3cac16382ee8447 0x2512165c1cb1bca)) (q (w 0xdbc3e0c8b902f2 0x75447f42cb8596 0x23e44b347c58596 0x279460f86170736) (w 0x1f3c5f88b888f9f 0x18f445c89a10a6e 0x1f9c0a0813912ea 0x26640da80c105c6))))))) (q (q (q (q (q (q (w 0x7543e2811b135a 0xb2c4fc81d71352 0x4e43f341d78446 0xb2c70a4223826a) (w 0x9ec6e489448f9f 0x75a3f8c21b1bc2 0x1543f882ef0436 0x88c16587cf0fce)) (q (w 0x3e120ebc1d50f8a 0x3cac538819d062a 0xb2c0e581d71bca 0x6760ea87c50446) (w 0x21443b41d785e6 0xe1412e818304b6 0x275c3c58945003a 0x74165c34d05ee))) (q (q (w 0x1f160eb8221033a 0xf7c4b387d31361 0x5044ba843f13f6 0x18f447f89a10236) (w 0x1459289a90c7e 0x1f163e2819d0016 0x1f3e43b81831289 0x743e247f1810a)) (q (w 0x294c55387028f8b 0x60c43b48059bfa 0xdcc7c24809810e 0xa646f28af51092) (w 0x1c0c3e282a50fce 0x18fc00e8a53154e 0xa1c0ce8b250c7a 0x2014404825a904b)))) (q (q (q (w 0x1c0c412821b06e2 0x18fc31e8a53154e 0xa64143819d164a 0x743e282a50fce) (w 0x78444c47c5928a 0x1f14404c31d03c3 0xc6479541d783ae 0x75c17a47c5862a)) (q (w 0x1f140f0419d833a 0x3c416587e683af 0x2ec404801d064e 0xb940eb821b0686) (w 0xbb40ebc19d05ce 0x75411187c08597 0x1f02111c34b0596 0x294c553870306e6))) (q (q (w 0xa1c31f801d0c7a 0x1f02111c223054e 0x7440242cb990e 0xb2c67b802104b6) (w 0xa64174863f0c7a 0x88c1a189f9050e 0x3b40f04223833a 0x3c40f043278fce)) (q (w 0x8841768cf703c3 0x1c0e111819d03ae 0x88438181d5064d 0x25d2111c223033a) (w 0x132c571432787ca 0x16245298ba115de 0x23f434147038746 0x1c0c4d482a7031e))))) (q (q (q (q (w 0x35431f85971332 0x268411181d7033a 0x3dc07c87e68e07 0x1f1438189668f8b) (w 0x1c0e31e801d033a 0x19bc3e2cab709f9 0x266431e89a10b12 0x1a1417682871352)) (q (w 0x96a3f3c1d7031e 0x1f9c36681fb0fe2 0x88c38182210c7e 0x37d43e0422383ae) (w 0x1c0c110833d0446 0x1c0c16581d705da 0xd2c09c8a0283af 0x67417487030442))) (q (q (w 0x250a0cec94503ae 0x12da0ebc8b702f2 0x247a111cca31df2 0x2522165c9330606) (w 0xa445e4470393ba 0x94613482508fcf 0x25523f8c17f10b1 0x20161c4838d0bde)) (q (w 0x12dc25c848708d1 0x1b94248869488d3 0x275c42283550eaa 0x1036203840c8d2b) (w 0x2c09f8a191a91 0x9d613a8d149013 0x1602412c143068d 0x4d40b048278abe)))) (q (q (q (w 0x39dc2af896c9053 0x39ac07e482d96e6 0x61c46a486f89d6 0x281c04288cd9196) (w 0xbcc090802110de 0xb941528e0703ea 0x1d2247cc2a70532 0x23e447f8ccd1b3e)) (q (w 0xa641538e070bba 0x21402a802105ca 0x21450348f98c72 0xe541e98f1a91fb) (w 0xa641538e070bbe 0xb9431c863f0bbf 0x240c31f88f89207 0x16242e848f991fa))) (q (q (w 0x1f163e286708ba3 0xb4476b48fd88ba 0x247654a897e9207 0x257e7c980f10e29) (w 0x3b0a4b3c26915d9 0x20444b4cbff1812 0x250c0bf8896930b 0x745af49a98c0e)) (q (w 0x276674d8810935f 0x277600e864b0856 0x2772049c3a30125 0x3e4a4d4c9af1352) (w 0x5fc4a541e183c2 0x3c40f089a9113e 0xa9c70385bb1f26 0x78614c82e512be)))))) (q (q (q (q (q (w 0x33b2482c9051271 0x29543bc89a986e2 0xac42ea85d30012 0x26a62ad89a8935f) (w 0x9ce2ad82730ded 0x9cc4eec3731021 0x157c10d882484e7 0x17742bd87490012)) (q (w 0x1d941cc84e51bda 0x19041398afd0da6 0xa9415381e1135e 0x3e407882e90532) (w 0x3e4c172895f0052 0xfcc10f8cb083c3 0x15ec00485490dd6 0x1d941cc8ded0bba))) (q (q (w 0x9ce57e86cf0da6 0x156c31089dd0ded 0x101c468427384e6 0x16045ff881087e7) (w 0x261448144e587e6 0x1bf453084e5040a 0x177c2ee80db003a 0x18f431d82731c0e)) (q (w 0xa9c7c980f103c2 0x139614c82e512be 0xe6457e884d1021 0x381c2ef85dd09ca) (w 0xb94153863b04e6 0x3c44af81e10532 0x19644ec41e19f26 0x3c414c82a71c0e)))) (q (q (q (w 0x257c0f08f9305ca 0x29f440a8cc484e7 0xb944af81e104e6 0x204427f8f9883c3) (w 0x2dc12482811e3a 0x704379804f0272 0x6b43148371043a 0x2c846624273800a)) (q (w 0x1982272c283140e 0x2be401d8627088e 0x139410183d5021a 0x17645e586cd093a) (w 0xba414c82731382 0xee17281e1000a 0x9ce64c84f901f9 0x484437836f1e39))) (q (q (w 0x78400285d91382 0xa9c01d8e07054a 0x9221eac29905ca 0x1a432d83d50c56) (w 0x87400282a504e6 0xec70385d91382 0x78414c82e5054e 0x3c7432c858480d3)) (q (w 0x1a43678ed11d9a 0x381c2ec89c1043a 0xb9415382990076 0x28ec638403b83c2) (w 0x1a600e893d1306 0x1a2113c2270ca5 0x2eec7c643d596fa 0x1bb425d8b3289cb))))) (q (q (q (q (w 0x149441e81c114d2 0x1447f805911f2 0x2f3a2bdc1e10282 0x1b4c36682731986) (w 0x1e0411f89c103f6 0xa9c0a088ff0af6 0x7840028299054a 0x125c241457b85ca)) (q (w 0x176431f8da68bb3 0x1c5427586cf0da6 0x3f417282a70af6 0x36c15281e1000a) (w 0x96c0fd85de81fb 0xa9c70388f90c7e 0xec17482e50532 0x3c722bdc1e10442))) (q (q (w 0x176c06d81e1190e 0x15fa2edc0db0af6 0x13fc1538e6b1986 0x18ae17280fd0bb6) (w 0x1e8c05b81fb1f31 0x18ac47f8c870db2 0x176c73584ff0da6 0x3f406d82210af6)) (q (w 0x3f617281e1000a 0x5d436780b71f31 0x26a409c82731022 0xa6415289c10382) (w 0x2de17281e1000a 0x1a9c36982010169 0x2d64088e6b09fe 0x59c1a384191a69)))) (q (q (q (w 0x32242af81390dee 0x78414c80b7016a 0x161205bc2e50076 0x19c03182731622) (w 0x1409c8bff02ce 0x39ac27f80b880cf 0x177410080671022 0x13fc768857e8173)) (q (w 0x174c03388111cd6 0x2dc70380b90bbe 0x78414c82a5054e 0x20b2033c2e50076) (w 0x1a146fd867108ba 0x42427e86cf156e 0x27a40b08167019e 0x4e44468063108e))) (q (q (w 0x1c5478e8a0701ea 0x14153828700ce 0x146a033c2e503c2 0x12ec41e40b7844a) (w 0x5d610e82488173 0x2b42090c12110dd 0x70476685690172 0x105465886410baa)) (q (w 0x1b34139886f0812 0x2e60028cc30d9e 0x92662285d90d9d 0x1142139c3ed1961) (w 0x18c053864107e6 0x175410081fb140e 0xdcc6fa8e070bba 0xcec19e82991e3a)))))))) (q (q (q (q (q (q (q (w 0xec07e824b00ce 0x80615382e503c2 0xcec19e80b90afd 0xec07e824b00ce) (w 0x78400282010242 0xb9415382a50532 0x2e627a8f048077 0xec1b980b50381)) (q (w 0xa64033833d0402 0x1d6201dc1e105ca 0x19e78e8a070272 0x263205ac48f1281) (w 0x9ec06d40fd853a 0x78621b84268243 0x8060f88aad15d1 0x192a172c31d1449))) (q (q (w 0x12da1dcc3b9077a 0x46c0b1441981ba 0x12ee01d82f2891f 0x374a27ac0231ec9) (w 0x80228dc0bb0476 0x67a100cb290476 0x2cfa2b4c9f91ba6 0x2ec05f851b1c9e)) (q (w 0x8045ab40bb8016 0x80615382ef05ea 0x2d942cb85b7161d 0x1c05d82f50402) (w 0x122c49d40bb854e 0x250c4a08939128e 0x25042e889468a37 0x35122bdc01d1286)))) (q (q (q (w 0x12ec17645d18362 0x17561d18b9e8977 0x17660e7831b0975 0x23cc24e8c731979) (w 0x397c78e449d8afe 0x1b403183f48bb7 0x177e1b98c7e87eb 0x19f2315cdc91391)) (q (w 0x18e438046598d36 0x19c61cb877a8cb7 0x7ca2b4c2470ad1 0xe4c72241f38e12) (w 0x1b360058a728d4f 0x243a2fbc3950bed 0x65c3a646ed803a 0x1c2600588188e03))) (q (q (w 0xe23a4c7071d71 0xe2c3cc4039872a 0x88e25482228e9b 0x368a270c38b09c1) (w 0x322405b470d8e1a 0x1d963838e62816f 0x7ca3bdccf51ed1 0x1c1c7b741f38d66)) (q (w 0x1bfe37f8c588f03 0x329a382c7050ea9 0x113401c4755862e 0x113607b86da8073) (w 0x1dea36dc01d177d 0x165c23f477b8d66 0xdc41b68de28f33 0x5060a0880e86db))))) (q (q (q (q (w 0x2f1a3d1c35919f5 0x1d9c13c480f87b2 0x124c61f42798e76 0x110e4798c930886) (w 0x394a34fc5790d3d 0x1cee28a850f0236 0x21b44ba8d5912e1 0x72c06d476792ba)) (q (w 0x205603a88768397 0x1a7a1f8c40707e1 0x1a0234fc6530f62 0x13c0b447f78fee) (w 0x5920a2c149028a 0x176457442438486 0x11e415586829033 0x7be0f7881c8557))) (q (q (w 0x27c240ec06b014d 0x1540a4482587ae 0x213602c83f6907b 0x17f2437cda112f5) (w 0x51c4b689811476 0x2ce41ef8c2e828f 0x21de1aa893c8bfb 0x23ea468c1671e39)) (q (w 0x2a1c4c18987138e 0xb2e165890691f3 0x245c4a283031355 0x3a2c1228be691f7) (w 0x17bc668842491ff 0x241e0778eda9207 0x168a487c9d11e75 0x31a48bc685069a)))) (q (q (q (w 0xd8449a40c781de 0x36321b0ca8b114e 0x5140b2495f8d46 0x149468c8526828b) (w 0x137c6e68e96930b 0x3a4489498789b6 0x244e25a84b30746 0x263600e8ba11281)) (q (w 0x14fa4d5c13d1441 0x112c4b449c9880a 0x231c50e49d99d36 0x20a6064882893d3) (w 0x30246dc8afb1ce1 0x68c5958af693db 0x29b427e49f18abe 0x3d418e85b293e7))) (q (q (w 0x286618e8e6a8b67 0x287613580831b21 0x28964318d9110e5 0x3652514c01d142d) (w 0x307a516c55b0aae 0xd1c4964a35803a 0x2d7251bc11b0246 0x37b42c14a43803a)) (q (w 0x90437986c714aa 0x268a363cce3047e 0x1bce1ec83df1962 0x48c379854d0a25) (w 0x15244bb85290472 0x359c671855f1176 0x226a091c23f0482 0x251c48c82e50312)))))) (q (q (q (q (q (w 0x1bcc1698cae8de7 0x8e409189310362 0x8fc1208d671176 0x48e67186c70abe) (w 0x97436982f71695 0x287a1a9c3530d8e 0x15bc1a98909066e 0x7436586850dae)) (q (w 0x384a19bcce30d8e 0x22bc452845d0522 0x338c2a4855f066e 0x7436386cb0d0a) (w 0x338c2af8810866f 0x48c363833705ca 0x338c2a48b9a866f 0x28da1a9c6c705ca))) (q (q (w 0x143c1ec83df1962 0x14465cb8a790a22 0x338c2948b1306a5 0x11742774353803a) (w 0x229c45783470686 0x157c294823906a6 0x1b1c36586850a92 0x229a1a9c23f19c6)) (q (w 0x14a428844ef8ba2 0x9046b384ef08ba 0x8fc11c8ce30abe 0x2492277c01d06a6) (w 0xcdc1a984ef0ba2 0x9046b382390246 0x22346718549047e 0x318c6058a548247)))) (q (q (q (w 0x8fc1208d670246 0x48e67185490aae 0xb2608b82c90225 0x7fa19bce1b1ee9) (w 0x5e445343538d36 0x74509870a89df 0x12c639484b08a23 0x1b1e4b88f1f12f1)) (q (w 0x1bce03c807f0f95 0x2272385c58b1971 0x289244dc94902fe 0x16420d489d8306) (w 0x24240c18862914f 0x22ee1e7893a90c7 0x146248cc5bd10e5 0x38844b9493186a6))) (q (q (w 0x1b1e4ae89770d8e 0x24ec4bc8883111d 0x22d2441c01d12ba 0x251e45c88bd1766) (w 0x18ec6a0497782f2 0x284e0418f949347 0x30b2512c3a508d1 0xf7c27e86530962)) (q (w 0x2cac3bc4a378106 0x1bdc3148cab1352 0x9a4327477986e2 0x1de4565857e948b) (w 0x3e023bcc9d30362 0x26a4311821f016e 0x2de3bc854906e2 0x13c57e812302e9))))) (q (q (q (q (w 0x50c027c3711352 0x190470a821b068e 0x157c1b881b11a72 0x5d605b87790a92) (w 0x25cc4ae8c2312e1 0x15b4363462392f2 0x13f45298a7915de 0x3784174883f1b8e)) (q (w 0x74320819d04b6 0x15408d83430a52 0x33a424184a5068e 0x1bac120823d0aae) (w 0x157c2a480b702ea 0x306a0bac3710ef2 0x313c70942e995f6 0x14a41b8845d183e))) (q (q (w 0x22343bc8685003a 0x746c28964894b 0x286c1a3811b183e 0x2dc2948371094a) (w 0x12964238779003a 0x7641d789af1a71 0x7043668b05047a 0xdc40d681b1068e)) (q (w 0x29540ba863f016e 0x81476b41c18ef2 0xb8c1d789ae8adb 0x174c02786d30342) (w 0x26a40d88d3915fa 0x29540ba80b706e2 0x222027c1c10ef2 0x1814609886d0db2)))) (q (q (q (w 0x15b41a18ce9009e 0x9a45ae872714ae 0x129450f897511ea 0x15241b8856f0dae) (w 0x743bc81750c7e 0x13c1748a54809f 0x1de42a489a902ea 0x29545908d7e809f)) (q (w 0x18a457e81230aae 0x26a43bc804f0d56 0x15240a1404f86e2 0x2ec11e86f70abe) (w 0x13c4fc824716ae 0xc34454404f86e2 0x2de18e8a768113 0x251443382d11bbd))) (q (q (w 0x50e57580128247 0x21fa0bac0071abd 0x1f438d40898112 0x1f617c82ff16ee) (w 0x706106807b1a41 0x17ba11ec0e31c5d 0x169a174c3fb0806 0x14621d7c1ed03ca)) (q (w 0x3a2c3a18353058e 0x100e2c88b6486a7 0x129623684e70989 0x163a2abc5611d45) (w 0x2b74684878b05aa 0x15b61aa820f13ae 0x27d2314cf310d9d 0x17b45614641841e))))))) (q (q (q (q (q (q (w 0x2de42148d2114a6 0x35045bd46ab8746 0x7454f46c7803a 0xd4e47f83528d9b) (w 0x24ec4a183df0d8d 0x1d0c57e85048d8f 0x2872282c69b0d92 0x25044848779886e)) (q (w 0x1d9241fc867128a 0x208431f83811232 0x1e2c40b8837108a 0x21ec76f887d13ae) (w 0x60c438886910ba 0x219c300890c91eb 0x60c300885891ff 0x23d247fc8ff02fe))) (q (q (w 0x2ffc2af8529076e 0x20841c0876491eb 0x1e2c40b8837108a 0x21d2486c5bd13ae) (w 0x6cc75589198c76 0x1d942e48bb10fde 0x205c41b8807070a 0x26dc4eb8b5d0f16)) (q (w 0xedc486887311ea 0x21ec76f887d17fe 0x60c438886910ba 0x14a447f87cf003a) (w 0x281c2a588bb0abe 0x250a42ec6630c56 0x2d745188d5d0c76 0x219c00e8073086e)))) (q (q (q (w 0x4c6a081e090e7 0x21cc5ae8a3100e6 0x1f3c00e885d10ce 0x281c2a588bb11fe) (w 0x14bc3fa485d8c56 0x344166816690e7 0x1452068c00b00c6 0xb4457642cd825a)) (q (w 0x124c08948f5928a 0x26446ed8960921b 0x25762cf859912de 0x21b443d8ecb10f9) (w 0x1d2437c89c690db 0x292c00e826913de 0x33fc4d6435d86ba 0xc5618a8f0a92c3))) (q (q (w 0x802486c4991219 0x2cfc23f80c3017e 0x11142c140bf854e 0x3c7440884ed0c56) (w 0x259640880f5088b 0x160c744841716c5 0x10cc0dc882a882f 0xe8c2fc8a911af2)) (q (w 0x18d445a89771172 0x1c9c45588a10c76 0x303a415cb5d13c6 0xf7c0958e290f76) (w 0x20ac45b8cf11672 0x194c3d88bbb0fa6 0x22cc454801d0106 0x13fc38184cb1142))))) (q (q (q (q (w 0x20ae78e88110b06 0x36a387c8c70e1d 0x3ba47ca4977810e 0x2d4445a83a31323) (w 0x28c462683df116e 0x7427e8b5d14f2 0x10ac25084950a52 0x1b6474485831aca)) (q (w 0x3c745b98dc91022 0xd3412383609353 0x276c24686e2935f 0xe145d8879f0d22) (w 0x171c4eb88450f16 0x1b8e4eb88170c9a 0xc2418586bb1535 0x15dc32286fe8d77))) (q (q (w 0x22a24e9c9d70fbe 0x19143728a1b9762 0x28760f688a11166 0x1b9432782b911ed) (w 0x2dd415a8e9e91ef 0x287447b86070c26 0x7b42e38e571caa 0x22844598bb30d7a)) (q (w 0x205c29c86871156 0x2a9c4eb8845106e 0x22a247bc70714a6 0x211447b84df0d76) (w 0x228445989d7102e 0x14e434387071156 0x1b5c1b088a891ef 0x287e5a288bc943b)))) (q (q (q (w 0x1efc2c58a1b0945 0x37bc2e48a53154e 0x1ee44eb88370d7e 0x395c72a876b0fda) (w 0x23dc50f84d309be 0x22cc56f85390a76 0x1b5c38388ab1142 0x14e645888bd0d0e)) (q (w 0x17245ba82b71d3d 0x1a1c38386bf1bde 0xca41b2476b8c26 0x1dac35d82b9143a) (w 0x18443cf879d0f0e 0x205c4228aa70c26 0x275c5298e010dfe 0x1c1c45588a11166))) (q (q (w 0x20dc1b2c687176e 0x1c1c26d84df13ae 0x136e29c88b1117a 0x136c4eb89d3188d) (w 0x1a1c38388b10a72 0x274458f44db917a 0x116445788ad17f2 0x162c65c845508b6)) (q (w 0x2dd439184850fde 0x380437f82b90c26 0x1c1c45588a11166 0x2243438bb7116e) (w 0x1c1c36086bd03da 0x251c4f386871766 0x1a1c26d87070c86 0xdf445441ed917a)))))) (q (q (q (q (q (w 0x171c1df86bf0ca2 0x17ec454437d8e0e 0x1c6c3a0858b0b7a 0x1c3c215885b18b6) (w 0x228445985831aca 0x21fc7098cb9056e 0xd9424284dd090e 0x205c41b861306fa)) (q (w 0x132c4eb8e010dfe 0x1b5c3838bb703da 0x7b626d88bd0d0e 0x3a242c0827510b5) (w 0x275c40b85290dc2 0x14cc5ba42758e0e 0x1af46478309115e 0x132c5b184ed168a))) (q (q (w 0x128c37288b70afe 0x198c45588a104ea 0x275c42288370a52 0x1a1c26d81ed0e0e) (w 0x2d1213ac8a9117a 0x22f413a8089175e 0x2260f6852909b6 0x83c50289f51d41)) (q (w 0x1dc69081b283db 0x99438d81a50e82 0x83c72381ed04c2 0x9d6275858283db) (w 0x1b421b2cbe91709 0x1a34385437d8fee 0xf7c38f88c30fda 0x337446d448787c2)))) (q (q (q (w 0x1a5226dc1970336 0x2cc433384dd9066 0x181c61385f119fe 0x1bf43958e27100e) (w 0x137229cc3550946 0x5ac16e44dd9662 0x1dd417c82890ad6 0x193216ec3550dfa)) (q (w 0x33fc29c866717a6 0x201c3938c270be2 0x124437e872b1c4e 0x1c1420083550946) (w 0xf0460b45fb8c0e 0x193417f84010bf6 0x389c393858f1472 0x128c24886fd0f22))) (q (q (w 0x163e303870506aa 0x17ee3d885ed0845 0x1c7c2138015096d 0x12fc28580b108ca) (w 0xef41e185fb0ce6 0x264c4ac88e30f3e 0x201c4fd8bbb0f62 0x36b45cb8ab71c4e)) (q (w 0xd5425184910c86 0x24cc10986070e0a 0x16242e640b18f7a 0x1924058838f18ea) (w 0x2cc43828e27100e 0x190c6d6860709ba 0x238c13681a51266 0x2f52058c99304e2))))) (q (q (q (q (w 0xa4456980b10e72 0x163c29c8b3109ba 0x1cac4c9895911c6 0x12443218dad0dfa) (w 0x181c38283550946 0x36b416e8933134a 0x27e2058c9330c86 0x1ac6d541a586e6)) (q (w 0x30246b889f11d0e 0x285a16ec55f0b02 0x3e1a1c7c53308ae 0x3a121decdb31602) (w 0x15546f843c38ace 0x14e618382de88cb 0xbba20cc4d90831 0x13c2e84567863a))) (q (q (w 0x38421045d18436 0x81412d442188be 0x11a63de84688bf7 0x23ba309c54b0afd) (w 0x136411346498c7e 0x14943c68346844f 0x12fc2f883d9040a 0x1a1c25146678c0e)) (q (w 0x1a565bc8d5a8d1b 0x1b861a98a2d14fd 0x1c1600989b51601 0x2164383c9ed1021) (w 0x1942385c8890306 0x3aaa3b5c6bf0706 0x2c9c22947878b12 0x15d46b484228f1b)))) (q (q (q (w 0xe8c5d084b909a2 0x1e764fd8bbb0f62 0x14b6296842d0aed 0x211a3dcc1871121) (w 0x83c74945178a2e 0xa2414781ec8f7f 0x1efc53088070522 0x384a0f6c6fd16ba)) (q (w 0x1fde14887e7184a 0x25e242dcc6b1ad5 0x12e422e888f09b2 0x1f9455a4891896e) (w 0x110c17d47e585f6 0xe2471442fb8a92 0x15242914443870e 0x1a0e3418846915b))) (q (q (w 0x19ae22a85870cd6 0x223245eca27108d 0x23be26584eb1942 0x84e10983e30be9) (w 0x211a2fac6b1108d 0x2acc423467f8cfe 0x18a631488468d63 0x21ea47bc01d1741)) (q (w 0x380c0c1887b9cea 0x251e44d89490e06 0x17bc50b86dd1971 0x741ef8b5d100e) (w 0x279e620884693a7 0x25120bac175108d 0x27c64a589430d1a 0x13b438780131d11))))))))) (q (q (q (q (q (q (q (q (w 0x285e27f870e93f7 0x286e40885470c55 0xe8449d4a1d9e3a 0x18ac36c894b143a) (w 0x744548f1d1022 0x185c4228ba28743 0x14dc00e89d70ad6 0xd6c08e83bd1276)) (q (w 0x204431586d91296 0x316a50fc8a91e3a 0x2d8c704857d0856 0x323c37285290a7a) (w 0x25244f8868711da 0x25945b9888d142e 0x29e41468909038a 0x272c40b8845147e))) (q (q (w 0x275c5cb856b1d1a 0x211c50f894514a6 0xd6c08e89371192 0x204431586d91296) (w 0xe8400e88a91e3a 0x7d43cc8a9c838b 0x37dc25d8aa10b22 0xc7417280bf054e)) (q (w 0x3a450989fc83eb 0x2fdc4a181f51212 0x2dcc08f8b9714f2 0x1b6450b891f0f4a) (w 0x18ac40888a9038a 0x7d600e888d1e3a 0x7d40bc8a171351 0x3c74315881109fe)))) (q (q (q (w 0x204431589fb111a 0x5e44d441f59e3a 0x29e42fe81d685cb 0x745ae8b971462) (w 0xb946a0899086b7 0xd6c31d8b5d1462 0x3a242c185290856 0x1c3c5b989fb111a)) (q (w 0x7478e862b1022 0x19441c18a5c85cb 0x275c40b85c70866 0x1b7c371435b803a) (w 0xdfc3b289db0b92 0x205c52989cb0702 0x1ada1d0c01d13ae 0xe14184830b180e))) (q (q (w 0x1a4c4ed4309803a 0x1e7c18483831662 0xd6c1d088210a66 0x275c3c58817108a) (w 0x280c45088ab1166 0x2422184c01d02f2 0x250c72689a31072 0x25143738ae50d0a)) (q (w 0x11c3e5430b803a 0x20e44fe83b90032 0x1b7c726890901d2 0x115449f88c90d0a) (w 0x2dd435e4019803a 0xc2c1b18019175a 0x205c4228a790a26 0x2e5c22a84571396))))) (q (q (q (q (w 0x247c30b8a5313ae 0x7144a2811f0a6e 0xc2445488c9126e 0x1e941fc89e916e6) (w 0x1c0c36c8b631ae2 0x132c27b84ed111a 0x3c74408862b05ca 0x10a200cc01d03ea)) (q (w 0x5b409587bb181e 0x75c6788b3907be 0x2d745188a5314b6 0x11e00e8b9714f2) (w 0x178413f882b01b5 0x13fc5b183f9082a 0x3a2400f84170a52 0x22fc5b9888d1b66))) (q (q (w 0x5e436c83bd13f6 0x3c7400c844f1022 0x18d402342e58c56 0x160c2658b6307f2) (w 0x223449f88c9089e 0xef45b9853713f6 0x1b643d288a90032 0xb9478e88110c56)) (q (w 0x60008a248033 0x3362023c7b91111 0x24ba172c27b04fa 0xc2649a892d0d8a) (w 0x247a185c08501b5 0x743d741c5838a 0xe8600e89ee86c7 0x744d083271359)))) (q (q (q (w 0xee60c187f0864f 0x65c0cc81950edd 0x105e00e8a32877b 0x21d227bc0891171) (w 0xee42e2453d8306 0x17164cd89a08afb 0x36c20bc083082d 0x11743438cb88b8f)) (q (w 0xd5419a45c9803a 0x18445d645e1825a 0x14522fec01d0a6a 0x1082308c12b07c2) (w 0x1c444a24421824e 0x1ade61a84248d27 0x378a36fc0831dd2 0x2145c7470f86d6))) (q (q (w 0xa441278bb48e23 0x211a127c01d0fce 0xa74423447588ea 0xa861508846853b) (w 0x211a151c2a3108d 0x19f442346a38d46 0x1a0634088468cfb 0x1ab22c8c591108d)) (q (w 0x198c35746ad8cc6 0x1d9650488468d5f 0x211a33bc677108d 0x19d4423467b8cf6) (w 0xe1600e83848ceb 0x211a241c6630905 0x1a84423469b8d36 0x1b0600e86c08d43)))))) (q (q (q (q (q (w 0x1af2361c01d0d85 0x7435f46bd803a 0x11b623688468d7f 0x1202238c471108d) (w 0x11e442344818cc6 0x193e00e864e88f3 0x1ba2325c01d0c95 0x7432646e9803a)) (q (w 0x1b9600e86e48c9b 0x1b9a2bbc01d0aed 0xa9c42346e7803a 0x1a7634e8846854f) (w 0x1942154c2a9108d 0x2bac4234651803a 0x165633185948edf 0x2bfa3ccc6631595))) (q (q (w 0x2fec42347af8cc6 0x20ae5c888468fe3 0x211a450c01d13fd 0x2c9442348b397ce) (w 0x20e600e88389323 0x2b82338c671108d 0x198c631499b8cc6 0x20d600e88349347)) (q (w 0x172a4d4c01d13b5 0x22c42345cb803a 0x1bf600e86fc8117 0x1a5a4ebc01d14a5) (w 0x28344234697803a 0x27a63318be093b7 0x32324f7c6631835 0x198c5ad49fb8cc6)))) (q (q (q (w 0x282654b884693ff 0x323a506cc33108d 0x741d44a138cc6 0x287e3318cc08753) (w 0x340a512cc43108d 0x33944234a278cc6 0x28ce3318c9a945b 0x330a51fc6631939)) (q (w 0x744f24a478cc6 0x292600e8cb893cb 0x211a529ca75108d 0x1d5c4234a0f941e) (w 0x29566fb88468eaf 0x211a52ecb6f108d 0x63c42349f993f2 0x298e6b38846831f))) (q (q (w 0x211a532c66315e9 0x33e44234a719c3e 0x15ae00e856a94e7 0x2dea4dac9b5108d) (w 0x198c6584a75803a 0x29ee3318e7e94ef 0x211a53ec01d15b9 0x1d0c4234a819d16)) (q (w 0x2a1675b88468e87 0x211a10ac215108d 0x11fc4234a8798ce 0x2a263318bf088ff) (w 0x211a545c01d1d25 0x7475f4a8d9b26 0x2a4e00e8d08951f 0x297a54ac01d1de5))))) (q (q (q (q (w 0x7430a4a5f803a 0x2a5e00e8b988c2b 0x277a54dc01d1e89 0x7474649df803a) (w 0x1dee331877a953b 0x3b0254fc6631b81 0x3db44234aa98cc6 0x4be00e812e955b)) (q (w 0x17fa21cc439108d 0x198c21f45ff8cc6 0x170e2e18846887f 0x211a559ccbb108d) (w 0x2d9442345e78bce 0x4e0098846956b 0x211a55fc01d1a41 0x3e7c4234ac198fa))) (q (q (w 0x91e12388469587 0x211a564ce35108d 0x7430b4acb9e1e 0x35e00e80d68c2f) (w 0xac23b1c01d0ec5 0x2ca442342b18cc6 0x2b4e3318b4e95a3 0x1f8a56dcf47108d)) (q (w 0x7401347e3803a 0x11f6331847c804f 0x211a56eced9108d 0x29fc42346598cb2) (w 0xabe33182ae94ff 0x1d7a364c6c9108d 0x743f3475f803a 0xf9600e83e48fcf)))) (q (q (q (w 0x211a56fc01d1d79 0x74421465b8cb6 0x27f600e89fc9087 0x92228dc6630a35) (w 0x198c2bd42498cc6 0x80610088468af7 0xfca2b4c569108d 0x198c13943f38cc6)) (q (w 0x2b863318c8284e7 0x1272571c6631889 0x2ec423449d8cc6 0x13d627a88468177) (w 0x26123d1c01d0f45 0x198c28849858cc6 0x146628c88468a23 0x211a498c931108d))) (q (q (w 0x257c42341438286 0x2b9e00e8c1292bf 0x3172475c01d11d5 0x7460a4aeb803a) (w 0xaae155884695eb 0x211a0e0c01d0381 0x155c42349af935e 0x6960d288468aaf)) (q (w 0x3bc2282c505108d 0x100c4234af7803a 0x2be600e8f4e8807 0x163a355c01d0d55) (w 0x198c4ae458f803a 0xdf61be884692bb 0x211a1a9c353108d 0x7452244a5894a))))))) (q (q (q (q (q (q (w 0x1b8e00e86e2948b 0x3dc2243c01d090d 0x742b64aff8cc6 0x137600e84dc8adb) (w 0x211a42ec85d108d 0x741c740bf817e 0x2c167be8846871f 0x211a2e8c6630ba1)) (q (w 0x7434a4b0b96ce 0x1dae00e876a8d2b 0x211a370c6e1108d 0x743ce47058e0a) (w 0x14b600e852c8f3b 0x7b23dfc01d0f7d 0x743fb41ed803a 0x198e331885a803b))) (q (q (w 0x211a3fbcccf108d 0x7d4423485b9e42 0x3f607e884683eb 0x28f200cc019108d) (w 0x2fb44a14847936e 0x275a4dbc93b123e 0x24ea51ec2e10e4a 0x1afa587c9410622)) (q (w 0x11bc3d74b118d0e 0x132c3684b13898a 0x9f413d800c963f 0x2c8e14888a084f7) (w 0x2c9652185891cc9 0x2ca64b684d312f1 0x2cb637788450dc9 0x24aa599c6ef0f15)))) (q (q (q (w 0x1f1259dc92d13ca 0x1cac1468ead057a 0x5240b34b3f8dfa 0x6bc3aa4b4199c2) (w 0x18b63168b34835f 0x1d5648482910af5 0x26a259ac29111d5 0x8ba5a5c6810d0a)) (q (w 0x194c3e98a2f1d2a 0x147c24989fa845f 0x2d4627f87fc969f 0x1a1c47689c90dc9) (w 0x22140bf89089393 0x2d563668ca0910b 0x2d5e48881871211 0x2d5a5adc10f0141))) (q (q (w 0x2d7643188850db2 0x2292599cb330709 0x39d45ab46798cf2 0x8fc1bc46798cf2) (w 0x2d5e1638324914b 0x218a5afc08313f9 0x13fc42d46798cf2 0x19e633c888490c7)) (q (w 0x19f2442c2870d01 0x152c009467d88aa 0x209c20886f696c3 0xfa46f8482786e6) (w 0x17040dc876287d3 0x278c52141b984ca 0x22d40c689408ec7 0x1d603a8a5e831b))))) (q (q (q (q (w 0x22825b1c2910f89 0x173c34c4b658606 0x1cf4391882f0ffe 0x2d522e7c2f905fe) (w 0x3b6c44684cb01aa 0x3acc3fb89071b76 0x399a3fbc375006e 0xa8c3404b679452)) (q (w 0x1bac5b3845508ba 0x20b429487f70c36 0xdc487888d0aaa 0x158c38a8a070f42) (w 0xa06140881c8547 0x3c14186570149 0x361c01b82a30502 0x1c50387150f42))) (q (q (w 0xa8e78e85610016 0x846bd84f10d8d 0x56c031806f1062 0x18dc31a8d27014a) (w 0xdc78e85550546 0x186e0c38a070e2a 0x115c3cf87bb0e41 0x1ec45dd81270256)) (q (w 0x194c51b8b67085a 0x399c44687f507be 0x1c54265863509e2 0x24dc49f88c9076e) (w 0x6fc37c4657830e 0x1dd407f82df0756 0x197c1eb86fd0052 0x2d7417b8eb301aa)))) (q (q (q (w 0x195c76481190226 0x34f40668dbd1c06 0x186c13f828301b6 0x20b42b18529030e) (w 0xdc14082a30aaa 0xa678e8a070e2a 0x18c08980f311a9 0x3c5441e43d782b6)) (q (w 0x334164816101e6 0x7741418e2506ea 0xa042aa83d71a4e 0x361c0148715006e) (w 0x158c1518399140e 0x19b20eecf1d0ac2 0x36ec75980ff0cbe 0xa0c7128ec90592))) (q (q (w 0x3c7401b82810546 0x44c01088d487af 0x349c052815b00c6 0x1c5401b81dd07ae) (w 0xe645038d870052 0x3c742b085630546 0x1bac42f8a088043 0x1984081897f00de)) (q (w 0xf4c2658637014a 0xa8434041dd8c6a 0x3ce409686a3124e 0x194c5dd87d315f2) (w 0x22340ee82831c4a 0x18d42788cd71cce 0xa0401480210996 0x20b41cc8d87006e)))))) (q (q (q (q (q (w 0xa8c2948a070e2a 0x3c742b185550ac2 0xa612789fc8043 0x776408855f0e29) (w 0x343a127c11b02c1 0x1b540ee42a18702 0x99412a41dd8c56 0x5bc73d871b036e)) (q (w 0xda411882528547 0x19ba197c32f0572 0x29f4103858b1c62 0x1fb43c2832f0666) (w 0x4940df81bd0e3e 0x2284170812902da 0x1dd453082910052 0x275c55386fd0e56))) (q (q (w 0x342c688866e8053 0xa8c3f682b9057a 0x1f9c103820d0e3e 0x37c0b588eb153a) (w 0x1dd4553802901ca 0xa4437e89d714c2 0x3960ee8f1c8053 0x176a0c6c18d12fd)) (q (w 0x1a1444241dd915a 0x11642488a488547 0x5761e0815c857b 0x252a197c9f11291) (w 0x2b921b4c36115e6 0x4c2bf43d393e6 0x11662a58d8887af 0x12d22b0c26b00e9)))) (q (q (q (w 0x1740b145db8d9a 0x37cc329405380a6 0xda41b0891e80bb 0xda60298f1c86c3) (w 0x252230dc69b1611 0x4a113c889044e 0x3544fe46578906 0x195a336c0830cc3)) (q (w 0x582351c3970aa6 0x2ffc64946c7819a 0x14e236ac3970726 0x2b41a2453981ba) (w 0x2f7a056c34d06fe 0x154428246eb8e62 0x12d422a88bc8a0b 0x194c4508bbb050e))) (q (q (w 0x3ac25b455181ba 0x185c2898d69083a 0x1f4c5dd85730862 0x1adc213441d8ca6) (w 0xc5c6fc84ba8ae7 0x1ec471441b18362 0x194c3d884428d6f 0xe343438a488887)) (q (w 0x83c56f47858716 0x1eee1c6838901b6 0x1adc32947f79242 0x110e22180da8d6f) (w 0x20764a88187126d 0xb3242fc63512a9 0x16aa166c38b0712 0x18e447881bf0ec6))))) (q (q (q (q (w 0xe341c3863712a6 0x21a44ec8950910b 0x24dc0fa8183030e 0xe241c3883483eb) (w 0x153416648ad8716 0x191431e8804859b 0x28c440385a50846 0xe1c4eb8a4315de)) (q (w 0x254c221838d0712 0x3c9a322c88512ae 0x26e421189510856 0x1912442c389070e) (w 0x12fa322c4430c7e 0x256c4d789570ed2 0x14a42a4854b0c6e 0x242c49b838d0712))) (q (q (w 0x623b4c9550c8a 0x2b443fb48bd8276 0x1da445e852500be 0x18ec4aa86451216) (w 0x2d1c09e80188ed3 0x242c3dd8921054e 0x1da431d89550c8a 0xc3444547698c7e)) (q (w 0x132c43486c30db2 0x256c4428423086e 0x1ec456b8837097e 0x16f43fc87f31386) (w 0xe341c483870c3e 0xc3631c8957126e 0x152445986051009 0xe341c484bf12b6)))) (q (q (q (w 0x2b5c27e46c392aa 0x255418689590d86 0x1da44a9863912ae 0x159a186c4430c7a) (w 0x1cbc445895901aa 0x35f452d84d509a6 0xe1c4dc84350f5a 0x1914485838b0712)) (q (w 0xc3440e44d5929a 0xe2c1c48b4c861b 0x1b0e2cb8a0e8acf 0x253418688ad129d) (w 0x18e43fb885e8ed3 0x18e41538a2a8c73 0x1454298811b1156 0xe2432987d30a1e))) (q (q (w 0x242c186894f0716 0x256a298c9510c8a 0xc344a785310ace 0x1da43f2853192a2) (w 0x17d45908bd68acf 0x40c32d86b10026 0x159c31c82a70c6a 0x242c31b87690a62)) (q (w 0x802298c30d0c8a 0x13f406a8a79020e 0xe2c1c4838700ba 0xc344a786451216) (w 0x254c2c88954820f 0x278c403861f097e 0x2a3408d85150fa2 0xe341c483870402)))))))) (q (q (q (q (q (q (q (w 0xa9c29889570716 0x7d44ac86451216 0x159e186894f12b6 0x159c07a817f1115) (w 0x242c49b8107129a 0x27742b441078c8a 0x191448580f501f2 0x1744a640f9820e)) (q (w 0x3541c5838701f2 0x159e2db899081f3 0x1e246f38371048d 0x7642b382ab150e) (w 0xa9c17781f1020e 0x191448580f91322 0x108c3e389508557 0x277c3d884cb1372))) (q (q (w 0x254c30f85bd0ff2 0xe241c380130556 0x7d44ac830d071a 0xbbc17b8991036a) (w 0x191448582a701f2 0x393a0fac53112ae 0x27e41238951009e 0x7d405f836d09aa)) (q (w 0x41c2988957061a 0x264415382ef03e2 0x3e6322890b01f2 0x248418682cd129d) (w 0x344c27e40f981f2 0x41e07c838b071a 0x255c25987e51299 0x256c4dd861f0d6a)))) (q (q (q (w 0x275c3c28bbb15de 0xe341c386531492 0x254c07c881d0716 0x18fc22141f592b2) (w 0x1cba0fac1f50557 0xbd436580d509d6 0x16ac4dd81b50b76 0x2eec143868515de)) (q (w 0x194c0838a4913ae 0xe341c382ab12a6 0x7d440e80f90716 0x206207cc6451216) (w 0x180422941078362 0x2cac36c88270b02 0x1a1464a41b18abe 0x7d63e288a116aa))) (q (q (w 0x22155c70f1591 0x19b44c842cd8bb2 0x2436181cf01b6 0x2202166ca55059a) (w 0x2acc23f884102fe 0x4f409a81db1196 0xdbc16682a70272 0x46c4fc81a506d6)) (q (w 0xb362888938834b 0x148a17ac54b0b09 0xee2186c46b0bee 0xdb638a881113da) (w 0xf1a065c46f0195 0x392a1b8c565092a 0x98c62a438791ee 0x21f2119c23304d2))))) (q (q (q (q (w 0x6040be898913da 0x1ec389417d9eb6 0x19fa03dc0f90102 0x2aba0c0c2870d0a) (w 0x143c28a804318d2 0x135c26788c314ea 0x235a131c0f908ba 0xe260ca819b1c0a)) (q (w 0x267a1c5c7630b4d 0x3e45f7438d87ca 0xa6e14d8e588887 0x13b479d81fd0229) (w 0x3a445041fd8192 0x38c40e1871e88d7 0x3e40748bdf05c2 0x13563af8a048967))) (q (q (w 0x14c606d85119342 0xf1a2b2c12f1305 0x97405343c781de 0xe0c15045678856) (w 0x15a62858b828543 0x164632987b10ae5 0x6fc29c45ab8856 0x226473a87ce8a73)) (q (w 0x28d22dbc94502fe 0x16dc3e045d98a52 0x36e42ad85808b6f 0xaa61548a008ab7) (w 0x213a2fac479018d 0x3e440f463981f2 0x196e07c87188c8b 0x1c7a001c0f90005)))) (q (q (q (w 0x3e4390466d81f2 0x150607c85408d6b 0x1e7a1c8c0f90721 0x3e439f46c381f2) (w 0x1c4e07c87128e1f 0x208238bc0f90e2d 0x3e429f471981f2 0x1c7e07c8bb88a7f)) (q (w 0x2a2a390c0f91629 0x3e403b472f81f2 0x1cfe07c8e7a80ef 0x39a23afc0f9162d) (w 0x3e4099476981f2 0x185607c86148267 0x2362098c0f90261 0x3e43f1478581f2))) (q (q (w 0x1ce607c87388f13 0x163a3cfc0f9130d 0x3e435d458f81f2 0x1b8e07c86e28d77) (w 0x7b2243c0f9090d 0x3e43df41ed81f2 0x1efe07c89c88f77 0x2b42014c0f90051)) (q (w 0xa8c45040f9834a 0x195c6a341a59352 0x195e7638e848547 0x159627984ed0ac9) (w 0x18aa3e0c45500b9 0x24223e2ca0711fe 0x148a3e3c91f153a 0xbc20647d188ea)))))) (q (q (q (q (q (w 0x1f962768b268fc7 0x293435383991eb2 0x12960be889f094a 0x11e426284ed1eb1) (w 0x12960be889f094a 0x3d640be87e5113d 0x61c73989888fcb 0x227c4e8894b0f4a)) (q (w 0x130a3f9c7e502fa 0xf441e28f3b0906 0x3e2c2a58bff0ab2 0x61445f89890afe) (w 0x27443f9887d02ee 0x12943f2817d113e 0x5f609d88a282ef 0x228432986691861))) (q (q (w 0xc1e18380dd15ea 0x12961818b590d81 0x156650584ff1a2d 0x25044a2874f10cd) (w 0x2e0c342867c8cd3 0x12419a467d8f26 0xd7c4c140498666 0x280c3e7818702fe)) (q (w 0x1b1c13d4335928a 0x107620e887286bf 0x1f0a360c7130e35 0xdd404d46c7810e) (w 0x19e204dca5105ca 0x13e408c474f953a 0x18c41841198642 0x29447a980a30bae)))) (q (q (q (w 0x361c2b78a070d8e 0xcca2ebc56f140e 0x1c943958e0b06fe 0x1b1e14889d70dfa) (w 0x194c3e983df0e75 0x1f0e06a82e08e77 0x1c3e38787b50881 0x5b465085711469)) (q (w 0xe8c53a47b582de 0x24ec096891e8fcb 0x1fde29786fe8fe7 0x1fe6079802f0591) (w 0x175a402ce011c05 0x14dc04445d784fe 0x28f229bc6b31c02 0x27fc5b048199a36))) (q (q (w 0x13dc45f481d97fe 0xe6c04285c689ef 0x2b8c2ff84c9034e 0x29c2158407163a) (w 0x13c44e8806d013e 0x1cfc4fe4407806a 0x1a9607986a48b8f 0x6f438d87690b8d)) (q (w 0x9541068207036e 0x83637e8a6104a6 0xce27880f30065 0x13564c084d5124d) (w 0x171e33c8a5f1efe 0x1cfe0528413013d 0x13b440fc9ed0af9 0x2742410c0190eae))))) (q (q (q (q (w 0x208438a8a070fc6 0x1f8e58287571586 0x377418784f10e29 0x1f8e00c87570fc6) (w 0x1c5478e86a7061d 0x208457885829043 0x373a413c5811043 0x106c302864f1aee)) (q (w 0x8c62882b10a3a 0xc54004464f804a 0xcd431a8283004e 0x8c07982b10c9e) (w 0x9043778817004a 0x2984628851d0836 0x1f8c2798e030dfa 0x97404380db027a))) (q (q (w 0x29c41080a100de 0xbc78e89d100da 0x9e4138a070e2a 0x106c013865f1019) (w 0x13cc4108c510a3a 0x274403680a1014e 0x281c38a802f1e3a 0x1a340bb4027904e)) (q (w 0xfa41b985b51cce 0x1c540798f1d000a 0x34cc7d043e9869a 0x1ec445184d507b2) (w 0xfa44528653166e 0x33411f80090506 0x36c0138a9902ce 0x29c037808704ba)))) (q (q (q (w 0x2744701806d0142 0x20843f184f309e2 0x1c54503802f1e3a 0x8fc0044027904e) (w 0xfa6053816703ee 0xe6400483ad1555 0x2821d6c06d00d6 0x45c06783ad1b32)) (q (w 0xbc01387f90226 0x1c5478e8a0701e6 0x160c5034027904e 0x160c38a451d8b5a) (w 0xca28ec51d0b5b 0xce2c28bff02b6 0x45c08980cf0759 0xcc503802f0ff2))) (q (q (w 0xce28e85ad01e6 0xce01985831e39 0xc543528b5702d1 0xa041418009019a) (w 0xbc05384f301e6 0x281c78e89d100da 0x37120adc03309da 0x1427a814907d2)) (q (w 0x21c0538285000e 0x281c78e806d0142 0xeb60378a5e850b 0x18c45028c291dd9) (w 0x19d420d8a610482 0x16e473383f70dfa 0x19e41d687e10c76 0x1a8c0ad880d050a))))))) (q (q (q (q (q (w 0x1c0028c510bfe 0x8c03784f3004e 0x36c053825d004a 0x1b401780a1010e) (w 0x13b45038f1d13a2 0x207c38a40278066 0x9e01380339022 0x18ac2768bff0afd)) (q (w 0x9c1e8857d140e 0xbc3838714810f 0x207c4084087810e 0x2ffc1518c8a82b7) (w 0x1c067857f0a96 0x56c27680f30226 0x34c2bf4285810e 0x13b41648113050a))) (q (q (w 0x21c003815b01e6 0x19ec1a18b4081a7 0x399c1f986030eae 0x1437b81771472) (w 0x104c2068bcd0856 0x8fc79e825d0822 0x1fe408b81f70012 0x366435383990e7e)) (q (w 0x44c0678d87066a 0x3c7438a808701e6 0x1a8c0698a07004e 0x1c3538bcd0732) (w 0x21c0798113019e 0x44e0698f1d0e2a 0x36c142c08314bd 0x19e4066800904fa)))) (q (q (q (w 0x3c7438a8bc30222 0xeb63f0825d140e 0xeb416381f70011 0x941d8873f047e) (w 0x44c4e880f3010e 0x960698a070e2a 0xeb60698c6d0e29 0xe841e8c3831279)) (q (w 0xfa62de870d0f02 0x3cc215800502ee 0xcd42798e030996 0x1c5408984e71b0e) (w 0xfce01380d3140e 0x240c71183df1ced 0x8c2f185b90b0e 0xde439f81ad00de))) (q (q (w 0x399c0668607114a 0x10ac0a4863b02c6 0x13cc1e68f1d010e 0x139c6c383350826) (w 0x1f840028177140e 0x26fc20886f107e6 0x27440128007004e 0x34c38a80f30226)) (q (w 0x8e31d8e66800f 0x1c56180258d1a 0x1bc40bb83f30fc2 0x380c4df80f3000a) (w 0x274420889eb09e6 0x44c2738d87066a 0x34c0138a070e2a 0x20dc35e4007869a))))) (q (q (w 0x74c2dc85bb0dde 0x44c2798e030996 0x132433a80d30e2a 0x245d987e10762) (w 0xb3c58c86ad06ee 0x3cc78e80070d0a 0xcd42798e030996 0x1c5408984e71b0e)) (w 0x1e01380d3140e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,1805962143481282566),(3,118210185085063),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,121510666362994),(12,1278066),(14,66499000275189672045895722),(15,1085491219751206977),(16,139104395985117),(17,15503982698),(18,69823730787106338311643196),(19,14430109831),(20,20605366691575290357543055277374586908),(21,8486497689285307326664),(24,824251650810216583),(25,1761432),(28,72845750544066088493457553),(29,1121499123834839191),(30,896308694488260742),(35,15033630744),(36,1414163272303001611),(39,1139534413333717165),(40,792727552393306248),(41,990903528989032587),(46,47834259308566),(50,616559730283776518244101374091),(51,1008927275360616587),(52,911200040096166724809433808943),(56,827018908129600988872463540271),(58,463901001410535441),(59,1823983689890152463),(61,1751926095852224527),(62,64473683330876377718920003313610309666),(67,14429528199),(68,9150287690829002579996),(69,9335020892325443477618),(73,12618090917005437362198),(77,626464158510017479865403580513),(86,93698650796019504145473591),(88,614088988508747883508341940279),(90,15436218470),(91,1121523313090437255),(92,1139547610023633080),(93,102816619323506),(94,64986515114354248252702858),(95,8338910223695779127410),(99,64987511238522682488291475),(101,64987621918987124745617555),(104,544757696146978173362172469387),(105,15101255815),(107,8855473083357954695210),(109,1425454),(114,16980353180),(124,842273747042017394),(125,1121498024188764299),(126,824258247879999602),(129,15705358563),(131,9187320822454533054599),(137,14497276039),(140,9187397375950341701768),(144,97318390079534),(145,111230030490288337657004079),(151,9150666050926625734753),(152,14942272559708702466054),(153,222846737750257574251306500102),(160,986391134678147211),(161,995413728706117746),(162,66498963705999737037684882),(163,76171182126842491328790570),(171,8486515705333084250312),(173,15101255832),(174,13208332681419567013961),(175,1360149214235320362),(186,1035946121862733938),(187,1135025313664811132),(190,986399382491603083),(192,124252666609715),(197,9187577553474769576146),(198,126458870857830),(199,842274297670320242),(206,1080966727188471920),(207,94018043199622),(208,98416089710726),(209,139103322177693),(210,63473070155292609173970966),(211,92918531571846),(212,95117554827398),(213,99515601338502),(215,9335174029561080242357),(216,1139534413333504153),(217,194621209362531),(220,4169428075403597389838),(221,11437526317883373985814),(224,463903200903553035),(226,12483526720),(227,10847144907794660253702),(228,10847144912192706764806),(229,100616656707630),(235,15704752234),(237,1022419930287661190),(238,139102919475354),(239,1035927981128999046),(240,1504264402646474766),(246,309519165923802806174831992866),(247,100617193595030),(249,1035928528602734689),(250,616528899539132577154924429334),(254,68010010214469245141696659),(255,136905573990569),(256,842273745968218226),(262,247605841542291432440259166222),(265,1630361895557357579),(266,76473745650164369412464754),(267,1008903083084841096),(268,10994736881380184383498),(273,103371201177185291808202822),(275,9150269655536751869974),(279,2454456318477612331858069003911174),(281,307042075775556668590215520290),(283,128452353101016640017219596),(286,11437373171306787553299),(289,76170444040882567483965588),(291,846779546564911218),(292,9187460449436949430387),(295,846763051541692443),(296,11142342363015744405542),(305,3858483556694910338239653052797115670122872838),(307,1080943079768596527),(313,8707921661414691922035),(314,136904298914000),(315,2028399432408039214169089823227920),(316,2271877482961575959455378239143952),(317,810745251450986635),(320,8892267487368790024328),(322,56628540211247),(330,2312447264809442618846977190068263),(331,8855473083357954695207),(333,6863017558367844589683),(334,100617462112370),(336,777520040665282849765950103599),(337,995415378645115026),(339,102816619585650),(340,828762947018973298),(341,562081301574764766021884788850),(342,950361788171845811),(343,1103481976277581939),(344,1044962120431878259),(345,123709488234649),(350,517967839459205205),(353,12766200861172085293082),(354,139102986346675),(356,972877035583225992),(357,1116994974383554617),(358,8634058128870299140122),(360,131951059410991),(366,76473413581746696365514897),(370,810745251450986593),(372,1630361895557537869),(376,1139547610560602313),(378,1013430327178821789),(381,139104395993307),(384,67707852753721205614714937),(387,4464630028179209642009),(388,76171182126821592487378992),(389,79724190720046),(390,1035948325248606362),(391,121510733349021),(392,13355960682153648021546),(393,2434136759790973803798492227059736),(394,6752323568832181616776),(399,1540297598853333017),(401,11437499272096353927190),(403,76171182126839185881825367),(406,1666466566462398514),(407,76171477301774759091503164),(408,123709554401361),(410,1966192),(411,119859250954267),(425,1139547609688113266),(429,544997683224977473),(430,74962256289213454383325231),(431,3813531289156718643737033710862475),(432,138550948626493),(433,11806425149670160793647),(434,1035946675981140177),(435,2515266397298923014271456770277404),(436,1008927276434358411),(438,14429651009),(440,76170591772482038731997334),(446,616567892599378012461369319538),(450,1441187618913452080),(451,8486186869434104684566),(452,196828017123363),(453,57181517660198),(454,76170812655968332265775191),(455,563008783401017429),(456,1805998431794724936),(464,62129386946608),(468,517970588104065111),(470,118211594469511),(471,1612345298024603689),(476,10201727041),(478,247723820377620494),(481,136905372737755),(483,8154429269961918849171),(487,119856431841345),(488,123151745228849),(489,563012083009683516),(490,61149599567608199656656304343408771119),(491,1013429777423065202),(498,563013182521303127),(499,12175328519691929477130),(500,67704458129435345403183184),(504,128657491894475),(506,1053953923772194957),(513,1058472916428152946),(515,295400821059883867332286608395265780097139),(517,130306826453197),(518,923349533773119624),(523,5369282607),(524,12618117929805699014681),(526,20771641853318680032148778686391533594),(528,12766687287315840819219),(540,1017933924591100018),(543,69521278376613707965841523),(545,247614305093047990154204168202),(546,14429683862),(548,203417369329699),(550,1035946124077547667),(556,1013430326775996573),(562,1139531115805499549),(563,34458149440711615975153682),(564,1010262439420710375717817466898),(565,47832514355250),(566,118211795902578),(568,120410819158130),(570,120410953375858),(572,118211661160562),(573,819738700904136727),(574,69521278381151396816289907),(575,8338910223695174844530),(576,963886882650996851),(577,981901281160478835),(579,170160293181962034983775755310433935966214),(581,111829881547431942942285874),(583,990878239617548315),(589,136351656902713),(590,9335156006915562758259),(593,563013732679901244),(594,7626953570371634206016490975977494),(595,73752592536779443454320793),(600,15827698274045075341326),(601,51509958133631061579194132508990128138),(605,1121499123901980838),(606,73752592532275843088703636),(607,13356005721448725102666),(618,70730425426523139070091278),(621,199027308847139),(622,170161124192880507379636556270046649131042),(624,2332724718724998253256490438705158),(626,129665780637790831972638742),(631,102265050898490),(634,842273745229897842),(635,9298276037809067155484),(636,136903761952921),(638,416),(641,9150634522432981614804),(642,76473745564589931191795826),(648,72544182757539843632652302),(651,9335174026812032729202),(652,9335173996571838972018),(653,916146359718113035512694964274),(662,1585320401255989325),(664,72544183036792158325964814),(667,47152719195987749615919164),(668,93696215596118192817561625),(670,128652524994625),(671,247617025508246573941046968348),(672,307039356319764441765379637276),(675,123709756219537),(678,347),(680,626472919716927443170583044121),(683,1139527816330846322),(684,1135044009858662465),(685,139103322169552),(686,842269349062525062),(688,508963386433069073),(690,594280740098465675654537986160),(691,653098920910135345),(692,103366958025214777635823691),(693,32989308665882),(694,37782879758955350617096239),(697,6774572423133787505701352387002382),(699,1585320401323098192),(700,100953940049993600305070094),(701,8634112118189757825074),(702,1245328),(709,194620672491619),(710,194621209395299),(711,170161124172583240076370522944585802842146),(712,247615514129584102970457473038),(713,157241839927318),(714,15436898419),(715,1859759),(721,563013731606028348),(724,37783101309053013345042446),(725,517489162924478601401691422734),(728,1049465721267609810),(729,75264229494199290384801945),(730,16107962480),(731,16107970672),(735,1360149214235320358),(737,76171477238698530349047922),(738,9150666053128802877545),(739,67706708906922565697921038),(740,4612231017210795745367),(741,931039717331005828323848421448),(742,297137347494716228791800496162),(743,276899572657911084732245871725231149004965029429477410),(744,9335065914029274144883),(746,1540347077950373975),(747,8892285502866072936545),(748,995358745675096090),(749,48384350765078),(751,1139531114798792861),(752,11585118278275161350194),(755,76471457997163812218822770),(756,1085481871217631337),(762,64986330538815023928729714),(763,126458670014677),(764,1504258906229702670),(765,792729752825872427),(766,563013732679770189),(768,132506251927705),(776,190221619183627),(777,123709756735645),(778,63140865388219903370051416335550390344),(779,50583642456090),(780,13429788193594314154028),(781,76473745650164371560136818),(783,13208413754460270772294),(785,7261716727097430492021553269448794),(786,130307229155533),(788,75264635300050911911919730),(789,1278096),(790,9335151492319476555933),(791,9298240007368015487118),(796,264949393471234821048244518918),(800,91277847448039477437923375),(802,14942407690241203429452),(804,15502671918),(805,1657386792527921232),(806,1657386792527921200),(808,1657386792259289136),(809,428),(810,8892253978219175354504),(811,136905372737693),(812,1139547610090717298),(813,1787947744971800582),(814,8117274542246364078220),(816,10133651470),(817,626472622134709627167687671923),(819,7708211984171665776226566818062434),(820,12323506031602050981952),(821,97863179329587),(822,1823976541990764550),(824,9335133493865563725938),(827,134705409581170),(828,1490998),(829,124808731189362),(830,7627032830268672713277070407041111),(831,134155586650226),(832,134154512908402),(833,124258908258418),(838,4612231017211802509372),(841,108207716328559133046915136),(842,58829979648070),(843,931043344219167655751412547668),(844,921139219441970303187357696050),(845,139104933027954),(846,136905641074802),(847,8634112174271494750222),(848,139104664330354),(852,9335174029561348718773),(853,3948067150367910387726),(855,1135041810500321395),(856,124259109585010),(858,1841990940500246534),(859,4966629423),(860,121503618965592),(861,34714767393886764328940354632340517085829843591202),(862,1693419988130267224),(863,1693419988130267192),(864,247603725516224686323537100806),(865,1837523629186318408),(866,563012083009724464),(867,4243043903368260304918),(868,9335174009766783688818),(870,343),(874,132506252320925),(876,139103321661585),(877,1035927974148694058),(879,6774572423133787505701353259548690),(880,9335174024612942643314),(881,170161290326085189071339062072786997805090),(882,1711436585663037500),(883,1711436585662906428),(884,1711436585126035516),(885,767597786022712930382746411058),(886,9150620989088540139584),(887,413),(889,247615514129579597174357114895),(892,15435874401),(894,432),(895,563016481593196636),(896,262473513392659557448776220682),(897,16644276344),(898,1013431426623348850),(899,123709487775889),(900,8080516178032161120403),(901,123709487775768),(902,4612231016111619711064),(903,277328795487568756363026300944),(904,61057211016662830317445259),(905,1751918947952836614),(906,1835160),(907,1769933346462318598),(908,517282369375258677201055587897399489036322),(909,14315123789751604543522),(910,2312442300355490579888528234397714),(911,1824007879146037254),(912,299613227610234533879222730786),(913,15089887040847405711394),(914,3449143),(915,3481969),(916,3514655),(917,3547451),(918,1121498023584948377),(919,309515235143798960622326333474),(920,1117015865104793657),(921,3547423),(924,1837530777085706321),(925,6936682913829283913810),(926,14794739135668052885538),(928,3187043),(929,1139547609419415666),(930,3186983),(932,544997684231667760),(934,2028471242300489109506482273075206),(935,819718358127042586),(938,70730646769448624687939643),(940,8117274542246028517515),(943,247605841542286926641138581510),(944,2951812344557387202574),(945,359),(946,842271545871089778),(947,827016490278295077665666449422),(948,1751932692922064902),(949,931042135182645058132087799873),(950,9187514500331140153544),(951,986406529451376754),(952,1974318),(954,3547447),(955,1139544861915750605),(956,4169428079252425007121),(957,76171182108771461058199608),(958,32644945066126123295170586),(959,32342123342433154566053902),(960,544997684231733304),(961,13208332681419566800943),(962,2535600816101810032318700593831970),(963,109412398879118454434881627),(964,71946493673768975580257750110984880142),(966,8855450584058026328208),(967,8855486620552029077654),(968,3547457),(969,13872496542763753201752),(970,8080516178031825715357),(971,117657945956491),(972,1117027412326383731),(973,3285347),(974,255045874817356928055368663046),(975,4237311749011205341691790016704831808180912162),(976,139103053611165),(977,14020088509751536082989),(978,16912711804),(980,11142090152090762821673),(983,9298280537014675341427),(984,3514703),(986,12618090913706902478863),(988,123155503390744),(989,309517352276634317415055220770),(991,517249969361716922252418954640481151582236),(992,116004315774998),(993,1396198901304148006),(994,1974416),(995,6863008513778348687386),(997,2028466291749516060052333485178886),(998,118211795427475),(999,16107307120),(1000,990912328974418034),(1001,3514715),(1003,222108463186019),(1006,1035926881885814886),(1008,15436873830),(1010,56630687907854),(1011,517946396431958042),(1012,1116972981198831736),(1013,1053941280395296874),(1016,9298276030116244635762),(1017,119859250200603),(1018,544988887400505424),(1019,4612231017211466883163),(1021,36271648796553706417479720),(1022,117659959230487),(1024,3383659),(1025,32644945142686766466457614),(1026,9150593935603663601724),(1027,3481963),(1028,1053962721878720659),(1031,183632469254214),(1032,1278104),(1034,1080943082922696719),(1036,569520124632220564321810636822),(1037,517514552801962505459857457288),(1038,8302030248548144652445),(1039,123709487816856),(1041,8080597252170094690443),(1042,39216931939441972540383522010923368584),(1044,6936818031167041331340),(1045,8670811988389457387634),(1046,139103053758554),(1050,409875400350056518),(1052,48384350666807),(1053,1121530461929537689),(1054,981886983751221391),(1055,72544035498885959733739567),(1057,481941791085092944),(1059,11142617126028152455182),(1060,100616656593031),(1061,13577348635934796931113),(1062,128657491845263),(1064,114852565058373787260248124),(1065,1558296054712582203),(1066,28723617905),(1067,547222695745580433061920735368),(1069,1121515066619011186),(1070,1117014215837745266),(1072,1657393389933232205),(1073,1121520014421336178),(1078,7505115550092362133623752429551632),(1079,1135035763588563019),(1081,4612231007314721300560),(1083,1008875042450677819),(1084,4462667441652123926058495919726737),(1085,9150598456798027382800),(1089,113648177610738079072419930),(1094,1753174),(1096,846825948315481241548315213846),(1101,16644243576),(1102,4665404862538723675847114367557646),(1104,30790016974870),(1105,986399382491603098),(1106,1135011022429913265),(1107,71334740861516985543000203),(1113,1139547610761887858),(1117,14630912090),(1120,1288079525166833686),(1121,247615514018863101733507317766),(1123,123708548259985),(1125,80273610948672),(1126,123155101335686),(1128,1008927275427774604),(1130,1008886590141939808),(1134,7627097171416228316220263823319101),(1136,37783396497502685851615297),(1138,126455515504777),(1140,1135006073687965820),(1141,481917599077490714),(1142,14020088512500852293692),(1143,103372345069028722682322966),(1145,139103322202320),(1146,911196409776442062087251296303),(1147,56630755123222),(1148,931005871798895180185370263648),(1149,1117024661197946937),(1150,522480784801194034),(1152,1013428126947156118),(1154,103371201321300479883870230),(1155,7932928700348475007112),(1158,959382729375531144),(1159,7933018772341022417032),(1161,12618608874393092939858),(1163,1103485820943999067),(1164,127003257552912),(1165,1134973634403524672),(1166,8634112177563386011744),(1169,9150548933144977547322),(1176,9335174016363585175666),(1187,2031736),(1198,1666451723256750181),(1199,1139531664151781490),(1200,76171181577315914944495658),(1201,8486466127797655748697),(1202,14429905052),(1203,111225787599529898595065903),(1204,1121520015696437393),(1211,79724190687278),(1218,8080637785666051260531),(1222,1035876298645831702),(1224,842273746773524594),(1229,9335169523761758765171),(1233,8043753311868605218931),(1236,66528238829624),(1237,123709756498077),(1240,12765664862997775466522),(1242,986406529921523826),(1243,94909310897861863928119343),(1246,196819561537571),(1247,14832836817),(1248,98968060395688),(1250,121508719665298),(1251,9150621011627119288416),(1253,3449209),(1254,8486322008206566809616),(1255,1008908577555570715),(1256,119311441690777),(1257,4612203991214985011282),(1258,1035947773545725979),(1259,420),(1260,136904298438801),(1261,124259646742642),(1262,139100906021016),(1264,1558304301049856059),(1265,3481959),(1266,517972787932479526),(1267,842266599142613106),(1268,76171514199764863985320051),(1269,119311240405195),(1270,123709487816849),(1271,8523377665534265466995),(1273,381),(1274,11142297321521979711530),(1275,41875550224941885146564326238527291406),(1276,846779546565165170),(1277,8117553798412569755763),(1278,1745010702),(1279,981902930294153331),(1282,11142315338119512449038),(1283,1835152),(1284,9003029041347177382002),(1285,138548666662977),(1286,986399381619105906),(1288,34714767716475112885402438281566097306805923577890),(1289,8670983144970533838963),(1290,118211527385238),(1291,1121520016971473041),(1292,1121530462734835865),(1293,15101288604),(1294,1794204),(1295,9187491979034602586227),(1296,123709756252314),(1297,1121523864993988761),(1298,990912325082046578),(1299,569508639874179046496250413171),(1300,58830046847058),(1301,1139513522008596634),(1302,1121520564580032626),(1303,3514721),(1304,3481935),(1305,6899902034917157068915),(1306,517964540790104090),(1307,481935193746563098),(1308,563012083009585200),(1309,9298240005718076661856),(1311,9298280537015010918515),(1312,8264992611671437213754),(1313,424),(1314,13577312604387119996975),(1315,134705007009907),(1317,136354475212865),(1319,9150598488137800417432),(1321,1139547610090455154),(1323,3481903),(1324,9335065931624279081170),(1325,3449175),(1326,1099002566443196530),(1327,463901001410535438),(1328,3547439),(1329,1139547610761625714),(1330,626472622134709627167352127603),(1331,1040432131183337622),(1332,139103053766856),(1333,9150593984536427307062),(1334,3416445),(1335,1396214294466838550),(1336,1139547610493157490),(1337,8338874179505261527154),(1339,1062978718233084019),(1340,3416411),(1341,9335169517714377220211),(1342,481918149437308975),(1343,1139547610493419634),(1344,1139547609687883890),(1345,2028466291749552949036881277018130),(1346,9335174000970690699378),(1348,623997044287575753677247668339),(1351,517972787932512298),(1352,13208413754460270542886),(1353,26391433527334),(1354,206716307021912),(1355,32989308600346),(1357,931005871798895159290219675704),(1358,517946946456313882),(1359,569508639911113083534869594227),(1360,842274297670213779),(1361,1139544861982859464),(1362,94905289007702009469853725),(1363,3449203),(1364,6973707030560253460595),(1366,76473745650164369412382834),(1368,29922832695026112912244742),(1369,623996740100554288130782445682),(1370,124255217016946),(1371,3416435),(1372,11142315338119445266446),(1373,1117021357562339383),(1374,13651153631026661179442),(1375,463901001343385614),(1376,1053963273782337650),(1377,990912328974811250),(1378,139104060407925),(1379,1139544862318485724),(1380,6936818041063652671602),(1381,9335174026808475754610),(1382,7933045819780329840787),(1383,7969930299079226622057),(1384,842273747041992818),(1385,70730241085215083955568755),(1386,13355929156955450859567),(1387,3416427),(1388,118761685925911),(1389,8043744285425212391538),(1390,76473745587107379573063794),(1391,58830449360938),(1392,6899902032168378056819),(1394,14020088508102268911676),(1395,1657386792527601681),(1396,98967590625448),(1397,14020088509751939129436),(1398,13577366650333239574576),(1399,3449191),(1403,481918149437284378),(1404,8634085085595334041626),(1405,123709622509772),(1406,136904298930380),(1407,1103484175300837491),(1408,123709890977992),(1409,12322934004627232448586),(1411,1053968764360220736),(1412,9187577558973267247304),(1413,9298276008673821450354),(1414,1914056233065988110),(1415,109416273159245794571190314),(1416,13872514559911175979064),(1417,623997043992364815143595565171),(1420,1135043461982617789),(1421,8633923006042299809964),(1423,1121530463204606041),(1425,517946396499173398),(1426,517973337956999210),(1427,15101264077),(1428,9150593986729276547159),(1429,15101296841),(1430,68727262249020),(1431,1035943925054292115),(1432,123616834470152191827386402),(1433,35738154893360),(1434,4243233054552609906714),(1436,1558304301117038618),(1437,70730646787462470421659686),(1438,120410617782426),(1439,4243233067197262110767),(1440,66498963705999737037619338),(1441,123709823754385),(1442,563016481593032760),(1443,8633918497494601515146),(1444,13208413748962376736809),(1445,7748434218219788238904),(1447,8117553800061971415155),(1448,9187491977934889467927),(1449,1053963273782313164),(1450,517963990832963606),(1453,65591900248760962237186188),(1455,3154329622),(1457,522480784196984887),(1458,544971292731129878),(1460,10470228112),(1461,12765709902292852490266),(1464,13577312604388260847663),(1465,14631010394),(1467,117269494144196338226946082),(1470,13577366650333239771233),(1473,1540287703315832914),(1474,1035946675981140168),(1478,1657386792527921249),(1481,9187577558973266985127),(1482,1139540463198101692),(1490,62128917282904),(1491,1040432130579177622),(1496,123617277192009961460531234),(1497,544999334170386520),(1499,563013732679901276),(1501,3514711),(1502,157231907782663),(1506,9335151511563212128465),(1511,990912328303599755),(1512,75264635363109005894017224),(1514,563012083009781840),(1515,1121520017039089872),(1519,1396163716999209010),(1522,9335151511563212128460),(1525,121510599155912),(1534,128108541304966),(1535,123709890822301),(1538,32040297801453765893636102),(1540,123708816728209),(1550,1540347076943732758),(1553,108203325485551235583762519),(1555,11585118260682304167978),(1566,14462706747891402465286),(1567,1085488471173906636),(1572,1558314196654506013),(1573,1121523315305160857),(1577,12987070831177098764368),(1584,1121530463137489065),(1586,972895730301067417),(1588,183624683593798),(1594,1630361895557636173),(1596,114852565094406983399596124),(1597,12323415953562860650510),(1602,1396214294534086678),(1616,12618090910408166268950),(1617,12618090910408166268998),(1625,837755302798958650),(1627,1139531114798727325),(1634,139104932864208),(1636,7969817691493336531089),(1641,1062978719843696715),(1645,120960977551507),(1652,103366643761299),(1653,1360149213027319825),(1662,1035946125889290374),(1663,562985691509047338),(1666,8855274904080005603375),(1669,11437499272096421175334),(1677,8486511180284925698087),(1682,1540279456911474743),(1683,1008920677552586888),(1684,183623811153967),(1689,1504264404458881038),(1693,213862662881379),(1694,98967590600768),(1695,824256600088977543),(1696,126458199072832),(1700,1053962723422060682),(1707,224308023312483),(1710,1504261105521393678),(1712,968374537145409671),(1714,9298172442927037055132),(1716,247615514129579596624601300998),(1717,9335151511563211866284),(1719,788223404620783751),(1720,123709286916241),(1721,990912328102027403),(1722,1058466873409249419),(1723,13577348635934797389872),(1724,111225640025577860217970735),(1725,7969898747490334834833),(1731,132505379938449),(1732,990912328639144093),(1735,13355929156955920621615),(1738,1121524415823773900),(1739,4787193425973211725245750300614796),(1742,13208337187767973240879),(1743,131955691233424),(1746,972895727415115923),(1747,1049465171511795922),(1751,941344690761965702),(1755,157233317101590),(1757,7969822201690302128264),(1759,224308023345251),(1761,1135033558256771143),(1764,10470162497),(1765,1558296054712647739),(1768,981870491076845706),(1770,109412398870107955571154991),(1771,968375087236792473),(1772,1139543211641249949),(1774,1013431426757615773),(1778,842273747646120104),(1779,98967590600871),(1781,128656887865482),(1782,136903225057464),(1784,990912328102273181),(1786,6899906535768945041562),(1791,968375087236792467),(1792,563016481593065532),(1793,16644833400),(1797,11437499272096421175318),(1799,1139513522210095258),(1804,11142315338119512449041),(1805,119857236893723),(1809,1008926170479853643),(1810,1008905284121591904),(1811,28455182449),(1812,183623408468015),(1813,1504258906229653551),(1814,1396163716999208998),(1821,1139514620849135674),(1823,96723363782084074471358512),(1827,109412398870107956040917039),(1828,72543223806133316550246540),(1829,126454038577217),(1836,6863017558368784269427),(1838,123617129618052973334986786),(1839,1139531116342124698),(1840,15704342625),(1843,15705309290),(1846,563012083009732650),(1849,123709554925713),(1850,123705595469969),(1852,123709555376273),(1856,10884029392041627942946),(1858,136905372737756),(1860,123709823328401),(1863,13872496542763753201720),(1864,9187577545777181294761),(1868,136904298856652),(1869,136904298856605),(1870,4125806661722910743014263376384913609589063714),(1874,132506252443793),(1875,166029410254886),(1877,13356005721448725102683),(1878,11585037196439035723823),(1880,4612203994514123972650),(1885,1121523314298642585),(1895,1425423),(1901,6789108968389319221384),(1904,828762946549137542),(1905,131947905556544),(1907,119857237147713),(1910,15033909306),(1914,100615380738087),(1915,91276150149420264703877134),(1918,846779545893945483),(1919,9335043388333347782801),(1921,8117490716677812420753),(1923,9187564034979037544632),(1924,8080633257327412322444),(1926,166029410197518),(1929,950328247362216010),(1931,4612194984015327617083),(1932,7674552679528794251400),(1934,1835164),(1937,886437612163515885524823236655),(1938,1121530463137374361),(1941,1080962878159519856),(1942,111829881506892948957519927),(1945,8633859946850014077069),(1947,297137952068374072137322389544),(1948,104584701487576381735501911),(1949,7969961800084342595720),(1958,15034171482),(1963,981883686357368922),(1964,16913268860),(1971,1135026965348057115),(1977,1000289707586574404256400736290),(1979,2129900615736198756450881027457048),(1988,138548129792015),(1990,103371644061172647422779414),(1991,12322934006825852723217),(1992,1892398),(1993,842273747645841542),(1994,1925166),(2000,16107044961),(2002,109416051798313061766135850),(2003,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec41348d5d1275 0x36c03786531472 0x74c31f8e67005a 0xfa43f083b10c76) (w 0x380c26580870856 0x281c6c3833509e6 0x139c4f589bf1be2 0xdcc0bb80270226)) (q (w 0x24002871501e6 0x3c74003836b06de 0x1cec733400781a6 0xec426484550c76) (w 0x5dc7a683e90fc2 0x10ac00286f71be2 0x13cc70184cb01e6 0x361c19a841113d6))) (q (q (w 0x26fc0038a0709ce 0x3c7401389d10826 0xb606987150226 0x115433c8b630595) (w 0xec415883ad03b2 0xfa435e87e10b76 0x5dc41b8b450d0e 0x2b0c3cc86fb0dde)) (q (w 0x5a4066802d1682 0x104c2088335000e 0x27447018d8713d6 0x132c4df84f309ce) (w 0x3c7450380f30226 0x9c21580d30e2a 0xd343464005800a 0x35d409d8e6702ce)))) (q (q (q (w 0x1e5038f1d00c6 0x9e23b81370a41 0x140138d731199 0x83406d40279e3a) (w 0x2c8c38882bb0706 0x5b40b582050dce 0x1bbc2b58cff108a 0x25f449e83550522)) (q (w 0x281c7768f1d11a6 0x21e01187e0805b 0x1bc12e8a5f140a 0x175c05080a701b6) (w 0x1446680631b0e 0x281c38a80371e3a 0x19441cd8ace81a7 0x29c037825d084e))) (q (q (w 0x1b1404340f38142 0x9343e1411394be 0x232449f872f098e 0x20c089414984d2) (w 0x44e37e87750292 0x144199834d06bd 0x44c06d8711040a 0x3e8421a80f3078a)) (q (w 0x1ec4530872b01a6 0x1bbc32986fd102e 0x18c7768291005a 0xdc78e8005119a) (w 0x36a016ca070e2a 0x97453b812f09aa 0x904140806f010a 0xc7405080a70472))))) (q (q (q (q (w 0x45c50a800d0756 0x3d418a8cc9098e 0x153c294802d0cf2 0xdc031855313a2) (w 0x50c5038715061e 0x14466813b004e 0x27446bd402d9e3a 0x34e07780c9061e)) (q (w 0x1c540138553005a 0x5da013ca071e3a 0x3bc23b813703ba 0xb678e87150016) (w 0x4ec7ac85550a49 0x14013802d119a 0x20c3b040279e3a 0x9ec06d820f01e7))) (q (q (w 0x28404f842b04ba 0x33c7338399006e 0xfbc02c83eb019a 0x23342aa806306d2) (w 0x1c54002802d1eb2 0xf647768a071e3a 0x334452402d804e 0x44e031875902ce)) (q (w 0x361c12e8a390669 0xdc050809f0856 0xfac7848e670732 0x1c5403183ef00b2) (w 0x34a0a1ca071e3a 0xb0412140d38aa6 0x11dc06380d302ca 0x140a188cd0192)))) (q (q (q (w 0x1b5c5038f1d0e2a 0x4ec09b88cc818f 0x3c74013802d018e 0x13b43094027800a) (w 0x286c013881f004e 0x159c12a4027804e 0x1bf43d88a61084e 0x7e401f402d8ca6)) (q (w 0x15fa01fc0a10146 0x2a72063cafb103a 0x19e427780d39c36 0x640e2836112ca) (w 0x9c38386d913da 0x2c605889b2826f 0x3bc79d81fd1b5d 0x232a0a1c4ed000a))) (q (q (w 0x1e32008c0110306 0x2c8a0a4ca1509da 0xf5c0bbca9d06fe 0x2194096814901aa) (w 0x13b401388bb0306 0x4dc2be862b0c02 0xf1433084c28293 0x2c9c2bf84530546)) (q (w 0x1fcc43380731b3e 0x180427680270292 0x4dc2be862b0286 0x3d450a878c8287) (w 0x13b430081430cf2 0x4de09b857d0c56 0x103c209865d0905 0xdd40064143872e)))))) (q (q (q (q (q (w 0x30c241414986ee 0x1a5401141438286 0x3d34215839b035b 0x4dc1e28005076a) (w 0x1df47c841d3804e 0x399c1ef8607025a 0x1f847ac8f4d0c76 0x3d641aa833507d2)) (q (w 0x1c542798e030996 0xc0c56289a883b3 0x271c1c183a083f3 0x1f8409785650f02) (w 0x13cc70184cb000a 0x2e9c0a442398e2a 0x7e433c82390dee 0x50c23c88cd03b2))) (q (q (w 0x3c7421580050992 0x26fc2798e030996 0x10442738a071b0e 0x85a0a1c71513a2) (w 0xd3441e8b3304ba 0x19e40a281630606 0x43407a80ef0212 0x3bb478e80270286)) (q (w 0x26fc2798e0303a6 0x4dc38a89d10826 0x76623684c08287 0x35424a848f02ed) (w 0x33c0ec84c70982 0x319433c8d8703f3 0x281c78e80630e2a 0x90e12d80da8473)))) (q (q (q (w 0x16c599836304ba 0x5140b1834d107a 0x1d7a126c6ef0f16 0x166c0f38351037a) (w 0x9ec1d0838501b6 0xd72158c04104ba 0x357406d8e670c76 0xac404f806f010a)) (q (w 0xcd412680cd020a 0x18c7a68eed0e2a 0x1bbc3c58a071e3a 0x6d445086530f62) (w 0x354701830305be 0x10ac37e87750cf2 0x27407d8dba849b 0x8c0ef409d84f6))) (q (q (w 0x16c28a825b07be 0xd408281630236 0x1c54042809d013e 0x16e5038f1d00c6) (w 0x93402d88c101b5 0x3d3432987290fa6 0x233411c871518ca 0x131c06a8eed000a)) (q (w 0x50c26082a308aa 0x7e401381d3026e 0x3c7400288cd00c6 0x319433c8eed140e) (w 0x4dc38a81d30286 0x16c07784c680b7 0x4dc38a81d30286 0x103c6d2816280b7))))) (q (q (q (q (w 0x3cec6bd80990732 0x192204cc0c901de 0x141cd83b5082e 0x1c54278805b0856) (w 0x58c06184c9026e 0x2644e889bf0826 0x3c7438a80ef0192 0x21a04cc137140e)) (q (w 0x36c04187490efe 0x20f410b825d04f6 0x51446880cd021e 0x18c7a68eed0e2a) (w 0xb0a043ca071e3a 0x1d7a04ec63b0a9a 0xb5c394822b177a 0x15ac54b83a103d2))) (q (q (w 0x16f43c086790ca6 0x27e70187e1025e 0x1bc7ac809b042d 0x2bdc4fe852f01b6) (w 0x3540868109174a 0x27473384550992 0x21c1a6809f0c76 0x24f47a68eed0856)) (q (w 0x251401387f3127e 0x18c020805b1b0e 0x3c740028099119a 0x380c4df84cb140e) (w 0x21e09b871509e6 0xe6c1da81ad1e99 0x1c5421584f1010e 0x21e0028137004e)))) (q (q (q (w 0x1dd438081e505c1 0x8b437e86950572 0xa445af87e71646 0x35407a86790f8e) (w 0x1fcc49f8483098a 0x3e541614099804e 0x194c4fe87d30106 0x35402d80270fe6)) (q (w 0x21c2608455098e 0xac0a2408783a6 0x26e0138f1d0016 0x26c466846f1599) (w 0xed463287c7069a 0xe5401387f3000a 0x1c5406784e7072e 0x2ef4461409b9e3a))) (q (q (w 0x380c06a846309be 0xdc46e585130aee 0x3d34294802113d2 0x1f1a04eca2f0e52) (w 0x372c22a84c501ea 0x85a04fceed0e2a 0x3d640a480350506 0xd3441e809f0a5e)) (q (w 0x3d3438a814502c6 0x18c01387f3127a 0x281c78e8005119a 0x3ec04e865281f7) (w 0x24fc464893d1dda 0x1f342a680270fe6 0x139c24283970136 0x26e78e8715019e))))))) (q (q (q (q (q (q (w 0x5147ac8917094d 0x4c045846d0f9a 0x139c06784510136 0x24f40438395072e) (w 0x1c5478e8f4d00b6 0x16e2158027026e 0x21e17b8dd70e61 0xaca045c0d102c5)) (q (w 0x24f204dc03300b6 0x27634387f711c2 0x20c2ba81b90f3d 0x113451340d1927a) (w 0xc0c33c80f501f7 0x1431e80db01a2 0x26f404e86870fc2 0xcc5d985bd1d1e))) (q (q (w 0x1bbc42288371e9a 0x1f844eb8aef004e 0x27604d8e030d0e 0x1a1c3fb88770dc9) (w 0x27431a833481a3 0x1afa04ec09b1eb2 0xcac39085a3010e 0x19bc22d8287051a)) (q (w 0x1834307831113a6 0x2b5c73384db0b12 0x380c34384fd156e 0x380c42280d1013a) (w 0x1f8437788371eb2 0x26c77680271e9a 0x1c8c36140878066 0x2d24337868b0d12)))) (q (q (q (w 0xe7c63286790522 0x1824305861f0736 0x2bbc2de89bd0b12 0xf7c2f7859d13ae) (w 0x35e449e409d8b12 0x171a097c5bd171a 0x230413480d501f6 0x3bb4002893d0106)) (q (w 0x194c39480271e9a 0xa207dc0db0136 0x7cc21a867906ba 0x36c097859d01f6) (w 0x52c77680050c7a 0x1b5c37788171e3a 0x380c2de89bd010e 0x26c3f089d715de))) (q (q (w 0x380c7a6809d1cce 0x1f8427e8ab715ae 0x9c019809b1dda 0x1dc204ec09b0b6a) (w 0x18d47338311041e 0x1f8427e8ad71e9a 0xfdc13d80a281f7 0x365c20d8375109a)) (q (w 0x17bc107860501b6 0x399c2c483df0622 0x281c0368f4d1dda 0x18844cd412f9e3a) (w 0x13c44e887a1025e 0x21c07d809d09ce 0x3bb43f084fd15ae 0x16c013809b1e3a))))) (q (q (q (q (w 0x3bc0ba40878066 0x1e041e88d768137 0x18747ac83350e1a 0xfb420d86050c42) (w 0x27670186ef102e 0x274404e89e11ccd 0x1f8432987d30996 0x44a04eca0700c6)) (q (w 0x7dc41e800d1dfe 0x45c05380a10592 0x27426383b50796 0x4c02d8cfd08aa) (w 0x18c0138f4d1dda 0x14019809b119a 0x27650380870032 0x9ec0378a5f01b5))) (q (q (w 0x41405380a104ba 0x192a07dc063019a 0x18744c189c7083e 0x106c29789fd0c0a) (w 0x185c1ef8e670732 0x3d3422a846d0a2a 0x1bbc40b86530fa6 0x4345c2412f9eb2)) (q (w 0xd401b8149025e 0x14c08d883d0142 0x19e407d816302d2 0x18c04e80d501ea) (w 0x1450387e1119a 0x9c009801900b6 0x14e01980870136 0x4c02984ed0b09)))) (q (q (q (w 0x16c0138033010e 0xbdc59186788067 0x10fc36980d501ea 0xdc4d1890f17fa) (w 0x4c01585f70726 0x13cc5038f1d000a 0x288a015c2750e2a 0x2c8c17b82491b4e)) (q (w 0x10fc06a80f50cf2 0x11f2029c4f3000a 0x3243e68cfd1af6 0x3c74002805301de) (w 0x14e38a84f3140e 0x13141cc80c31e05 0x21e07780c90f9a 0xcc13a80531dd9))) (q (q (w 0x28a029c02700b6 0x5143ac88a5107a 0x3ec33c409d80c6 0x20f4089412f81ea) (w 0xf2c09bc0a70142 0x27409784c7076a 0x216c04d88cd00c6 0x14015805306a6)) (q (w 0x3bb45038f1d004e 0x9d438a84f30fc2 0x4da015c03300b6 0x16bc589403380c6) (w 0xc945148e670c06 0x8ec051808d14ce 0x584163800f114a 0xd422a80c3018a)))))) (q (q (q (q (q (w 0x3cec26284c7022a 0x2c015805b000a 0x9c7a680c901de 0x1af41068f7680a7) (w 0xd5441b88c90106 0x9742ce823506ae 0x2d1437f8e010dde 0x18fc06d808d0146)) (q (w 0x132c2798e030d0e 0x1054204801300a6 0xe647768f5900da 0x9c0028bff0f42) (w 0x1f34005810100b6 0x35ea029c5290056 0x1224233409b89e2 0x2b5c28985150bde))) (q (q (w 0x181432984fd0fa6 0x399c1fb83df0836 0x2a400585a10806 0x3922062cf4d0236) (w 0x3440468f590c4e 0x13f433c8a6d14ce 0x143028245153a 0x299c3a7412f869a)) (q (w 0x106c1ec86b701b6 0x13241cd80c5025e 0xd347768f4d1c06 0x13cc08d80c30182) (w 0x21c0b1816909da 0x26c1cc805300da 0x2c02d80270952 0x32401587cd01de)))) (q (q (q (w 0x240401e8f3a80a7 0x14c50384ed03fa 0x3bc22280ef000a 0x14e02d8582807b) (w 0x201451f85b30e9d 0xd542948f4d025a 0x27bc3d08f591dda 0x3c7401580270026)) (q (w 0x2b640b9408780a6 0x185c03f872908aa 0x24f4701822f0ca6 0x180a04dc93f1192) (w 0x13041ec86050b5e 0x115473385130c96 0x3c5c10287d3102e 0x1f9c32986ef0c2e))) (q (q (w 0x28fc2dd85b30cf2 0x26c31b8fa11dc6 0x3d64043893d0fe6 0x14a400989ef0f42) (w 0x9c7a68eed1e3a 0x262043c02b00a6 0xd341cd8169019e 0x1f4c22a809f0982)) (q (w 0x3d3477686530c2e 0xf446680630082 0x21c5038f1d000a 0x24f477180270fe6) (w 0xb9406d409980a6 0x20f406680290146 0x26446881690a5e 0x24fc3f987c7069a))))) (q (q (q (q (w 0x3bb402d893d1192 0x18c0a580271e9a 0x3c74002803d119a 0x19e40298087140e) (w 0x131406784828053 0x5dc1a680d502d2 0x19e4014812d153a 0xf446680631dda)) (q (w 0x21c5038f1d000a 0xa602980271e9a 0x51416381490139 0x131424180cf022a) (w 0x16c01380f51992 0x14c4668a071e3a 0x2660438005007a 0x18dc04c80290669))) (q (q (w 0x12f40ec40298056 0x1df413f80da8133 0x106c302862f0137 0xb1c08a80990732) (w 0x52400683df059e 0xd401b823f1cce 0xd3405080a30c76 0xda40a2811b107a)) (q (w 0x3d34776805b02c6 0x2334031802b004e 0x281c78e8005007a 0xa6014808700a6) (w 0x14c426a84350efd 0x36c31d82831cce 0x97413d806f0292 0x41405380a10066)))) (q (q (q (w 0x9c7a68eed00b6 0xf446680630056 0x3340438a07000a 0xce0298f1d0052) (w 0xd405381f7022d 0x91445380a28133 0x2640a4800d114a 0xcc26383ab0732)) (q (w 0x2334031802b00b6 0x21c5038005007a 0x3c7401480cf019a 0x9046cb403380a6) (w 0xd401b800d0732 0x234441e80a10146 0xa406680cf0066 0x281c4668063010e))) (q (q (w 0x9c00280531e3a 0x2d6a014c03d00b6 0x3c744688169107a 0x10c430a4033940e) (w 0x116c49e8417086a 0xf7c2ce835514da 0x1bfc70084fd0c2e 0xe6c08d80db0d6e)) (q (w 0x43c26481610c7e 0x3d643438529021a 0x380c78e84f10f42 0xb2043c4ed09e6) (w 0x1fcc6db822f0036 0xd541cd893d1192 0x3804264859d0e52 0x58408486ff0ca6)))))))) (q (q (q (q (q (q (q (w 0x1bc042883d01b6 0x4c15180870142 0xcc29487a11eb2 0x13c4273802b00b6) (w 0x380c0138f4d1dda 0xf4466806309e6 0x13b45038f1d000a 0x23b47ac401b8052)) (q (w 0xce78e85290f42 0x18143108ad51ccd 0xcc20d88790226 0x3bb427e8ad714da) (w 0xce5038f1d00c6 0x399c302825d1005 0x4c31d841b10f2 0x21441e80db0066))) (q (q (w 0xac02d806f00b2 0xe640138f4d1dda 0x13cc70184e709e2 0x1401e88cd00c6) (w 0xa42768a071e3a 0x18c2042c01b069a 0x106c1ef86050136 0x1d641b48e670236)) (q (w 0x18c7a680130c76 0x342043ca071e3a 0x106a04dc60513e6 0x281c78e806306d2) (w 0x18fc01980da813b 0x26c04e8beb02b2 0x8fc0a48f59010e 0x2840518035021e)))) (q (q (q (w 0x18c00d834d010a 0x3d3446683991c06 0x13cc78e8a071dda 0xa427684e709e2) (w 0x16c0138005007a 0x154045401b8056 0x106c12286308053 0xa45a0863b07ee)) (q (w 0x377403686d5007e 0x14c57d84e309d2 0x1c54408857d0ab6 0x9c02d802b0036) (w 0x16478c401b800a 0xc3c4668037136a 0x1f443b78b3d078e 0x1c54002813d08ea))) (q (q (w 0x9e00d8a071e3a 0x18c014c01302cd 0x17d2015c01b0272 0x23343b281350192) (w 0x3c7438a801b000a 0x4e4112834a8067 0xde00d8f1d0066 0x1d4417080df0cb5)) (q (w 0x65c10c83a70eea 0x2afc01686fd0456 0x1bc3f081bf14be 0x1c44030863b01b6) (w 0x281c78e80630082 0x3c4c40c402d8bca 0xf1406a863b0982 0x18f405080db142a))))) (q (q (q (q (w 0xfb402c89d10732 0xdc143802d07b2 0xdac7ac800d006a 0xca4015837306de) (w 0x18c0138f4d0e2a 0x20ac33c8225140e 0x6c78e80330272 0x33c00980668057)) (q (w 0x6c01387150056 0x1f82015cf1d0066 0xe6452f88250756 0x106c12e81fb13a2) (w 0x36c07c8679014e 0x19c067806f0e22 0xdbc1b5800d006a 0x9c030801311a2))) (q (q (w 0x3c7401980630272 0xb650387150036 0x9a453688511279 0x10ac6ae85a90f56) (w 0x3d342da8631005a 0x1c4406d802b1cce 0x3d641b7834d00de 0x18400988d106e6)) (q (w 0xcc0318139004e 0xb678e801b140e 0xb46c38283014d 0xdac067800d006a) (w 0x4c468806706de 0x6c09c80270e2a 0x281c78e803300c6 0x3341b581608027)))) (q (q (q (w 0x10ac1ef80f2805b 0xd402880a104ba 0x88402b80db001a 0x9c7a68205043a) (w 0x18c016802b1cce 0x3c740198139140e 0x28201bc01b0e2a 0xa201ec03507e2)) (q (w 0x16401e800d06de 0xac01680370026 0x9c019813900c6 0x281c78e87150036) (w 0x233409c8efc8027 0x14035836f1052 0x281c78e87150036 0xa61a3801a804f))) (q (q (w 0x281c07a81ef080d 0xae00987151e3a 0x24f2019c2830ca9 0x132c3fb8b450602) (w 0x208c1398f4d0c0a 0xcc2da868d1cce 0x13cc4e88e030056 0x4e4005801309e2)) (q (w 0x1c54013800d006a 0xdcc7ac834d140e 0x2cb2015cf1d0036 0x1a3473382730c0a) (w 0x7fc70140378d0e 0xcc2da8013006e 0x9c0068715006a 0x3322019cf1d140e)))))) (q (q (q (q (q (w 0x1abc019403781ea 0xce0098f59072e 0x291c35780cf00cd 0xf678e83730e2a) (w 0x19c08c85291009 0xfe5038715006a 0xeac04c80fb0fc1 0x33c1cc8679078a)) (q (w 0xcc7ac8037007e 0xa41a683730056 0x281c0098027001a 0x1c5478e8139005a) (w 0x14bc47c40418036 0x1c7008f4d13de 0x16d400986b30d0e 0x380c1908e90800f))) (q (q (w 0xe43778837000e 0x33c4e283990082 0xdc019803d007e 0xd341b98f590056) (w 0x2c0098a070052 0x3c7409c802d001a 0x1e013801b0e2a 0x3d643f0846513dd)) (q (w 0x19e45498a39037e 0x1c5400d83cd006e 0x10ac0098a071e3a 0xdcc51c8f588017) (w 0x2c1cc840f11a2 0x10ac40d85b5019e 0x28412e828303ee 0x15c02880db1cce)))) (q (q (q (w 0x814110822500be 0xb40068035000e 0x3c7438a801b0272 0x215a003c027140e) (w 0x3c01a890703ee 0x3bc064802d02c6 0x1400388cd026a 0x281c78e87150036)) (q (w 0xa7c0654007804e 0x35ec01a8399001e 0x243c09a80ef0192 0x18c03688cd13a2) (w 0x3c745038027000e 0x1600d80050e2a 0x1e002810102b5 0x1c2a005c9ed0009))) (q (q (w 0x3600280070566 0x55c06a863f0b25 0x194c08f8729088a 0x342258b011276) (w 0x1c2c00588a909da 0x1c2c7448005000e 0x31a005c005000e 0x160c593800d9356)) (q (w 0x1c2c005862b09da 0x1e00d8005000e 0x6c4005c6d90c55 0x1c002801b06da) (w 0x2f442d886ca801f 0x1254250817909ee 0x18ac00f88c71ae2 0x13b42c1857f0e0a))))) (q (q (q (q (w 0x3c002800706da 0x13b42c18b27001a 0x1c002801b06da 0x81c16a8332800b) (w 0x1e2403d871b00fa 0xe0c17f82f906fe 0x7a43d4400794c2 0x3e10d80da801b)) (q (w 0x29a2009c07b16ed 0x6e1a98a7f0ba6 0x7e3f98a351275 0x1e0c17082870cd5) (w 0x2ef46b44027837e 0xae65089788053 0x2b22016c5551161 0x2632019c2ab06de))) (q (q (w 0xf944d94037870e 0x57201cc979134a 0xf66b486b51b7e 0x1c9452d84a50969) (w 0x1d8c3c1403f9396 0x14e336874a8083 0x27f202ac9cf12d9 0x1d1c38b80790252)) (q (w 0x382c1708305038e 0x15e37e87750522 0xae52d803f0055 0xc8a01fca5b120a) (w 0xf944a1405b81d2 0x17642c2405f9276 0x328c02e84cb02d6 0x18622e86531776)))) (q (q (q (w 0x1fba033c4dd0b1d 0x38b2035c58d0d6a 0x2a544c9407b8706 0x21609587ca80fb) (w 0x21e5b5841f10e5 0xd545998c3d05bd 0x234c49e87310e2e 0x27f45de8079010e)) (q (w 0x1dd4096867901d2 0x13f453c84210dfa 0x380c3298bbb0e52 0x223a043c005111a) (w 0x24ec5b9817f0c02 0xcd204ccf4d0117 0x3a40bb409b8c6e 0x1f4c4f08022813b))) (q (q (w 0x3bb47a6845d0ca6 0x328a04fc005111a 0x1fb4322866d074a 0x17f421086110b16) (w 0x1f4c34383e50b92 0x194c49a87331776 0x219444386d90dfa 0x117449488c51266)) (q (w 0x172415e85428143 0x1ad43ea87ef0b16 0x278448c40a78e26 0x223422e86530fa6) (w 0x39d444d40c1800a 0x13405340c58e06 0x39c0708253140a 0x36c1348b5f02de))))))) (q (q (q (q (q (q (w 0xff406080c50c7e 0x1f4c55b85150892 0x194c27e8a3514c2 0x11740bc81870dfa) (w 0x26c04f80a1025a 0x14446818302fe 0x39d4447409b8b42 0x26c5b980a19176)) (q (w 0x15ca04dc09f02fe 0x223421a87b50a56 0xaf42b9409f800a 0x1fb40c9858b086e) (w 0x39c001866d0e6e 0x117430880831182 0x1bf43998421013e 0x2eec002888d0fa6))) (q (q (w 0xc7c32486530f62 0x1794329801f1776 0x24fc46485a1059a 0x223422e891f0fe6) (w 0x7140a5893b000a 0x18dc04d8949128a 0x219473a88868007 0xc00c8eed003f)) (q (w 0x3e4204dc17f0306 0x144468e67146e 0x21ec44d40a7825a 0x35477a8e3e8183) (w 0x20c6db86d904aa 0x28dc0bf853d112e 0x29c31f80db04d2 0x1e445308733066a)))) (q (q (q (w 0x26c096863b0dfa 0x26e002888d0c6e 0x26c050c0a11e99 0x26e0bf80030032) (w 0x1f6c2a181b318e9 0x19b435a84890fda 0x2ef44f0808700f2 0x2be421088c113fa)) (q (w 0x3bb402a88d31cce 0x19e407480190296 0x2eec37e8733111a 0x13f456b86530fa6) (w 0x7c00c4087800a 0x18ec043817f0306 0x168400181870136 0x21e6b88580803f))) (q (q (w 0x3b3a053c6710abe 0x7c09689fd0c7e 0x14446867901d2 0xc00c80a10136) (w 0x110c25b401f82fe 0x14ac2c8816f00f2 0x10d4269852d0aee 0x1f4c21086ef0fbe)) (q (w 0x1bf439986531776 0x3aaa04dc005111a 0x1fbc4a580a18366 0x1e443386b5014e) (w 0xf7c258807300fe 0x24f431d89430586 0x1f4c56b84210136 0x194c27e87331776))))) (q (q (q (q (w 0xc00c85a10dfa 0x1fcc49d893f1192 0x7c4a48637128a 0x2222001c005111a) (w 0x19b43a9401f8832 0x12d426784428137 0x494291845500ba 0x1ca46db811b0252)) (q (w 0x31ea053c6531776 0x36dc053811b085e 0x29e32987b10e52 0x1f12062c02f1219) (w 0x14c0e440c79d4a 0x20c13484d480a7 0x18dc4c1863f01b6 0x3d62065c63b030e))) (q (q (w 0x2cd43dd811b03ba 0x115423083a500ae 0xa440748d251072 0x1444686531776) (w 0x72459f8e8080af 0xf8c1ce83a509c2 0x105c132826107ba 0x3b8c5028d331572)) (q (w 0x192431b8083128a 0x1444684d300ae 0x194c37e87b114c2 0x247c4a48943127a) (w 0x168406588c9127e 0xcca02bc63b0006 0x161c33f40cf8416 0x1e8c30786850be2)))) (q (q (q (w 0xd8c0e340d18416 0x1c6c3de87450002 0x2ccc13682711662 0x194c5dd86ef0f16) (w 0x65412888de8003 0x4941d2805281bf 0x14e6db84b70252 0x23ac11882b70529)) (q (w 0x78c029816b15ee 0x2eec530825304ae 0x134c32986fd0e52 0x16840418005111a) (w 0x252449f88c900ae 0x192410782d3127a 0x18ec0658943123e 0x161c25f854080a7))) (q (q (w 0x147c53983f907b2 0x14a42448a2516a6 0xe7431b8945174a 0x134c692883908aa) (w 0x144468f1d02f6 0x194c27e8bbb15ae 0x24fc00180570a12 0x24f431d89431292)) (q (w 0x14e06580531212 0xbec24e8bc511e5 0x4ec6f540578a92 0x16042bf8a21169e) (w 0x5e427b80cb8a96 0x712077c057000a 0xc31b80ef0196 0x3be00280530c76)))))) (q (q (q (q (q (w 0xddc0aa80310011 0x4ec20880110dee 0x28846b883990a0e 0x23cc59581a312be) (w 0x642a58a25000a 0x35c404189f68013 0xcd42c082690856 0x31c0c1863f01b6)) (q (w 0x642a58ac10012 0x18ec001805301de 0x2a5c1ac8a108023 0x5ac3938807108a) (w 0x20c0538e270dde 0x19244a2894b041e 0x24fc48f89491286 0x2b0400480111192))) (q (q (w 0x3bc00c854b018e 0xc2d08005111a 0x2c2004c0530c76 0x221a008c8fb0606) (w 0x2eec69240a78a8e 0x132c52c865308aa 0x2192058c1a30ce2 0xd5400040a7814e)) (q (w 0x22343e7887d10e2 0x29c1448087000a 0x228439281991c5a 0x14242d08ac113ae) (w 0x440bf818301d2 0x642a580c70162 0x14446867901de 0x18ec004800300a6)))) (q (q (q (w 0x27f41d287688003 0x9bc03981e10e36 0x2f54576886703d6 0x2324074842b1ae2) (w 0x389c5188727127e 0x25140f68f90810f 0x24fc48f89431296 0x31c05880011192)) (q (w 0x19e407780190a96 0x14c0048005111a 0x25b2000c0030c76 0x17ec06d400395f2) (w 0x2e0c1d182628013 0x1f92029c0e108ba 0x11541ec805d02e2 0x22c42aa8e5f0a4a))) (q (q (w 0x29e1d1811b023a 0x2c6105860f0be1 0xcac2f8861915bd 0x1c8c40988330d32) (w 0x275c553834f06a2 0x22d43008894818f 0x35c45958a4e81df 0x3ce2af86d913da)) (q (w 0xb2077c0ef12fd 0x1674372402d8a92 0x39c13140f58b3e 0xea41d184210126) (w 0x1f4c5dd87b10e52 0x43f080fb8ca6 0x61c4be88d31c06 0x4167a68005111a))))) (q (q (q (q (w 0x4364ce809312f1 0x24c49283550f7d 0x43426b84cf13aa 0x3e3426581a31ece) (w 0x5e4446816b066e 0x2eec3778845030e 0x275c553895d0ca6 0x5bc2d5410f800a)) (q (w 0x10841d48061091a 0x25e41d18a350126 0x1ca444688e3133a 0x257432987d31776) (w 0x44e00289d7154e 0x22d408ace751c95 0x40828179016a 0x135c26786ba8233))) (q (q (w 0x25ec3438bb31d1e 0x22ec44789750db2 0xe2408c80fb0116 0x20dc40b817f111a) (w 0x257457786ef108a 0x44c00289d7154e 0x4160008105021e 0x260403783df0fc9)) (q (w 0x399a052c635014a 0x361c42186a1158e 0xa0c01a80a50856 0x846ec895f1c4a) (w 0x3d3400c8005111a 0x1f2a010ca070e2a 0x1fc03c88f709ae 0x223428a87e502de)))) (q (q (q (w 0x135c54140a5800a 0x2942858b8300ba 0x2eec21085350a66 0xe8c32987d30e52) (w 0xa087c005111a 0x847ac810f0c6a 0x61c4be88d31e9a 0xf6c32286968007)) (q (w 0x20dc30b851308ae 0x1fb432987d30dde 0x15a2010c79b105e 0x8463480a50c8a) (w 0x1f4c5dd87b10fda 0x1444683a30ca6 0xf7c63480a48043 0x1444683a31672))) (q (q (w 0x1c64322835a814b 0x841aa810f10c2 0x187c052858d0fda 0xe8c00189830b7a) (w 0x234c7a68005111a 0x205c3c5818712fa 0x1f4c3d886ef108a 0xe4eb8aef0ca6)) (q (w 0x4662a183910fb1 0x5cc3e580171521 0x5e25684d70956 0x1e0436e83831aed) (w 0x41400141258f26 0x380c49380010fc2 0xd6a001c18700aa 0x156002888d09ae))))))))) (q (q (q (q (q (q (q (w 0x408ac1150169 0x4be00181050032 0x41400c81830181 0x143425c40c18006) (w 0x5ac0b683a30fca 0x194c5dd812f111a 0xf42fc4137800a 0x23dc1f0816f01ce)) (q (w 0x1f4c3d88389014a 0x117c4eb8aef0ca6 0x1f401ec005111a 0x14a426586170a26) (w 0x1f142278ea50b06 0x194c3e986ef106e 0x221c36c893480fb 0xe0c328414390ca))) (q (q (w 0x1604265842b0f02 0x5162de855f0346 0x1ec405280210b19 0x2bbc4de86530fa6) (w 0x187c4ca802193ae 0xcd42de81451b86 0x205c00c8005111a 0x2964eb8aef0dde)) (q (w 0x30409b807d0669 0x40828003025e 0xf8400b803c828b 0x205c002888d10c2) (w 0x16f44de87290dde 0x144c30b89d715de 0x29400bc6530fa6 0x4bc060813700fa)))) (q (q (q (w 0x51400081050006 0x4dc03e80a5021e 0x16f44de81050006 0x2bbc09780c1028a) (w 0x3d201ec00113ae 0xf42cf859d11ba 0x20dc40b80a5028a 0x4dc03e86ef108a)) (q (w 0x414001812f0182 0x1234092403d8002 0x15443087850a7e 0x16f43778837102e) (w 0x25d436c897b014b 0x25bc04588bb111e 0xf44928979119e 0xc0c3817f02f2))) (q (q (w 0x29c4464003825e 0xfec387403d800a 0x17e43f284d7099e 0x1444680a511ee) (w 0xf47ac86530f62 0x5e40c1816b02da 0x234c70187e10a12 0x1dc201ec18712fa)) (q (w 0x2332053c7291b6e 0x147c486813b005e 0xf644fd852519b6 0x29c06a816f0fca) (w 0x281c78e87150ca6 0x5e40168927007a 0x43f081870006 0x30fa053c005111a))))) (q (q (q (q (w 0x1444684b908aa 0x442060c6551776 0xc64693852502a6 0x1f9433c842b07b2) (w 0x3540b780e90bf2 0x389401a82830182 0x1ec46ec80a712be 0x281c78e87150ca6)) (q (w 0xe8c0018179005a 0x223400087e1030e 0x10bc3b540a7800a 0x12e403c84e10cca) (w 0x144468173177a 0x1ca43778837102e 0x30602a86531776 0x336c28f80c51199))) (q (q (w 0x5bc3f283d913f6 0x24746ba80c101aa 0x234c5038f1d0e2a 0x61c0bc802d12fa) (w 0x275c577861f0b7a 0x1444687e10746 0x1fb42f2858c8183 0x10bc206864516a6)) (q (w 0xf644668423005e 0x11540ee851f0276 0x5cc47b84b900de 0x194c5dd87b10e52) (w 0x2bbc30f8a070e2a 0x1444683a313ae 0x1632037cf1d144a 0x1ce43f686b507c6)))) (q (q (q (w 0x10bc33e84cf0c8a 0x39c07085f90fca 0x161c060806f02de 0xe8c05389830c3e) (w 0x1ec43778837111a 0x275c57786531776 0x234c70187e1000a 0x4493803d12fa)) (q (w 0xc0c38179005a 0x135c270402d9eb2 0x23dc5de84b900f2 0x399a037c3a302e6) (w 0x1f941ec85eb0c06 0x1014302806f02de 0x16543438e010dca 0x1bbc4228005111a))) (q (q (w 0x1f843298bbb0e52 0x1ad4234406f840a 0x2ef425c80790166 0x29e5dd872902e6) (w 0xf9c22085ed02b9 0x13435a87a70f6e 0x3842fc87e507f6 0x1bc053816f01ce)) (q (w 0x1444683a3014a 0x194c3d881790306 0x234c3f089d715de 0x2a5c2b5818712fa) (w 0x380c01e802d06aa 0xc2848187124e 0x45450d402d8002 0x4001802d007b)))))) (q (q (q (q (q (w 0x35c426582f480df 0x148c22a8471096a 0x14446811b02d6 0x203c28f40a58a96) (w 0x12e4265845505ea 0x1752053c54b096e 0xf6417a851f0996 0x5bc2fc87e50856)) (q (w 0x1444683a3014e 0x152c3298bbb0f62 0xb450d806f014f 0x140c10140038006) (w 0xc640e78cc9093e 0xc5469e80310506 0x10ac771802f0502 0x5bc33c85f90dda))) (q (q (w 0x23dc41c87b101aa 0x281c38a89410ca6 0x22344a4893d09a6 0x714016c0051a82) (w 0x5a037c0030002 0x1a4c2de8021021e 0x275c03e8aef128a 0x223449d87f301f6)) (q (w 0x25044a4893f1192 0x140018d4100de 0x29c4a040178002 0xc0e28001002e) (w 0xdd428c400180de 0x5e07b81748007 0x40a010c13b1045 0x1bc2037c6590c7a)))) (q (q (q (w 0x1a1422a8be50816 0x239a03ec66f0ce6 0x65c0cd88db1cda 0x2ce34e883a814f) (w 0x3065028e6109a9 0x1d32062c55501c9 0xe741d28d2507fa 0x194c5dd8839174a)) (q (w 0xc1c44340e18096 0x4160b68ef681ef 0x34cc36f84cd01c1 0x194c4fe87b1024e) (w 0x6fc02d40e181d2 0x1ae0cd806a821f 0x1444680e916bd 0x24c49241118cf2))) (q (q (w 0x3cb208ac6cd1256 0x1f5a092c0eb180a 0x8da097cf2d0262 0x284450283590122) (w 0x1f243ba85388123 0x3ac013805c8263 0x1e0c0e0823d00d6 0x1dd42f281bf0746)) (q (w 0x1ae4eb8aef0dfa 0x4de52982ad0cb1 0x1d64328d0500e9 0x23da0a2c60519a5) (w 0x3dc49941498996 0x36a07bc88d1246 0x73406d415383aa 0x56611080da82af))))) (q (q (q (q (w 0x36a046c24b0119 0x96406d415b84fa 0x58e2cb80da82bb 0x289a0b4c24b165d) (w 0x28cc06d416d8496 0x5ce6b780da82e3 0x36a0bacd3f01b5 0x92c54f417b9ac2)) (q (w 0x6b612588e48337 0x3cca0dcc24b168d 0x2f406d41c78496 0x72638480da817b) (w 0x36a0e6c24b1635 0x92c404419d833a 0x5060a080da839f 0x36a0e9c5d101b5))) (q (q (w 0x179c06d41d59616 0x776125884683b3 0x36a0efc55d01b5 0xcc06d41e184f6) (w 0x1be03780da8067 0xe2a06dc0051119 0x9520f1c7351a76 0x7d204ac097012a)) (q (w 0xa1c53e409788ba 0x2844068c35901a2 0x1e11e800683df 0x3960d180e50afd) (w 0x3a3c685818105b5 0x1bf43ba86ef106e 0x16f40df85a70b0e 0x7a0c0c9d715de)))) (q (q (q (w 0x1a1c54d401f9a82 0xcb46d341a3926a 0x24c20fac6d30d9e 0x19ba0fbcacb10b6) (w 0x1c4a0fcc59f0b32 0x1ac4a041fb81d6 0x2ac04d41fd923e 0x540cb822d0432)) (q (w 0x342c16d82df008a 0x26e0df8a5f13ea 0x342c1a781b71d39 0x24ac46b829106a2) (w 0x2ae13483630136 0x7fe19982071d39 0x13e417b8551008d 0x36c53f8a710996))) (q (q (w 0x25140418fa6808f 0x194c3d88941127a 0x9a404d8362841b 0x2dc40a28b028137) (w 0x7ec38d4145924e 0x8f410381f905c2 0xbfc17c81450522 0x1140cb82050136)) (q (w 0x17940df8a5f13ea 0x7fa022c2690b2a 0x2ac1bf82ff05f2 0x24ac46b898b0522) (w 0x435985e5008a 0x342a022c0db0dae 0x24bc003c297000e 0x83402288df131e))))))) (q (q (q (q (q (q (w 0x1bbc40b878b05a6 0x1bf4395877514c2 0x275c55386530f62 0x36a022c0db1f2a) (w 0x14043d040418082 0x1ee430281f71166 0x25fc0c6819116e2 0x7f437788170082)) (q (w 0xb4c28b858701b6 0x145c2c38f230002 0x275c57780db008a 0x10600082d31f2a) (w 0x2bf42be8c091021 0x516072804589fe 0x219a0c6c4eb03e9 0x22343bc847b0db2))) (q (q (w 0x342c17082f7031a 0xb4c4a08945037e 0x275c55386fd0eea 0xbdc05c418d8522) (w 0x331404d80751ae2 0x1794495891f125e 0x2984377878b0082 0x47ca86fd0eea)) (q (w 0xb8400a871280eb 0x1c6c0df8a5f047a 0xccc0cb82071d3a 0xdfc17f82f90092) (w 0x7e406d82690156 0x237c00340158522 0xa440fc818d002a 0x179416980db00ea)))) (q (q (q (w 0x1e2c02086d70d66 0x1cac3ba8a610dde 0x3e544eb8aa70dfa 0xbc453f40078002) (w 0x1a6c3bb8afd0c36 0x1e0008041000e 0x36c3f0810f1dd9 0x567ca86fd0eea)) (q (w 0x36c0e289d90cd1 0x25144a588550f62 0x1060008015000e 0x2192024ce7310f9) (w 0x1d6277818313b2 0x26e06d8f670139 0x151404ecd710c55 0x2bf474c857f0a96))) (q (q (w 0xf3a055c0051426 0x2a7406989d9025a 0x1d4055809b06aa 0x1040008015000e) (w 0x5603a891e800f 0x3e9c074807f0f39 0x36c49f893d128a 0x3bb2020c6530f62)) (q (w 0x36c00387e100d6 0x7f47ca406b9f2a 0xa203ac0db000e 0x4b46e5885310e2) (w 0x22ec1db818301d2 0x15fc294854b17fe 0x27641dc84ff0712 0x1ccc06d8019002a))))) (q (q (q (q (w 0x2bbc32987d30dfa 0x1ac003807513ae 0x2cc78340078002 0x18d4003402989f2) (w 0x6f417040078c76 0x7c46f3406b81d6 0x2ae134864c80eb 0x15fc6cf89eb143d)) (q (w 0x2e62a589d91d36 0x12cc189812902ed 0x16c5ef819503ca 0x36c37e877501d2) (w 0x275c553829103f2 0x1a1c058868f00b7 0x118433784fd15ae 0x275c55385890ce6))) (q (q (w 0x1f2069c0db0522 0x3d340698f59018a 0x162414881011e5a 0x399c3f08eed0e2a) (w 0x1c4eb8aa701b6 0x316275818a80fb 0x251449d87871285 0x2cea075c9411296)) (q (w 0x4541d1848b05b2 0x1c495892d124a 0x4560a28000821f 0xb2c0d1412980fa) (w 0x2764659412d9266 0x43c5738865142e 0x24bc49a8607025a 0x205c169892d123e)))) (q (q (q (w 0x275c55386ef106e 0x4a406d807d000e 0x79c0e186c0821f 0x1a3c4f285a508c2) (w 0x350405882130ce6 0x252c4a18b070eaa 0x2bbc16988c91282 0xa440fc84fd15ae)) (q (w 0x21d2096c9d7154e 0x62e0eb818313b2 0x286c06985590091 0x62c01e818302fe) (w 0x400280db025a 0x1c094810f00fa 0xf940698970807b 0x4b404d818b02fe))) (q (q (w 0x1f4094800101b6 0x1c01e8005021e 0x492024cf91007b 0x26c402680e30bda) (w 0x194c3e987e702ee 0x36c22e84491e5a 0x2026c9d7154e 0x1f67768015802a)) (q (w 0x1e940c189d910f9 0x1bd4342801c8137 0x252c1a688a90aaa 0x2cd453e811d136e) (w 0x250c14881ed041e 0x247c464893f128a 0x1c02486fd0e56 0x34e0cb80de803b)))))) (q (q (q (q (q (w 0x1202087c9d90245 0x397c0b284990192 0x23bc07b40c98aaa 0x14a436c80dd0afe) (w 0x117451488650286 0x3bb402b89251f1e 0x2eec3d8892d125e 0x1b5c06d80050ca6)) (q (w 0x1b0206ec049000e 0xd3c1a880e3036e 0x10e02186c704a2 0x3041078b3514fa) (w 0x2a9c0fc8a611cce 0x1dd4148806b13ae 0x9a406d80070dfa 0x25cc097804c81c7))) (q (q (w 0x13606d89d7154e 0x2cd453e80431409 0x38c02b804d041e 0x2a9c0fc8a6104d2) (w 0x1dd4148806b13ae 0x10e06d80070dfa 0x2cd453e83810209 0x37414880431342)) (q (w 0xf42d0801d01a6 0x1c02486fd14c2 0x9a41848926807b 0x1c024803d003a) (w 0x13fc2c14043925e 0x1b8a026ce9b1966 0xb2c63c884b0802 0x10ac021804d1266)))) (q (q (q (w 0x24d413489670c0e 0xb4c494892d125e 0xf43778845102e 0x1bf4530801d01a6) (w 0x2582021c049000e 0xf473380e3041e 0x1bf4530801d01a6 0x10c1488049000e)) (q (w 0x38fc0c58010809b 0x1c377878b05a6 0x134021801d007a 0x2cd40828a7c8023) (w 0xa4437e8a610022 0x10c15080490086 0x1bf43ba872b003a 0xb0435440118092))) (q (q (w 0x1c1698a53026e 0x3e44081401d8022 0xf60038001003a 0x1e842b185d3008d) (w 0x1a6c7928e3b1502 0x11e1358e188087 0x2a4c6c786470d79 0x1a0416a85870d0a)) (q (w 0x1bbc41b8b4b0d06 0xa1c10784fd15ae 0x132c00d893a8093 0x251449e8ba507be) (w 0xe1416a8a928037 0x664144801b0466 0x298c294834d1d5a 0x363c30283ff1166))))) (q (q (q (q (w 0x2b7c3c5872b15ae 0x83c37786fd09fa 0x161c081803d1cce 0x1c36b8001003a) (w 0x9da00dc07d0022 0xf4c2e0835706b2 0x15d42b88bd51472 0x1346a08838809b)) (q (w 0x24fc464807d030a 0x24f44a58943128a 0x1c00d800501b6 0xd642e6406b9282) (w 0x15c426883d306ae 0x14ec3fd40dd81b6 0x7ac06e88390aee 0x3b8c3628b7d18a6))) (q (q (w 0x232400086b300fa 0x24f44a58943128a 0x1bbc40b87df01b6 0x1ac2d080070036) (w 0x24fc46481ec80d7 0x1c4a1894500fa 0x1ae035801b1296 0x19c17c828917bd)) (q (w 0x25f44c18a3b1312 0x1bf43ba818711a6 0x435980db1cce 0x1c008807d0036) (w 0x11c433401b80d6 0x242035c6d9008f 0xb4443388f51aee 0x7ba048c607041e)))) (q (q (q (w 0x24ec2a3849b0302 0x1ba2048c0911baa 0x21c2bf83570a52 0x181c2be8d9f09fe) (w 0x250c4a58e9b13b2 0x2282043c33501b6 0xaec144857f16a2 0x1ba425180670a52)) (q (w 0x62c1aa860701ea 0xcd405380870136 0x13f453680010d66 0x1f400882d30032) (w 0x1c01e80050036 0x136460e8048807b 0x126c23d88891142 0x1f4169894900d6))) (q (w 0x2eec4a189450036 0x36c37e8a610ca6 0x1260088007007a 0x1246628d71008d) (w 0x6c03e80110ce2 0x1bf45308943128a 0x23c007007a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031802),(1,76473745420448901505458290),(2,215),(3,15772106807),(4,792724803412148267),(5,139103321686169),(6,1360118426701742121),(7,102815948431406),(8,131953878523959),(9,247607654820326878592253444111),(10,15101018170),(11,1035946124077326450),(12,1278066),(13,131956429242423),(14,9335174029560811831351),(15,846820508001719026425887457335),(16,986401031759044747),(17,15503982698),(18,69823730787106338311643196),(19,886458763679773548573985464342),(20,9187564028380088311922),(21,8539508527287539113596986302324758),(22,1117019166458748992),(24,824251650810216583),(25,68613440102104832433602606),(27,1035911483085217814),(28,76171477274744365570220119),(29,1121499123834839191),(30,131953878032430),(31,8539508527291191690521321964757014),(32,72543813782143566055137314),(33,5132066193687167667874672845209655),(34,16711950553),(35,1139542659602841655),(38,1393950400318525989961221351515585423931097104),(39,1139534413333717165),(40,792727552393306248),(41,3858494481121468927643319268737605650643869702),(42,66528037380161),(43,1139539363686473843),(45,19940793263454706391452774928140664850),(46,47834259308566),(47,8634058079942031892544),(48,8301971645119817506886),(50,616559730283776518244101374091),(52,911200040096166724809433808943),(55,9335174024062179360814),(56,827018908129600988872463540271),(58,101716906573991),(59,1823983689890152463),(61,11437373174605322526758),(62,1523770),(66,2028466291749516060052333485318150),(68,9150287690829002579996),(69,132506252427354),(70,78624343506991),(72,11734249538415247705646178277765921113608007250177434257004389472756162594),(73,12618090917005437362198),(74,1360131620841242641),(75,75259875432023017860251670),(76,16175022170),(77,1135044010395533377),(78,123709286916252),(79,56831271429373138104386641749061419026),(80,896375582989850704623424028763),(82,103371459598258603524243483),(85,13577312604388730609711),(86,93698650796019504145473591),(88,13356005718149585920045),(89,1121513417552896114),(90,15436218470),(91,1121523313090437255),(92,9187559536327681876083),(93,102816619323506),(94,64986515114352048893673518),(95,8338910223695779127410),(96,747786514153796188837176008718),(98,9187577553475373555922),(99,33067857354168633469377840186987115144480955891746),(100,626463856463079546645904564339),(101,8634089656823114342515),(103,11585037196439035723821),(104,940943842255763620476385353773),(105,1360219033223684131),(107,8855473083357954695210),(109,86),(111,11142914320168420458531),(112,18777373921610175765662462631118913550),(114,16980386008),(117,896344759624742164816829767744),(119,8892366527523834789912),(121,9335169517713907490961),(122,208915598712892),(124,842273747042017394),(125,36574249258405229039902754),(126,824258247879999602),(129,15705358563),(131,9187320822454533054599),(134,846825948758500339643409162262),(135,7464543300827229754234276172791855),(136,12214198298),(137,74961887331810686205321242),(138,16980385978),(140,307039356430458417006519058460),(144,97318390079534),(145,111230030490288337657004079),(150,5111746645579736857069875546775607),(152,103669853607938883508887577),(153,222846737750257574251306500102),(155,76473745587089785239273586),(160,986391134677852206),(162,16980582625),(163,76171182126842491328790570),(164,119303924539414),(169,100616522227758),(171,92919940833326),(172,102815813951534),(173,97318121644078),(174,11476983854),(175,1360149214235320362),(177,1859630),(180,1035943925054070831),(182,569508639874070957905364803631),(184,6899902023371278147630),(185,765704855117422638),(186,824256598612434990),(189,968374537145081902),(190,986399382491603083),(197,1121524965176066113),(199,842274297670320242),(205,569508639911113083534466506799),(206,1080966727187955758),(207,94018043199622),(208,98416089710726),(210,63473070155292609173970966),(211,92918531571846),(212,95117554827398),(213,99515601338502),(214,126455045496879),(215,9335174029561080242357),(216,1139534413333504153),(217,194621209362531),(220,8633918497493259206703),(221,11437526317883373985814),(224,463903200903553035),(227,8633846428353745231919),(228,8080516178030550474798),(229,100616656707630),(230,8633923006042299793455),(231,1053962721878499375),(233,9335065914029139451950),(234,9298276008673820950574),(236,76471457997153365717303342),(237,1022419930287661190),(238,11142482000992471924750),(239,842267148361449518),(240,810745249437671470),(241,10662731543242737508390),(249,1035928528602734689),(252,203417369485362),(256,842273745968218226),(266,76473745650164369412464754),(273,103371201177185291808202822),(275,9150269655536751869974),(286,11437373171306787553299),(289,792727004046802990),(291,846779546564911218),(295,846763051541692443),(296,11142342363015744405542),(307,1080943079768596527),(316,2271877482961575959455378239143952),(322,56628540211247),(331,8855473083357954695207),(333,6863017558367844589683),(334,100617462112370),(339,102816619585650),(340,828762947018973298),(343,1103481976277581939),(354,139102986346675),(358,8634058128870299140122),(360,131951059410991),(366,76473413581746696365514897),(372,1630361895557537869),(378,1013430327178821789),(389,79724190720046),(390,1035948325248606362),(391,121510733349021),(392,13355960682153648021546),(394,6752323568832181616776),(399,1540297598853333017),(403,76171182126839185881825367),(407,76171477301774759091503164),(408,123709554401361),(410,1966192),(411,119859250954267),(432,138550948626493),(433,11806425149670160793647),(434,1035946675981140177),(435,2515266397298923014271456770277404),(446,616567892599378012461369319538),(452,196828017123363),(454,76170812655968332265775191),(455,563008783401017429),(468,517970588104065111),(471,1612345298024603689),(478,247723820377620494),(481,136905372737755),(489,563012083009683516),(490,61149599567608199656656304343408771119),(498,563013182521303127),(506,1053953923772194957),(523,5369282607),(526,20771641853318680032148778686391533594),(528,12766687287315840819219),(540,1017933924591100018),(545,247614305093047990154204168202),(556,1013430326775996573),(562,1139531115805499549),(565,47832514355250),(574,69521278381151396816289907),(575,8338910223695174844530),(576,963886882650996851),(579,170160293181962034983775755310433935966214),(589,136351656902713),(593,563013732679901244),(605,1121499123901980838),(607,13356005721448725102666),(621,199027308847139),(624,2332724718724998253256490438705158),(626,129665780637790831972638742),(634,842273745229897842),(635,9298276037809067155484),(636,136903761952921),(638,416),(642,76473745564589931191795826),(648,72544182757539843632652302),(653,916146359718113035512694964274),(667,47152719195987749615919164),(675,123709756219537),(683,1139527816330846322),(688,508963386433069073),(693,32989308665882),(694,37782879758955350617096239),(697,6774572423133787505701352387002382),(700,100953940049993600305070094),(701,8634112118189757825074),(702,1245328),(709,194620672491619),(712,247615514129584102970457473038),(730,16107962480),(731,16107970672),(735,1360149214235320358),(737,76171477238698530349047922),(738,9150666053128802877545),(740,4612231017210795745367),(741,931039717331005828323848421448),(742,297137347494716228791800496162),(743,276899572657911084732245871725231149004965029429477410),(749,48384350765078),(751,1139531114798792861),(752,11585118278275161350194),(756,1085481871217631337),(764,1504258906229702670),(766,563013732679770189),(768,132506251927705),(776,190221619183627),(779,50583642456090),(785,7261716727097430492021553269448794),(786,130307229155533),(788,75264635300050911911919730),(789,1278096),(790,9335151492319476555933),(796,264949393471234821048244518918),(800,91277847448039477437923375),(802,14942407690241203429452),(809,428),(810,8892253978219175354504),(811,136905372737693),(812,1139547610090717298),(817,626472622134709627167687671923),(819,7708211984171665776226566818062434),(820,12323506031602050981952),(822,1823976541990764550),(824,9335133493865563725938),(827,134705409581170),(828,1490998),(829,124808731189362),(831,134155586650226),(833,124258908258418),(838,4612231017211802509372),(844,921139219441970303187357696050),(845,139104933027954),(846,136905641074802),(847,8634112174271494750222),(853,3948067150367910387726),(856,124259109585010),(860,121503618965592),(865,1837523629186318408),(866,563012083009724464),(868,9335174009766783688818),(876,139103321661585),(877,1035927974148694058),(880,9335174024612942643314),(881,170161290326085189071339062072786997805090),(885,767597786022712930382746411058),(887,413),(889,247615514129579597174357114895),(892,15435874401),(894,432),(906,1835160),(910,2312442300355490579888528234397714),(911,1824007879146037254),(914,3449143),(916,3514655),(917,3547451),(918,1121498023584948377),(920,1117015865104793657),(926,14794739135668052885538),(928,3187043),(929,1139547609419415666),(938,70730646769448624687939643),(946,842271545871089778),(947,827016490278295077665666449422),(950,9187514500331140153544),(952,1974318),(954,3547447),(957,76171182108771461058199608),(961,13208332681419566800943),(963,109412398879118454434881627),(967,8855486620552029077654),(968,3547457),(970,8080516178031825715357),(971,117657945956491),(983,9298280537014675341427),(984,3514703),(992,116004315774998),(994,1974416),(997,2028466291749516060052333485178886),(1001,3514715),(1006,1035926881885814886),(1008,15436873830),(1010,56630687907854),(1012,1116972981198831736),(1013,1053941280395296874),(1016,9298276030116244635762),(1018,544988887400505424),(1022,117659959230487),(1024,3383659),(1027,3481963),(1032,1278104),(1034,1080943082922696719),(1036,569520124632220564321810636822),(1046,139103053758554),(1050,409875400350056518),(1052,48384350666807),(1055,72544035498885959733739567),(1057,481941791085092944),(1060,100616656593031),(1070,1117014215837745266),(1073,1121520014421336178),(1078,7505115550092362133623752429551632),(1079,1135035763588563019),(1081,4612231007314721300560),(1089,113648177610738079072419930),(1094,1753174),(1096,846825948315481241548315213846),(1101,16644243576),(1102,4665404862538723675847114367557646),(1104,30790016974870),(1105,986399382491603098),(1117,14630912090),(1126,123155101335686),(1128,1008927275427774604),(1130,1008886590141939808),(1140,1135006073687965820),(1141,481917599077490714),(1146,911196409776442062087251296303),(1147,56630755123222),(1149,1117024661197946937),(1150,522480784801194034),(1154,103371201321300479883870230),(1161,12618608874393092939858),(1165,1134973634403524672),(1187,2031736),(1198,1666451723256750181),(1201,8486466127797655748697),(1203,111225787599529898595065903),(1204,1121520015696437393),(1211,79724190687278),(1218,8080637785666051260531),(1224,842273746773524594),(1233,8043753311868605218931),(1237,123709756498077),(1240,12765664862997775466522),(1243,94909310897861863928119343),(1248,98968060395688),(1254,8486322008206566809616),(1259,420),(1260,136904298438801),(1261,124259646742642),(1262,139100906021016),(1265,3481959),(1266,517972787932479526),(1267,842266599142613106),(1274,11142297321521979711530),(1276,846779546565165170),(1278,1745010702),(1279,981902930294153331),(1283,1835152),(1284,9003029041347177382002),(1285,138548666662977),(1286,986399381619105906),(1291,1121520016971473041),(1292,1121530462734835865),(1293,15101288604),(1294,1794204),(1301,1139513522008596634),(1302,1121520564580032626),(1304,3481935),(1306,517964540790104090),(1307,481935193746563098),(1308,563012083009585200),(1309,9298240005718076661856),(1311,9298280537015010918515),(1312,8264992611671437213754),(1313,424),(1314,13577312604387119996975),(1317,136354475212865),(1321,1139547610090455154),(1323,3481903),(1325,3449175),(1326,1099002566443196530),(1327,463901001410535438),(1328,3547439),(1330,626472622134709627167352127603),(1333,9150593984536427307062),(1334,3416445),(1335,1396214294466838550),(1340,3416411),(1341,9335169517714377220211),(1344,1139547609687883890),(1346,9335174000970690699378),(1348,623997044287575753677247668339),(1351,517972787932512298),(1352,13208413754460270542886),(1353,26391433527334),(1360,842274297670213779),(1361,1139544861982859464),(1362,94905289007702009469853725),(1363,3449203),(1364,6973707030560253460595),(1366,76473745650164369412382834),(1368,29922832695026112912244742),(1369,623996740100554288130782445682),(1370,124255217016946),(1373,1117021357562339383),(1374,13651153631026661179442),(1375,463901001343385614),(1384,842273747041992818),(1385,70730241085215083955568755),(1387,3416427),(1389,8043744285425212391538),(1390,76473745587107379573063794),(1391,58830449360938),(1392,6899902032168378056819),(1394,14020088508102268911676),(1396,98967590625448),(1397,14020088509751939129436),(1399,3449191),(1403,481918149437284378),(1406,136904298930380),(1407,1103484175300837491),(1408,123709890977992),(1409,12322934004627232448586),(1411,1053968764360220736),(1412,9187577558973267247304),(1414,1914056233065988110),(1415,109416273159245794571190314),(1416,13872514559911175979064),(1420,1135043461982617789),(1423,1121530463204606041),(1426,517973337956999210),(1427,15101264077),(1428,9150593986729276547159),(1433,35738154893360),(1441,123709823754385),(1450,517963990832963606),(1455,3154329622),(1458,544971292731129878),(1460,10470228112),(1465,14631010394),(1478,1657386792527921249),(1481,9187577558973266985127),(1482,1139540463198101692),(1496,123617277192009961460531234),(1499,563013732679901276),(1501,3514711),(1511,990912328303599755),(1512,75264635363109005894017224),(1515,1121520017039089872),(1553,108203325485551235583762519),(1555,11585118260682304167978),(1572,1558314196654506013),(1573,1121523315305160857),(1577,12987070831177098764368),(1584,1121530463137489065),(1596,114852565094406983399596124),(1602,1396214294534086678),(1627,1139531114798727325),(1634,139104932864208),(1652,103366643761299),(1653,1360149213027319825),(1663,562985691509047338),(1677,8486511180284925698087),(1682,1540279456911474743),(1684,183623811153967),(1689,1504264404458881038),(1696,126458199072832),(1700,1053962723422060682),(1707,224308023312483),(1710,1504261105521393678),(1714,9298172442927037055132),(1717,9335151511563211866284),(1720,123709286916241),(1732,990912328639144093),(1735,13355929156955920621615),(1738,1121524415823773900),(1742,13208337187767973240879),(1743,131955691233424),(1755,157233317101590),(1761,1135033558256771143),(1764,10470162497),(1768,981870491076845706),(1770,109412398870107955571154991),(1778,842273747646120104),(1782,136903225057464),(1784,990912328102273181),(1786,6899906535768945041562),(1791,968375087236792467),(1793,16644833400),(1799,1139513522210095258),(1809,1008926170479853643),(1812,183623408468015),(1813,1504258906229653551),(1814,1396163716999208998),(1827,109412398870107956040917039),(1829,126454038577217),(1836,6863017558368784269427),(1838,123617129618052973334986786),(1843,15705309290),(1849,123709554925713),(1850,123705595469969),(1852,123709555376273),(1858,136905372737756),(1860,123709823328401),(1869,136904298856605),(1875,166029410254886),(1878,11585037196439035723823),(1880,4612203994514123972650),(1885,1121523314298642585),(1901,6789108968389319221384),(1904,828762946549137542),(1905,131947905556544),(1907,119857237147713),(1910,15033909306),(1926,166029410197518),(1934,1835164),(1941,1080962878159519856),(1947,297137952068374072137322389544),(1948,104584701487576381735501911),(1958,15034171482),(1963,981883686357368922),(1964,16913268860),(1977,1000289707586574404256400736290),(1988,138548129792015),(1990,103371644061172647422779414),(1992,1892398),(1993,842273747645841542),(1994,1925166),(2002,109416051798313061766135850),(2003,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x232416980911291 0x1bbc42288171486 0x2b5c4a286fd14c2 0x53c1e9404989fa) (w 0x252c1b088a915ee 0x11c4a58049021e 0x25144a186ef102e 0xf400d807d0022)) (q (w 0x18145514047800e 0x10ac3708a4509f6 0x7434d8cc50206 0x205c02380110002) (w 0x1c01e801b0dde 0x22640c488b8803b 0x1442024c6d901e6 0x122033c2d1102a))) (q (q (w 0x740338d71198a 0x1f400880070ce2 0x46023803d0036 0x9a404d856d0315) (w 0x1c008801b00fa 0x760008047007a 0x2a9444c854712e9 0x99c4ec88b90312)) (q (w 0x744d689a10ada 0x4437e872b0002 0x1f400d803d008e 0x97c4fa4011800e) (w 0x33c2e7401b8412 0x1bf43958589018e 0x7e427e8ad715de 0xbfc4eb8aa70522)))) (q (q (q (w 0x2c9411a8332803b 0xebc417873d0416 0x250458382bb0d32 0x1cac46489430af6) (w 0x2a9c0fc8aef0dfa 0x11ac06d403d93ae 0x1f82023ceed0522 0xdfc1998197003a)) (q (w 0x3bb41488047007a 0x4432186fd0e56 0x399c00086b30dae 0x2b7200ec115000e) (w 0x124c15f82c50a0a 0x196452981370c52 0xb4c081801d0d36 0x18dc0028001000e))) (q (q (w 0x246c2bd401d8022 0x118402d403d9292 0x19bc33986870d1e 0x1c542c481010162) (w 0x399c06d8f590fc2 0x13f456b89d7154e 0x3bb41488007003a 0x314096888c808f)) (q (w 0x115416987550d0a 0x2c1c1488673007a 0x275c5538047123e 0x11a01ec007003a) (w 0xf0c7734015802a 0x26c3e285e113b2 0x1cac02380110002 0xa4401e801d0dfa))))) (q (q (q (q (w 0xa3c0094015802a 0xf63b880108027 0x2040f580d11561 0x8f40e08d9d0f06) (w 0x19040df8c27157e 0x25044a5803d041e 0x1bbc4228015123e 0x1bf4395877514c2)) (q (w 0x13f456b89d715de 0x1c73380db003a 0x2afc0cc8012808f 0x3d42b68cff184e) (w 0x21147ac87e106aa 0x83c37e872b0dde 0x399c0238eed007a 0x2003c007003a))) (q (q (w 0x5400880190cae 0x1e0088637000e 0x3aec630862d0005 0xc7434d8a850d92) (w 0x290c4f18c228007 0x4344b18f8c8023 0x2b72009c8910746 0x3e544a140158ce2)) (q (w 0x36c27083dd003b 0xf603f8079127e 0x1bc7ac804d0039 0x1742688455007a) (w 0x3e9c581816f11ee 0x3bb4047893f127a 0x278c1c48a310746 0x7606d87e11486)))) (q (q (q (w 0x35457f8b1f11ed 0xbcc176829b0b76 0x27942c481b50b4a 0x1c5418e8f951cce) (w 0x1f8452189e30746 0x1c33c800101b6 0x3c40a982f2807b 0x2ab403282f2808f)) (q (w 0x19e418e82150e86 0x7840044049800e 0xbb4143829d19fe 0x128c3428b930616) (w 0xc2c0248f5906aa 0xc740238eed119a 0x19e47ca8e670e2a 0x7401e82a9000e))) (q (q (w 0x1c33c8715063a 0x4ec29340098002 0x1747a6845507de 0x5b446680d50126) (w 0xe8c78e80070cf2 0x36c3f086531776 0x212418a819a803b 0x1c33c80f1005e)) (q (w 0x3d6455480c8807b 0x3d3475881b50276 0x399c049820f13ca 0x5b4466801d01aa) (w 0xc747768f1d000a 0xe8c00386790e2a 0x36c3f086531776 0x3b40d68eda803b)))))) (q (q (q (q (q (w 0x3c7401e801d0536 0x1c33c8715063a 0x105a00ec0090002 0x3d3201ec93d1dc6) (w 0x15ac08d850d0a4e 0x11543a18f5906aa 0xa1c47b805d0996 0xc7417982ed01aa)) (q (w 0xf6406d83a30e2a 0xf471585bf036a 0x295c5188009003a 0x3bb43f083a31486) (w 0x4003867901b6 0x3a242508e788013 0x276440884ff1432 0x19e40008009003b))) (q (q (w 0x2c9c1cc4009800e 0x13fc18e8d9f1bda 0x281c315857d1d36 0xf600386790002) (w 0xf419a8f910011 0xf431d80088093 0x93c475404d866a 0x3340d5828700c6)) (q (w 0x2aa472c82ed0536 0x399c1078ea7036a 0xf400480b7009a 0x1c5418e8eed1e3a) (w 0x295c02480070cf2 0x16e00083351486 0x42418785d306f9 0xd540b088d1136e)))) (q (q (q (w 0xce4756811b069a 0x19dc6c7880b0e56 0xc7ac85870cf6 0x1c33c87151e3a) (w 0xa1c7768e67041e 0x200440b83d480cb 0x842dd8f4d1baa 0x2cc1d983990b72)) (q (w 0x68403180651d76 0x1417982ed01da 0x2dc024831d1dda 0x3d640268e670c0e) (w 0x2478e805b0006 0x19e438a803d066a 0x2baa010c001000e 0x140429486d10d0a))) (q (q (w 0x4ec0be85250ba6 0x3d341ec8439119a 0x391c6ea85f30b0e 0x3a9c3ad8ad714da) (w 0x83c3038021036a 0x3bb405b804d1cce 0xc7ac8049063a 0xcd40048f1d00b6)) (q (w 0x1c33c8715007a 0x401e801d0002 0x1dc4001c0070cf2 0x9742f485a48013) (w 0x399c06085891b1e 0xa00eceed0006 0x17e4215801d0c6a 0x194c3d887e10746))))) (q (q (q (q (w 0x290c4f184fd15ae 0x20c06d86fd14c2 0x28d404540098012 0x27641e18529066e) (w 0xc3e280091d0a 0xc31b80db0002 0x763e280028013 0x28c0be802f0119)) (q (w 0xf7c12e8f4d0caa 0xf6431a8e670182 0x28c43b880831c56 0x1f8437e8a4314c2) (w 0x1b41c98eed01b6 0x1c5418e8029088e 0x1c33c80190cae 0x400e80030012))) (q (q (w 0x2352000c0030c6e 0x1394329400383e6 0x149c0b48984800f 0x269c6e189e48013) (w 0xca4000401d933e 0xa61578d6a8043 0xbe0008cb71e39 0xf64ce8eb11365)) (q (w 0x269c2e28abb1621 0x1bbc41b8915134a 0x13614c80008093 0x202dc36b0001) (w 0x8940004063843e 0x19e3b2800080cb 0x2035c13f0001 0xd04000406d827a)))) (q (q (q (w 0x1e619e800080df 0x203ec1390001 0xd0c000407f826a 0x21e1a380008103) (w 0x2045c3490001 0xdcc000408d868a 0x28e1a580008123 0x2053c2a70001)) (q (w 0x564000400f801e 0x2ce15280008163 0x205bc33b0001 0xcfc00040c186de) (w 0x31e0108a40818b 0x2066caa10001 0x283400040cf9322 0x3764f3800081a3))) (q (q (w 0x2071cce90001 0x5c400040f5945a 0x4166c4800081ef 0x2084ccb70001) (w 0x37d4000410d9bca 0x45652e8000821f 0x208ec9f90001 0x383c0004125831e)) (q (w 0x4b601083668253 0x2097c0210265 0x2acc00041338b86 0x4de5e78000826b) (w 0x209cc1db0001 0x6e4000413b848e 0x4fe6f88000827b 0x20a1cad10001))))))) (q (q (q (q (q (q (w 0x72400041598f2a 0x5960e6800082c3 0x20b6c19d0001 0x5040004171839e) (w 0x5de2ef80008283 0x20bec4bb0001 0x804000403b8076 0x61657080008303)) (q (w 0x20c4c0210e39 0x13c000418d89ea 0x63e4d58000809f 0x20c8c9dd0001) (w 0x74c00040bf817e 0x66e3338000832b 0x20cec1d50001 0x77c00041a183b2))) (q (q (w 0x6ae22c80008347 0x2056c0ad0001 0x41c00041b99f26 0x6c60d88000820f) (w 0x2019c0330001 0x119400040f981f2 0x2ee05d80008383 0x10a000ca2b0001)) (q (w 0x7047ac40218042 0x1f845478eb107b2 0x81419a8e671e3a 0x16240cd40439f2a) (w 0x3c743f08f5900da 0x10c01783351cce 0x1bbc5218845100e 0x2dc6b5402f9f2a)))) (q (q (q (w 0x1f02021c69b14a6 0x1b41d18d4901d2 0xbc05880190fc2 0x66e7ca867901b6) (w 0x3a41438b650059 0x380c00c806d0146 0x19e406d802f0336 0x17740ab8202805b)) (q (w 0xf6406888a3033e 0x181c52188070be6 0x1b4396815b006a 0x6438a8a07066a) (w 0x2c457480431eb2 0x3d47338205001e 0x4dc27c81168087 0x5cc294806701fe))) (q (q (w 0x27041e98321006a 0x28c06e834d0182 0x1b40848f59010e 0x6438a8a07066a) (w 0x399c01680f50086 0x3e54081802f000a 0xbe33182ea805b 0xd618d81cb02f9)) (q (w 0x8fc0a9818d0485 0x1a340ce40438352 0x5dc0468f59069a 0x380c78e806d02da) (w 0x19c61180a680cf 0x278c733816d1c06 0xb43f080db1486 0x11c0d140679f2a))))) (q (q (q (q (w 0xd418e8159019a 0xb438a8f1d00ce 0xc3f4402d8ee2 0x38c01480808007) (w 0x11e26584c48053 0x3e54033c62312e9 0x232402040cd88ba 0x19e40c387e11e9a)) (q (w 0x10bc3794041805a 0x23dc3f28835077e 0x260471183a31086 0x25b406d80e91f2a) (w 0x260c4bf897d11a6 0x1dc401680411222 0x1f846118e028083 0x278c0b680db1cce))) (q (q (w 0x3e5402087711486 0x3e40d08b1881a3 0x5c00181a30276 0x2fc08a86b102f6) (w 0x3e5408180d1014e 0x68a001c041005a 0x20d200bc00f020e 0x3d341d1845d07be)) (q (w 0x3e5406d8e670fc2 0x4e401940d1805a 0x1c5478e80bf02ea 0xd406880a7000a) (w 0xe01680410006 0x2992016cb190cfd 0x2c3c4a14033816e 0x25ec75889728083)))) (q (q (q (w 0x20205bc97512e2 0x2742c1402d805a 0x132c04ec0050196 0x352422a84731226) (w 0x1400180f715a6 0x3e543298bbb01b6 0x2dc188838c8197 0x132c07287710092)) (q (w 0xc02080e90056 0x201c4eb867901b6 0x3460658f951486 0xa4048800b0321) (w 0x3e5400181950ee2 0x25c2005c0d1040a 0x12419a8011071a 0x3e54005801181b6))) (q (q (w 0x2e3b889470196 0x42014c06d1435 0x44c48984cb01ca 0x46c3b88029019a) (w 0x290c5dd89e30016 0x36c00280030ca6 0xb742be400b9f2a 0xda008c1b10122)) (q (w 0x36c7398e750996 0x2d40a4857e806f 0x36c074803710ba 0x2c01bc0190cf2) (w 0x11f41b2400b8006 0x125c5e8404993fe 0x13ac4ff83650092 0x28fc1e489a28093)))))) (q (q (q (q (q (w 0x1243b68bd7072a 0xe344cb404989d6 0x2c22065c0b70126 0x3466b8844b0d3a) (w 0x15fc2a28f950139 0x2c045a18b68813b 0x27427d84ff15fa 0xe041e9409d831e)) (q (w 0x3ac0c5809b1472 0x290c4038145066a 0x15fc29485830856 0x2747ca877101bb) (w 0x1a071c0030016 0x27426584ff0ffa 0x36c001800b01c6 0x63c00c4007800a))) (q (q (w 0x3e245db818a81c7 0xcd445d85790cd2 0x14a44ed8a090d0a 0x160c2bf842b01a2) (w 0x1ec4002801501b6 0x3e540b180e30ca6 0x1dc400380450006 0x2522003c0030016)) (q (w 0x1e1c474400b803e 0x3d5c3ee87eb1e56 0x7e1718a88802b 0x286a022c1750a0d) (w 0x3de00180d1831e 0xce0268033014d 0x3fe0c886d91b91 0x2fc52188070082)))) (q (q (q (w 0x457481cb017a 0xc019808d0252 0x3dc7ca80070206 0x6058800f040a) (w 0x10cc43780fb090d 0x39c34f85150226 0x32c22e816f02d6 0x194c3e98bbb01b6)) (q (w 0x2dc521880709b6 0xce4eb8aa712ba 0x1a7a020c86d10d5 0xca039c073086e) (w 0x1ca405b80db0842 0xce32987d31776 0x8140008005017e 0x5b47ca81030006))) (q (q (w 0xa000c0f7000e 0x146c046c09101fe 0x21c0518287000a 0x50c4eb8aa701ee) (w 0x2de7ca80070002 0x43c29b801d12d5 0xd340a181b50396 0x484086401d810e)) (q (w 0xc2c0dc40ff82b6 0x3fc00e824312ee 0x28c14380730082 0x2a9c05b800500ce) (w 0x251c52189d713c6 0x3e5407b80010286 0x36a000c00702da 0x3540b08bbb0196))))) (q (q (q (q (w 0xc5c0d782ef0ca6 0x5c574810d0176 0xd47ca8205001e 0x1e3c3d74017800e) (w 0x90a00ec4eb061a 0x26145698059003e 0x434027823f003a 0x21c05180b30076)) (q (w 0x28a00ec143006a 0x21fa00fc04f021a 0x13ec27f885912d2 0x3740bf81790306) (w 0x3ac01dcf950006 0x7400f8a43100e 0x401a80170286 0x1dc47ca80070006))) (q (q (w 0xe5c02286248003 0x68c319817b0726 0x3e54003806b172a 0x4062806f001e) (w 0x37fc770401d8006 0x446e8401f82f6 0x1040ae802e8083 0x3e54003806f0162)) (q (w 0xc00080c5001e 0x57405e400f803a 0x1c00e800f017e 0x1bc0588f950206) (w 0xf44d2400f8002 0x30c023877a803b 0x7c0d182f705ce 0x2c4003817b017a)))) (q (q (q (w 0x74019800100de 0x5b4102800301ee 0x760078f95000e 0x740998ab50269) (w 0x3e540818007001e 0x3e3b880010162 0x76026807914c9 0x7e7ca80570005)) (q (w 0x7c002808d0599 0x408d801d0102 0x1c0278f95001e 0x3e400c401d8006) (w 0x76003800f003a 0x69c0b980310af9 0x55402d80c1002a 0x1f403f8f95000e))) (q (q (w 0x5e427b80810002 0x7400780f701d6 0x567ca8a43100e 0x26c40898abd10dd) (w 0x36c0148067019a 0x2a9c00a8287000a 0x290c4eb87d313c6 0x408d80030ca6)) (q (w 0xb200ac01d1f2a 0x7400a80a70d62 0x3c7ca8103000e 0x5600b800f8ee2) (w 0x27400bc03b0599 0x46c7ca8003000a 0x47200ec00f0002 0x13ac6b2401f8086)))))))) (q (q (q (q (q (q (q (w 0xdec00f8141017e 0x294c35880f9156a 0x40c00e811d01ea 0x3c00180011f2a) (w 0x29a00ac015000e 0x1c001800f013a 0x12400b401d802a 0x29c086804f003a)) (q (w 0x408d8f95002a 0x1c00780350006 0x3a402e40018ee2 0x88c5948a6b08ba) (w 0xe3298bbb111a 0x2003c3e510e9 0x1bac48840019f22 0x5602f894a801f))) (q (q (w 0x5e14b88fb1c59 0x290c52b815f01ad 0x7610280010db6 0x25240df8d411521) (w 0x5c52189e31282 0xa1200fc9d70e4a 0xa1c045402984d2 0x2ccc450834d005b)) (q (w 0x3a4014899d0606 0x7c134867901b6 0x1406d8679002e 0x400e89d70e4a) (w 0x3403b8f72802f 0x290c52b8abf1526 0x814051400d837e 0xa4c145800d003b)))) (q (q (q (w 0x6fc71682e1050e 0x1c944a088c9127e 0x22d2006c0e913ae 0x6fc4e68d1b13b2) (w 0xa1c00e401f8002 0x60c00f82e104a2 0x3a4006818702f2 0x290c52b867901b6)) (q (w 0xcd400089d70e4a 0x760c58e66801b 0x322006c00d002d 0x3c7438a80178122) (w 0xb200fc005028a 0x24fc13c4029840a 0x2afc1c181e90456 0x5fc077402d94be))) (q (q (w 0xbe4a086f902f2 0x190c3e2808f0059 0xb840cc828b0106 0x19e407481bf05be) (w 0x44eb872501b6 0x290a006c00d005e 0x1b64725402d961a 0xc63f080b51282)) (q (w 0x2322019c0270971 0x21a01ac19701be 0x5440448167038e 0xcbc63c834d0a52) (w 0x25244a189450246 0x7440be403b8236 0x20c0ee403d8636 0x40be89d9036a))))) (q (q (q (q (w 0x1674055898e8083 0x132c73940438b36 0x7c0368f1c808b 0x2a4097401f828a) (w 0xf6402583a5130a 0x52c21a8d33082e 0x36c0028f1d127a 0x11e08d85091192)) (q (w 0xa2024c09b1311 0x36dc04b802d0236 0x3c747a680c70106 0x1ca407486d7028a) (w 0x22ea014c0db0ca6 0x5a025cb7313b2 0x63c408401780da 0x11c6db404d94f6))) (q (q (w 0x1ec43948083128a 0x17f422140478ca6 0x2d7c210812b099e 0x10bc221404f8d0e) (w 0x1084095859100ba 0x24ec6db84cf08ba 0x23244a48945007e 0x2eec39480e90106)) (q (w 0x2a9c4ae86530fa6 0x10bc2c8403f93ae 0x17430884cf0886 0x11745aa84210106) (w 0x25ec4d689b311ce 0x194c3e98bbb0e52 0x3c7400b871480af 0x2cca00bc005009a)))) (q (q (q (w 0x8b4096404d815a 0xd8c14581b7005a 0x20c0078e2d04d2 0x1b5c07287311306) (w 0x1e440bc81870cf2 0x1bf453080d30eea 0x36c37788170086 0xcd40278f4c80b3)) (q (w 0x1ca40028a4b0006 0x34c32987d31776 0x16402b86fd14c2 0x10c4eb802b0996) (w 0x19e407486ef102e 0xc0c026400381b6 0x44ba897904d2 0x13637e877501b6))) (q (q (w 0x121c28783310849 0x108402e83bb074a 0x36dc08d804d08ba 0x2eec3d887290106) (w 0x298406986530fa6 0x1bbc40b80430dfa 0x275c01584cb0002 0x2042026c0db01d2)) (q (w 0x252c09180b9142e 0x205c00f8943008e 0x19e407480010dde 0x252a027c63b01b6) (w 0x3a400b8db70076 0x205c32987290cf2 0x406d86ef108a 0x357201dc63b009e)))))) (q (q (q (q (q (w 0x24140a2893d0aea 0x5404189431276 0x22fa027c0db000a 0x22ba02cc97b023e) (w 0x25ca02dc8b707ca 0x47c0a6814f15ca 0xc9c6db805900b6 0x1bbc42286530e52)) (q (w 0x3a4027405981b6 0x194c5dd87b10cf2 0xec00080db0c76 0x19e4002803b007e) (w 0x5a01dc00101b6 0x5c40c24017803e 0x20c036802d040a 0xcd413480d11e3a))) (q (q (w 0x7e000863b0076 0x10ac74d83e51e99 0xa402c804912ce 0x3a419a801d04d2) (w 0x406d86ef102e 0x13402b4029830e 0xac00184cb01ca 0xec021801f0052)) (q (w 0x18ec37789d7102e 0x36c33c80e90002 0x2001c6370b42 0xc006811b0222) (w 0x360368a1c8007 0xf6425786b90a49 0x1b47718d33082e 0x20c0238f1d127a)))) (q (q (q (w 0x36c32987b1128a 0x292a00fc00101a2 0x21c01e834d004a 0x9a4016820502b2) (w 0x3c744c18f590106 0x10ac6944025830e 0x344012402985ea 0xc00b801f001a)) (q (w 0x133479c40178002 0x36c771809f0ae6 0x31244a5401f928a 0x204431588a90db2) (w 0x51431d8014804b 0x39c5aa401581b6 0x17f43f6866d0c8a 0xf9434385c90b16))) (q (q (w 0xc7c44481b11296 0x24f401280151292 0x11742108611003e 0x168404189451276) (w 0x1f4c5dd87b10e52 0x1bf453080350ca6 0x44eb8aa712ba 0x56002801701b6)) (q (w 0x46200fc31d02f9 0x185c47e83db0922 0x20408d82870a2a 0x1f4c36b8091010e) (w 0x8a015c45d0ca6 0x1540158f5907ca 0x8140da801f1496 0x20c134802d04aa))))) (q (q (q (q (w 0x3c7438a8f4d1306 0x2a9c4ae86fd14c2 0x61c00280db13ae 0xf9400e402382f2) (w 0x12c0a2863b0092 0x54011818701b6 0x760008003002e 0x372440886d909ed)) (q (w 0x18ec008402b82f2 0x220c1f288968023 0x22ea01dc0db000a 0x1a1c01d8e75000e) (w 0x39d443e400781b6 0x18ec01c80071416 0x60c06d86ef106e 0x74015801102fe))) (q (q (w 0x400b80150046 0x22003c6370006 0x1b404187e507b2 0x36c00287e11e3a) (w 0x1c0018a1b0023 0x124c01440158002 0x240b4848107b2 0x1ec400a806d0356)) (q (w 0xc00280110ca6 0x45a004c001000e 0x132c18e801f035a 0x24c1d48e0301aa) (w 0x1f8438a8f4d01f6 0x2a9c4ae86531776 0x4600280db13ae 0x10ac1d4882d0b01)))) (q (q (q (w 0xc407285f90996 0x12846b2401581b6 0xac50c84ff0afe 0x20445b9845d004a) (w 0xc742be401781b6 0x7619a89d90082 0x39c44a8053111d 0x1ec444d801301b2)) (q (w 0x257432987d31776 0x1406d89d7154e 0x1c407d87668027 0x257419a8e75016a) (w 0x4c00289d7154e 0x20c00a8017003a 0x4432987d30f62 0x36c37e8a61006a))) (q (q (w 0xc00380010012 0x3c3403080108027 0x1bf420b8a610856 0xe8c04180090132) (w 0xc0038013005e 0xca001c0db0002 0x9a401640078746 0x6442ab80f28013)) (q (w 0x4600180190afa 0x22244a081310015 0x2eec02284b68017 0x6fc1d182df0ee6) (w 0x126c44d800b1c96 0x19e42be87fd13b2 0x1c5400280db0032 0x2e00180010c76))))))) (q (q (q (q (q (q (w 0x22246a080d9044d 0x276406d80050c76 0x1c542be80030032 0x5fc00488988027) (w 0x3e410280010106 0x18d400c80130006 0xc7a004c0030016 0x194c0d28bbb08aa)) (q (w 0x2e001888909b2 0x1fb422181b305d1 0x357409584290027 0x6f41c783df0e3e) (w 0x2bc0528e2d111e 0x1ec45dd877515ae 0x13f435589fd1142 0x227c44b86530dfa))) (q (q (w 0xef4005817f1126 0x20c24d80111136 0x19e42be87fd13b2 0xc00280db0032) (w 0x2e38a80010012 0x40c087970279 0x2d7a008c003014e 0x4444893901b2)) (q (w 0x2c00280110236 0x28dc44740158012 0x36c0bf800d112e 0x14008811b0002) (w 0x2600a80090016 0x1743ba8aef004d 0x1b4c34e8d948017 0x2006c0030d9e)))) (q (q (q (w 0x20c0704007800e 0x24fc46480db1dc6 0xe940424011927a 0x20e42ed842d0862) (w 0x2324074841d10e6 0x5606d84d3127e 0x5e52d8aef0065 0x3e9c3d9800b0f59)) (q (w 0x1400080831a82 0x3a43f0893d01b6 0x2e33c863b01b6 0x2c00ec6350b69) (w 0x1d7439280168017 0x36c04183a304aa 0x36c07482690002 0x2c0c38d1b0cf2))) (q (q (w 0x74000863b0fc2 0x3b4078819e8017 0x3f403a40178012 0x18c00b80cf05de) (w 0xc05380f900ca 0x10ac44e401d8012 0x3a6c04182d1107e 0x36c000863b13b2)) (q (w 0x2400e800b0c02 0x64a00fc0030032 0x15840df85bd03c6 0x44a289411292) (w 0x8e00481010006 0x27f4599811b0159 0x275c04182690e4a 0x3a44ce89990606))))) (q (q (q (q (w 0x18ec000802301b6 0x15bc0048601003e 0x52c00e86790016 0x962f280030032) (w 0x275c52f872500f5 0x940df80db0106 0x7c31d80010046 0x2c2b780090c02)) (q (w 0x640a5801d0cf2 0x2a02005c5e50006 0x2b7200ec0910aaa 0x2442ab80210206) (w 0x140048003003a 0x314c0f58f36803b 0x2e343628d33082e 0x24f406d80831dc6))) (q (q (w 0x181c37788170fbe 0x1acc73386370b6a 0x745218a311eb2 0x433c80030032) (w 0x1c3f0401f8016 0x1c94074801f000f 0x19e44eb8aef14b6 0x2bc450401f81b6)) (q (w 0x6dc2e6812f05f2 0x9541048211037a 0x3a40418db7005a 0x290c52b818711a6) (w 0xf0406d86530e52 0x16d4034826912ce 0x1acc0a585a10c6e 0x747ac86ef102e)))) (q (q (q (w 0xc00c801f030e 0x433c800b1cce 0x1c9407480070a12 0x19e44eb8aef14b6) (w 0x844221400781b6 0xe3c210842f1c52 0x25f47338e23028e 0x13f453c8f5911a6)) (q (w 0x290c51889d714b6 0x3d3406d86530e52 0x18dc2da89670b6a 0x399c7ac86ef102e) (w 0x6400f8187003a 0x19e400580010006 0x2a40c4401d800e 0xa1c15a82ff08fe))) (q (q (w 0x346c40c801b1c5a 0x1c00e81030fc2 0x275c521872514ae 0x7c0c3897d11a6) (w 0x4733800501d2 0xc06d86790016 0x7041fa88d0800f 0x281c00580910aaa)) (q (w 0x6e001801900da 0x1ffc36186910b95 0x12fc17482091cba 0x6943f8858715be) (w 0x20dc00180010b42 0x6fc537401d8dde 0x7408187e10d06 0xc3c1ec87f5076e)))))) (q (q (q (q (q (w 0x41429385290a9e 0x24f42698d2508aa 0x380c73388c9127e 0x13f456b80e9000e) (w 0x44eb8a5b0e4a 0x1b406d86790016 0x6c7ac80030032 0x2ec46ab82e8803b)) (q (w 0x9a44b383630dc6 0x399c00185b51476 0x205c3c584fd15ae 0x3d6400580010dde) (w 0x19e40038e030606 0x346c31b88d312fa 0xc0c71681b7037e 0x380c00d801d030e))) (q (q (w 0x44eb8725000e 0x16d200dc0db0cf2 0x400d8f4d0022 0x592008c6370cf2) (w 0xbf414381890452 0x6fc0dd8e2d05c2 0x349422f80110fc2 0x232449f893d09a6)) (q (w 0x1c9407480071c06 0x2c00089d714b6 0x6c7a680db0cf2 0x4600180190122) (w 0x4b411a82091f49 0x1e2c0008363056e 0x76469897d0dde 0x346c00e86370b69)))) (q (q (q (w 0xc0c0078e2d036e 0x399c36b8011030e 0x380c00180190296 0x1c9427e8ad7000e) (w 0x19e4005800113ae 0x3d32007c01b01b6 0x3c7ac801b002a 0x19e40038e03127a)) (q (w 0x4ac38f80128023 0xe3c2108d5d1c52 0xc0418e23146e 0x2b5c53c8e6701b6) (w 0x28c44eb8a5b09fa 0x432987291486 0x234c4be8f4d0016 0xc0c71681bd037e))) (q (q (w 0x3c7ac8011030e 0x44eb87250036 0x1c70180db0cf2 0x42c0288016800f) (w 0x6d412e80cf024a 0xc0008257005a 0x290c52b82050012 0x1c07c8083001f)) (q (w 0xc0008019140e 0x1c94642808a800f 0x46c06082f7040a 0x2b6c006802d13ae) (w 0x312c59382d113fa 0x218c4ec80e30106 0x64300800509fe 0x3a400080070012))))) (q (q (q (q (w 0x1600180db0cf2 0x176c51884cb0051 0x4fc22a83d91486 0x6406d854b0356) (w 0x3600080070006 0x64c39a87410141 0x15bc0808003011e 0x6c44a585a10296)) (q (w 0x460048601128a 0x6f43e584cb0bb5 0x10f421d82110b0a 0x23d4675842b012a) (w 0x2514008885d10ce 0x24fc4a1894b1276 0x1bbc40b84fd15ae 0x345218a57006a))) (q (q (w 0x2c0d880e9000a 0x64300867901b6 0x400380090006 0xbe40de86388023) (w 0x94c12a8abb05fe 0x49c2db826906c6 0x10c5218a570f16 0x27f437788170022)) (q (w 0x1400580010c02 0x6406d867901d2 0x2e00180070012 0x25e44ba830306c5) (w 0x27f408d80ad0016 0x275c39286ef0f16 0x36c0748005001a 0xc00c86010cf2)))) (q (q (w 0x4400080070012 0x297a002c0010106 0x276404180b505a2 0x6430086790002) (w 0x1400380090006 0x1c0018005006e 0x3c168802c800b 0x3e41028001000a)) (q (w 0x404180190c02 0x1c00280030012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h95 h96 h97 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R u119 Z2739 119)⟩,⟨⟨(R u39 Z319 39),Z3921,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1224,(R Z2114 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z565,Z4031,Z565,Z565⟩,Z1400,Z2269,(R u63 Z3266 63)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4136,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,(R u16 Z1620 16),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,(R u39 Z1971 39),Z2787⟩,⟨⟨(R Z401 u80 80),Z3941,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1268,(R u98 Z2160 98),Z2997⟩,⟨⟨Z625,Z4051,Z625,Z625⟩,Z1440,(R Z2324 u111 111),Z3327⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4158,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1754,Z2594,Z3651⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,(R u82 Z1115 82),Z2037,(R u119 (R Z2855 u103 103) 119)⟩,⟨⟨(R u65 Z449 65),Z3981,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),(R Z3094 u59 59)⟩,⟨⟨Z664,(R Z4073 u96 96),Z664,Z664⟩,Z1490,Z2354,Z3495⟩,⟨Z936,(R u34 Z1811 34),Z2654,Z3718⟩⟩,⟨⟨⟨Z244,Z3900,Z244,Z244⟩,Z1186,Z2080,(R Z2911 u128 128)⟩,⟨⟨(R u15 Z525 15),Z4010,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3197⟩,⟨⟨(R Z718 u80 80),Z4116,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1516,Z2374,Z3542⟩,⟨Z970,(R u39 Z1867 39),(R Z2697 u114 114),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u98 Z1936 98),Z2756⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z3925 u96 96),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1236,(R u34 Z2122 34),Z2968⟩,⟨⟨Z595,(R Z4035 u96 96),Z595,Z595⟩,Z1407,Z2276,(R u63 Z3270 63)⟩,⟨⟨(R u16 Z789 16),Z4140,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u34 (R u1 Z1666 1) 34),Z2499,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2794⟩,⟨⟨Z406,(R Z3946 u96 96),Z406,Z406⟩,Z1277,Z2170,Z3004⟩,⟨⟨(R u15 Z632 15),Z4057,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1447,Z2329,Z3337⟩,⟨⟨(R u82 Z902 82),Z4162,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1770,(R (R Z2619 u55 55) u59 59),Z3680⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2054,Z2878⟩,⟨⟨Z486,(R Z3987 u96 96),Z486,Z486⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3113⟩,⟨⟨(R Z670 u79 79),(R Z4077 u96 96),(R Z670 u79 79),(R Z670 u79 79)⟩,(R Z1498 u125 125),Z2358,Z3501⟩,⟨Z941,(R u98 Z1828 98),Z2665,Z3724⟩⟩,⟨⟨⟨Z283,Z3904,Z283,Z283⟩,Z1191,Z2089,Z2922⟩,⟨⟨(R u15 Z531 15),Z4016,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1381,Z2254,(R Z3201 u61 61)⟩,⟨⟨(R Z723 u80 80),Z4122,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1526,Z2378,Z3553⟩,⟨(R u18 Z981 18),Z1886,Z2707,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3816,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1039,(R u98 Z1943 98),Z2767⟩,⟨⟨Z357,Z3931,Z357,Z357⟩,Z1248,(R u34 Z2134 34),Z2977⟩,⟨⟨(R Z612 u80 80),Z4041,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1415,(R (R Z2299 u47 47) u61 61),(R u63 Z3274 63)⟩,⟨⟨(R u16 Z796 16),Z4147,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u34 (R Z1729 u2 2) 34),Z2525,Z3619⟩⟩,⟨⟨⟨Z175,Z3848,Z175,Z175⟩,(R u18 Z1087 18),(R u39 Z2016 39),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z424 1),Z3952,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,Z2185,(R Z3017 u114 114)⟩,⟨⟨Z638,Z4062,Z638,Z638⟩,Z1464,Z2333,Z3465⟩,⟨⟨(R u82 Z910 82),Z4166,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1792,(R u119 Z2626 119),Z3686⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2058 u103 103),(R Z2884 u55 55)⟩,⟨⟨(R Z509 u66 66),Z3998,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1334 82),Z2228,(R Z3121 u123 123)⟩,⟨⟨Z681,Z4085,Z681,Z681⟩,Z1502,Z2363,Z3521⟩,⟨Z952,(R u98 Z1838 98),Z2678,Z3738⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3910,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1200,Z2096,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,(R Z1391 u123 123),Z2258,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z735 15),Z4127,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1535,(R u16 Z2448 16),Z3577⟩,⟨(R u82 Z998 82),(R (R Z1899 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1048,(R u98 Z1950 98),Z2779⟩,⟨⟨Z392,Z3936,Z392,Z392⟩,Z1262,(R u98 Z2152 98),Z2991⟩,⟨⟨(R Z617 u80 80),Z4047,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1428,Z2309,Z3321⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4154,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3635⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,(R u82 Z1103 82),Z2025,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3087⟩,⟨⟨Z652,(R Z4068 u96 96),Z652,Z652⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3488⟩,⟨Z924,(R u34 Z1800 34),(R Z2644 u123 123),Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3895,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u119 Z1168 119),Z2067,(R u119 Z2891 119)⟩,⟨⟨(R u15 Z519 15),Z4006,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1355,Z2233,Z3188⟩,⟨⟨Z707,Z4099,Z707,Z707⟩,Z1509,Z2368,Z3536⟩,⟨Z963,Z1852,Z2691,Z3746⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z3915,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1208,Z2106,Z2948⟩,⟨⟨Z558,Z4026,Z558,Z558⟩,Z1395,Z2265,(R Z3228 u125 125)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4131,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,(R Z1548 u96 96),Z2472,Z3589⟩,⟨(R u82 Z1008 82),Z1905,(R u119 Z2729 119),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3803,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R u34 Z1917 34),(R Z2751 u125 125)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3922,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1227,(R Z2115 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u16 Z571 16),Z4032,(R u16 Z571 16),(R u16 Z571 16)⟩,Z1401,Z2270,(R u63 Z3267 63)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4137,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,(R u16 Z1623 16),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2788⟩,⟨⟨(R Z403 u80 80),Z3943,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1271,(R u98 Z2161 98),Z2998⟩,⟨⟨Z628,Z4054,Z628,Z628⟩,(R Z1441 u96 96),(R (R Z2325 u111 111) u125 125),Z3328⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4159,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u39 Z1763 39),Z2610,Z3665⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3868,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2051,Z2859⟩,⟨⟨(R u65 Z450 65),Z3982,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R Z2218 u111 111),(R Z3096 u59 59)⟩,⟨⟨(R Z666 u79 79),(R Z4074 u96 96),(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2355,Z3496⟩,⟨Z937,(R u34 Z1813 34),Z2655,Z3719⟩⟩,⟨⟨⟨Z275,Z3901,Z275,Z275⟩,Z1187,Z2083,Z2912⟩,⟨⟨Z528,Z4013,Z528,Z528⟩,Z1369,Z2250,(R Z3198 u61 61)⟩,⟨⟨(R Z719 u80 80),Z4118,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1519,Z2375,Z3543⟩,⟨(R u18 Z971 18),(R u39 Z1868 39),(R Z2699 u114 114),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,(R u98 Z1937 98),Z2757⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3926,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1239,(R u34 Z2125 34),Z2969⟩,⟨⟨Z599,Z4036,Z599,Z599⟩,Z1412,Z2281,(R u63 Z3271 63)⟩,⟨⟨(R u16 Z791 16),Z4141,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u34 (R u1 Z1668 1) 34),Z2511,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2011,Z2795⟩,⟨⟨(R u1 Z420 1),Z3947,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2172,(R Z3013 u114 114)⟩,⟨⟨(R u15 Z633 15),Z4059,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1452,Z2330,Z3339⟩,⟨⟨(R u82 Z903 82),Z4163,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1780,(R (R Z2620 u55 55) u59 59),Z3682⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3880,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2055,(R Z2880 u55 55)⟩,⟨⟨Z489,(R Z3988 u96 96),Z489,Z489⟩,(R u82 Z1329 82),Z2223,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z671,(R Z4078 u96 96),Z671,Z671⟩,(R (R Z1499 u95 95) u125 125),Z2359,Z3505⟩,⟨Z948,(R u98 Z1829 98),Z2670,Z3733⟩⟩,⟨⟨⟨Z287,Z3907,Z287,Z287⟩,Z1192,Z2091,Z2932⟩,⟨⟨Z532,Z4017,Z532,Z532⟩,(R Z1388 u95 95),Z2255,Z3220⟩,⟨⟨(R u16 (R u15 Z725 15) 16),Z4123,(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,Z1532,Z2379,Z3559⟩,⟨(R u18 Z983 18),Z1887,Z2710,Z3771⟩⟩⟩,⟨⟨⟨⟨Z88,Z3817,Z88,Z88⟩,Z1043,(R u98 Z1944 98),Z2768⟩,⟨⟨(R u16 Z361 16),Z3932,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1251,(R u98 Z2145 98),Z2978⟩,⟨⟨(R Z613 u80 80),Z4044,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1420,(R (R Z2300 u47 47) u61 61),Z3317⟩,⟨⟨(R u16 Z803 16),Z4149,(R u16 Z803 16),(R u16 Z803 16)⟩,(R u98 Z1735 98),(R (R Z2537 u97 97) u114 114),Z3620⟩⟩,⟨⟨⟨Z176,Z3849,Z176,Z176⟩,(R u18 Z1089 18),(R u39 Z2017 39),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z426 1),Z3953,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3071⟩,⟨⟨Z643,Z4063,Z643,Z643⟩,(R (R Z1469 u31 31) u61 61),Z2335,Z3467⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z4167,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,(R (R Z1794 u97 97) u103 103),Z2630,Z3688⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2060 u103 103),(R u119 Z2886 119)⟩,⟨⟨(R Z510 u66 66),Z3999,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,Z2229,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z702,Z4091,Z702,Z702⟩,Z1503,Z2364,Z3524⟩,⟨Z953,(R u98 Z1839 98),Z2681,Z3739⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z3912,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1201,Z2097,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,(R (R Z1392 u95 95) u123 123),Z2259,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z4128,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,Z1536,(R u16 Z2450 16),Z3578⟩,⟨(R u82 Z999 82),(R (R Z1900 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1955,Z2781⟩,⟨⟨Z395,Z3937,Z395,Z395⟩,Z1264,(R u98 Z2154 98),Z2992⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,Z1429,Z2311,Z3323⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4155,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1746,(R u34 (R u18 Z2557 18) 34),Z3637⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3860,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1107 82),Z2027,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z443 65),Z3958,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),Z2200,Z3091⟩,⟨⟨Z653,(R Z4069 u96 96),Z653,Z653⟩,Z1478,Z2343,Z3489⟩,⟨Z926,(R u34 Z1801 34),Z2647,Z3704⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3896,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1176 u95 95),Z2070,(R u119 Z2892 119)⟩,⟨⟨Z521,Z4007,Z521,Z521⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3191⟩,⟨⟨Z715,Z4101,Z715,Z715⟩,Z1510,Z2369,Z3538⟩,⟨Z964,(R u39 Z1854 39),Z2692,Z3749⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3916,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1211,Z2109,Z2958⟩,⟨⟨(R Z559 u79 79),Z4028,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1397,Z2266,(R Z3229 u128 128)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4132,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,(R Z1552 u96 96),(R (R Z2482 u111 111) u128 128),Z3591⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),(R u119 Z2730 119),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u34 Z1922 34),Z2753⟩,⟨⟨Z329,Z3923,Z329,Z329⟩,(R Z1230 u96 96),Z2117,Z2965⟩,⟨⟨Z593,Z4033,Z593,Z593⟩,Z1403,Z2271,(R u63 Z3268 63)⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4138,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,(R Z1628 u31 31),(R (R Z2487 u80 80) u128 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2789⟩,⟨⟨(R Z404 u80 80),Z3944,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1273,(R u98 Z2163 98),Z3001⟩,⟨⟨(R u15 Z630 15),Z4055,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z1442 u96 96),(R (R Z2326 u111 111) u125 125),Z3333⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4160,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u39 Z1764 39),(R (R Z2615 u55 55) u59 59),Z3668⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z2052,Z2871⟩,⟨⟨(R u65 Z452 65),Z3985,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3111⟩,⟨⟨(R Z667 u79 79),(R Z4075 u96 96),(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2356,Z3498⟩,⟨Z938,(R u98 Z1826 98),Z2656,Z3721⟩⟩,⟨⟨⟨Z277,Z3902,Z277,Z277⟩,Z1189,Z2086,Z2920⟩,⟨⟨(R u15 Z529 15),Z4014,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1370,Z2252,(R Z3199 u61 61)⟩,⟨⟨(R Z720 u80 80),Z4119,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1521,Z2376,Z3546⟩,⟨(R u18 Z972 18),Z1872,Z2700,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,(R u98 Z1938 98),Z2761⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3929,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1242,(R u34 Z2128 34),Z2971⟩,⟨⟨Z600,Z4039,Z600,Z600⟩,Z1413,Z2294,(R u63 Z3272 63)⟩,⟨⟨(R u16 Z793 16),Z4143,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3615⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,(R u18 Z1081 18),(R u39 Z2013 39),Z2799⟩,⟨⟨(R u1 Z421 1),Z3950,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,Z2174,(R Z3015 u114 114)⟩,⟨⟨(R u15 Z634 15),Z4060,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1453,Z2331,Z3341⟩,⟨⟨(R u82 Z906 82),Z4164,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1781,(R u119 Z2621 119),Z3683⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,Z2056,(R Z2881 u55 55)⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,(R u82 Z1331 82),Z2224,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u16 Z674 16),Z4081,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1500,Z2361,Z3506⟩,⟨Z949,(R u98 Z1836 98),Z2671,Z3735⟩⟩,⟨⟨⟨Z288,Z3908,Z288,Z288⟩,Z1197,Z2093,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z541,Z4018,Z541,Z541⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3222⟩,⟨⟨(R u16 (R u15 Z726 15) 16),Z4124,(R u16 (R u15 Z726 15) 16),(R u16 (R u15 Z726 15) 16)⟩,Z1533,Z2380,Z3574⟩,⟨(R u18 Z985 18),Z1888,Z2719,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,(R u98 Z1948 98),Z2776⟩,⟨⟨(R u16 Z362 16),Z3934,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1259,(R u98 Z2148 98),Z2989⟩,⟨⟨(R Z614 u80 80),Z4045,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1423,(R (R Z2302 u47 47) u61 61),Z3318⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4151,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1736 98),(R (R Z2538 u97 97) u114 114),Z3632⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,(R u18 Z1094 18),(R u39 Z2019 39),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3085⟩,⟨⟨Z650,Z4064,Z650,Z650⟩,(R (R Z1470 u31 31) u61 61),Z2337,Z3469⟩,⟨Z917,(R (R Z1795 u97 97) u103 103),(R u119 Z2632 119),Z3690⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2064,(R u119 Z2888 119)⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,Z1343,Z2230,(R Z3123 u128 128)⟩,⟨⟨Z703,Z4093,Z703,Z703⟩,Z1504,Z2365,Z3525⟩,⟨Z960,(R u98 Z1840 98),Z2682,Z3742⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3913,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1202,Z2102,Z2946⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2261,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4129,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,Z1545,(R u16 Z2453 16),Z3579⟩,⟨(R u82 Z1000 82),(R (R Z1901 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,(R u39 Z1959 39),Z2782⟩,⟨⟨Z398,Z3938,Z398,Z398⟩,Z1265,(R u98 Z2157 98),Z2994⟩,⟨⟨(R u15 Z621 15),Z4049,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1430,Z2320,Z3324⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4156,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u39 Z1751 39),(R u34 (R u18 Z2560 18) 34),Z3639⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3861,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2030,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),Z2205,(R Z3092 u59 59)⟩,⟨⟨Z654,(R Z4070 u96 96),Z654,Z654⟩,Z1479,Z2348,Z3491⟩,⟨Z934,(R u34 Z1802 34),Z2652,Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3898,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2076,Z2897⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,(R (R Z1364 u31 31) u59 59),Z2239,Z3194⟩,⟨⟨Z716,Z4114,Z716,Z716⟩,Z1513,Z2370,Z3539⟩,⟨Z966,(R u39 Z1855 39),Z2693,Z3756⟩⟩,⟨⟨⟨(R u15 Z317 15),Z3917,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1214,(R Z2111 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z560 u79 79),Z4029,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1398,Z2267,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4133,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,Z1617,(R (R Z2483 u80 80) u111 111),Z3594⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),Z2733,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u98 Z1932 98),Z2755⟩,⟨⟨Z332,Z3924,Z332,Z332⟩,Z1235,(R u34 Z2119 34),Z2966⟩,⟨⟨Z594,Z4034,Z594,Z594⟩,Z1404,Z2273,(R u63 Z3269 63)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4139,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2793⟩,⟨⟨(R Z405 u80 80),Z3945,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1274,Z2166,Z3003⟩,⟨⟨(R u15 Z631 15),Z4056,(R u15 Z631 15),(R u15 Z631 15)⟩,(R Z1446 u96 96),(R (R Z2328 u111 111) u125 125),Z3335⟩,⟨⟨(R u82 Z901 82),Z4161,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u39 Z1765 39),(R (R Z2616 u55 55) u59 59),Z3670⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),Z2053,Z2872⟩,⟨⟨Z455,Z3986,Z455,Z455⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3112⟩,⟨⟨(R Z668 u79 79),(R Z4076 u96 96),(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2357,Z3500⟩,⟨Z940,(R u98 Z1827 98),Z2664,Z3722⟩⟩,⟨⟨⟨Z282,(R Z3903 u96 96),Z282,Z282⟩,Z1190,Z2088,Z2921⟩,⟨⟨(R u15 Z530 15),Z4015,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1375,Z2253,(R Z3200 u61 61)⟩,⟨⟨(R Z721 u80 80),Z4120,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1525,Z2377,Z3547⟩,⟨(R u18 Z974 18),Z1877,Z2706,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u98 Z1942 98),Z2762⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,Z1247,(R u34 Z2131 34),Z2972⟩,⟨⟨Z606,Z4040,Z606,Z606⟩,Z1414,(R (R Z2297 u47 47) u61 61),(R u63 Z3273 63)⟩,⟨⟨(R u16 Z794 16),Z4145,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u34 Z1719 34),Z2513,Z3617⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,(R u18 Z1083 18),(R u39 Z2014 39),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z423 1),Z3951,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,Z2179,(R Z3016 u114 114)⟩,⟨⟨Z637,Z4061,Z637,Z637⟩,Z1455,Z2332,Z3445⟩,⟨⟨(R u82 Z907 82),Z4165,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1782,Z2623,Z3684⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2057,(R Z2883 u55 55)⟩,⟨⟨Z498,Z3997,Z498,Z498⟩,(R u82 Z1332 82),Z2226,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u16 Z675 16),Z4083,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1501,Z2362,Z3517⟩,⟨Z951,(R u98 Z1837 98),Z2673,Z3737⟩⟩,⟨⟨⟨Z300,Z3909,Z300,Z300⟩,Z1198,Z2094,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z542,(R Z4019 u96 96),Z542,Z542⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3223⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4125,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z1534,Z2435,Z3575⟩,⟨(R u82 Z997 82),Z1898,(R (R Z2721 u55 55) u61 61),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,(R u98 Z1949 98),Z2778⟩,⟨⟨(R u16 Z373 16),Z3935,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1260,(R u98 Z2151 98),Z2990⟩,⟨⟨(R Z616 u80 80),Z4046,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1424,Z2307,Z3319⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4153,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1739 98),(R (R Z2539 u97 97) u114 114),Z3633⟩⟩,⟨⟨⟨Z185,Z3858,Z185,Z185⟩,Z1100,(R u39 Z2021 39),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u65 Z437 65),Z3956,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),Z3086⟩,⟨⟨Z651,(R Z4065 u96 96),Z651,Z651⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3472⟩,⟨Z922,Z1799,(R u119 Z2633 119),Z3696⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2065,(R u119 Z2889 119)⟩,⟨⟨(R u15 Z518 15),Z4005,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1344,Z2231,Z3177⟩,⟨⟨Z706,Z4095,Z706,Z706⟩,Z1507,Z2367,Z3531⟩,⟨Z961,Z1850,Z2690,Z3745⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3914,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1203,Z2103,Z2947⟩,⟨⟨Z554,Z4025,Z554,Z554⟩,Z1394,Z2262,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4130,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,Z1546,(R Z2456 u47 47),Z3582⟩,⟨(R u82 Z1007 82),(R (R Z1904 u97 97) u103 103),(R u119 Z2727 119),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,(R u39 Z1962 39),Z2783⟩,⟨⟨(R Z400 u80 80),Z3939,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1267,(R u98 Z2158 98),Z2995⟩,⟨⟨(R u15 Z622 15),(R Z4050 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3325⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4157,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u39 Z1752 39),(R u34 (R u18 Z2561 18) 34),Z3641⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3863,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z2031,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),Z2211,(R Z3093 u59 59)⟩,⟨⟨Z663,(R Z4071 u96 96),Z663,Z663⟩,Z1481,Z2351,Z3493⟩,⟨Z935,(R u34 Z1810 34),Z2653,Z3716⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3899,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,Z2077,Z2898⟩,⟨⟨(R u15 Z524 15),Z4009,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3195⟩,⟨⟨Z717,Z4115,Z717,Z717⟩,Z1515,Z2371,Z3540⟩,⟨Z967,(R u39 Z1866 39),(R Z2696 u114 114),Z3758⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z3918,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1218,(R Z2112 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z564 u79 79),Z4030,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1399,Z2268,(R u63 Z3265 63)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4135,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,(R u16 Z1618 16),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3595⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),(R u119 Z2738 119),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
