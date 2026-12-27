import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128653330300956) (lf 141838208024582) (lf 141838208024582)) (lf 32438747488267) (lf 14832771277) (lf 139104127639757)) (node (lf 11745222795) (lf 97318524493969) (lf 12617996333166656897094) (lf 136905573990584)) (node (lf 118209782145159) (lf 66524279136281) (lf 999920078253801626) (lf 3457327)) (node (lf 122056126677134) (lf 3825606689) (lf 123709823844560) (lf 3211625))) (node (node (node (lf 11208417415) (lf 117660227125306) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 6510223433) (lf 1666395641519685682)) (node (lf 5570207763) (lf 133603213615283) (lf 53332287348809) (lf 139104060407996)) (node (lf 972878684850667668) (lf 1116994424494424216) (lf 123709890978005) (lf 3522875)) (node (lf 160532187676712) (lf 6912794631) (lf 128108608643271) (lf 3309941))) (node (node (node (lf 2885902347) (lf 123159932829786) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 12470512453668838203410) (lf 68727329415221)) (node (lf 14161436819) (lf 12685058227) (lf 123709622509721) (lf 3293443)) (node (lf 102814874558603) (lf 103366643826842) (lf 9298167940976811344076) (lf 3457359)) (node (lf 127005338443943) (lf 13490512009) (lf 1621361843598065704) (lf 3506559))) (node (node (node (lf 95118293049483) (lf 136354877866086) (lf 95118293049483) (lf 95118293049483)) (lf 131403384971431) (lf 5973385237) (lf 1135041812513849524)) (node (lf 47832446984211) (lf 101717107957927) (lf 51133398278219) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 8389107741) (lf 1827035) (lf 3318163)) (node (lf 7046832169) (lf 128657491853515) (lf 130307900334251) (lf 102264782405656)))) (node (node (node (node (lf 9799024774) (lf 138548935098396) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 14832738445) (lf 138554371817676)) (node (lf 44533509398543) (lf 97318323159184) (lf 122610110882003) (lf 2072701)) (node (lf 48930482233367) (lf 8120639529) (lf 53332555817037) (lf 3162419)) (node (lf 122056126677134) (lf 1441222253529661472) (lf 194621209362531) (lf 3457387))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 123709085556881) (lf 134706483585203)) (node (lf 3422773267) (lf 133603213598867) (lf 66526426882073) (lf 25636634718)) (node (lf 50029725442067) (lf 33539064422427) (lf 139103053766869) (lf 3440961)) (node (lf 12081004712) (lf 126458200129735) (lf 131407143526567) (lf 3424633))) (node (node (node (lf 11476770955) (lf 133055537627226) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 133605361361107) (lf 13724936101522781667380)) (node (lf 99516071190675) (lf 12416622741) (lf 136904298930389) (lf 3482023)) (node (lf 14698111123) (lf 1548349) (lf 9298154428528259072156) (lf 3359063)) (node (lf 100617059360903) (lf 15638143177) (lf 128108541313192) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 1071953480082866342) (lf 16443416787) (lf 66528305946681)) (node (lf 10268893319) (lf 828762948696850582) (lf 104575551798932480008470554) (lf 3195173)) (node (lf 121506572181645) (lf 139100906021037) (lf 53332555800609) (lf 3514795)) (node (lf 11342766217) (lf 5436448843) (lf 131407411765419) (lf 126454038577176)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 5436399631) (lf 16040943791)) (node (lf 97316510998665) (lf 32439284424723) (lf 999917878962176198) (lf 14020102025498287898684)) (node (lf 84122774184073) (lf 136901614297269) (lf 68725718605853) (lf 3424567)) (node (lf 2214830097) (lf 1679561) (lf 16242229475) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 138550948364346) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1728595) (lf 134156727763122)) (node (lf 10403094675) (lf 3825639475) (lf 53332287234073) (lf 8658067553)) (node (lf 10404224881745549475850) (lf 1414163272302936090) (lf 139103053766813) (lf 3547567)) (node (lf 56628540153895) (lf 1646665) (lf 1071984270166999206) (lf 3375485))) (node (node (node (lf 13624270987) (lf 128657893703776) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 133605361344659) (lf 136905641320629)) (node (lf 954862087250813074) (lf 16443154581) (lf 123709622395033) (lf 3522823)) (node (lf 120409073868947) (lf 8389107771) (lf 794719) (lf 3490135)) (node (lf 819750800968704134) (lf 1663051) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 3154255887) (lf 2064508) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 14564368533) (lf 13872528070710125068344)) (node (lf 118207768879239) (lf 101167352037526) (lf 122610379350227) (lf 3326245)) (node (lf 990895282651873428) (lf 851282596235411612) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 15637815465) (lf 7315529805) (lf 1071986469458493610) (lf 136349643374616)))) (node (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 1504253957554880526) (lf 64329148424243)) (node (lf 936845489248256140) (lf 102816619602099) (lf 999917328870719638) (lf 139104127525053)) (node (lf 119307280490633) (lf 136901614280857) (lf 53332555702301) (lf 3309881)) (node (lf 53328528744465) (lf 1630279) (lf 1612345848116297766) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 128657222615126) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 63228026216531) (lf 2007157)) (node (lf 12013723795) (lf 7852204085) (lf 136903762043093) (lf 1056865)) (node (lf 12550643867) (lf 103916399583387) (lf 123709890863261) (lf 3391821)) (node (lf 56628540137479) (lf 7047159881) (lf 1908841) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 138553498501216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 1089990970819895442) (lf 139104933028021)) (node (lf 30238247673875) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3522841)) (node (lf 33537319477275) (lf 4094074909) (lf 15101321435) (lf 3391835)) (node (lf 3288670247) (lf 7181262859) (lf 1630361895557480490) (lf 136349106503696))) (node (node (lf 96216999387275) (lf 3288702993) (lf 1761367) (lf 136905641107641)) (node (lf 118209782145171) (lf 3825655849) (lf 122610245066907) (lf 3309867)) (node (lf 14966546583) (lf 1135011022027194524) (lf 1013431976714764496) (lf 3424615)) (node (lf 1400875) (lf 14027432139) (lf 68726792478765) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 1277980) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 15906513101) (lf 139104127639725)) (node (lf 11745222791) (lf 97318457409704) (lf 12617996333166656897046) (lf 1121530463204868280)) (node (lf 7896026202252887867526) (lf 3825639449) (lf 999919527894007962) (lf 3506479)) (node (lf 14899429526) (lf 1441184869865881632) (lf 1859683) (lf 3309929))) (node (node (node (lf 13355901063) (lf 119859250413626) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 5436416017) (lf 1666395090623021106)) (node (lf 1812127763) (lf 102816619585683) (lf 66526963769431) (lf 1139544861982818492)) (node (lf 972878684850667656) (lf 1531963) (lf 123709890977997) (lf 3350935)) (node (lf 1417385) (lf 127008023060679) (lf 128108608643239) (lf 3342709))) (node (node (node (lf 5033385995) (lf 126458467762266) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 120410953392339) (lf 68727597867093)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 136903762043081) (lf 3326211)) (node (lf 120407060603019) (lf 103366643761306) (lf 8265136760400524181660) (lf 3490127)) (node (lf 100616656707719) (lf 14564335817) (lf 136904835915977) (lf 3539327))) (node (node (node (lf 112710479093899) (lf 138553901154406) (lf 112710479093899) (lf 112710479093899)) (lf 131403384971407) (lf 7852499029) (lf 1135043461982617780)) (node (lf 47832446984199) (lf 101717107957911) (lf 51133398278171) (lf 3490077)) (node (lf 103914386186389) (lf 103916399665309) (lf 1827031) (lf 3375457)) (node (lf 7046897705) (lf 119860459298954) (lf 130307900137643) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 123156980039726) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 15906480269) (lf 130307833036972)) (node (lf 44533509398541) (lf 1466419) (lf 119311441748119) (lf 14020102025498824900700)) (node (lf 48932092846101) (lf 8120639513) (lf 68725987057755) (lf 3309875)) (node (lf 18143888220177) (lf 1441222253261226016) (lf 194621209395299) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 1523770) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 123709085524113) (lf 133605898215603)) (node (lf 5570256915) (lf 837769598330101906) (lf 66526963769429) (lf 1958111)) (node (lf 50031738724379) (lf 32439015923739) (lf 121510733455517) (lf 3473729)) (node (lf 1368103) (lf 117661167575174) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 133605361377491) (lf 13724936103172250435636)) (node (lf 99516339658901) (lf 16443187381) (lf 123709622493337) (lf 3514795)) (node (lf 12550627467) (lf 4094124085) (lf 1826911) (lf 3408215)) (node (lf 127005875364007) (lf 14564270217) (lf 136355079848104) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 138554169589866) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071953480082866318) (lf 14295916693) (lf 66527500640313)) (node (lf 12282175639) (lf 101167352135846) (lf 12765570287955625000986) (lf 3227941)) (node (lf 121508719730837) (lf 139100906021021) (lf 53332555735073) (lf 3539297)) (node (lf 15637749927) (lf 6241755211) (lf 129207851638955) (lf 128653061865496)))) (node (node (node (node (lf 79187223900077411688054791) (lf 119858981978166) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 102815948431499) (lf 1504253957957566534) (lf 16040911023)) (node (lf 792713258540826760) (lf 63225878470707) (lf 8191327264458147414166) (lf 139104664527069)) (node (lf 101715094462613) (lf 101717107875993) (lf 68725987057749) (lf 3473719)) (node (lf 53328528777233) (lf 1745097) (lf 16242262243) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 119861129461846) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 50033618231379) (lf 1099011914909499570)) (node (lf 12013707411) (lf 4094074931) (lf 66526963769369) (lf 1056893)) (node (lf 10404368996933625331722) (lf 1414162721943142426) (lf 139103322218709) (lf 3178821)) (node (lf 30239724199943) (lf 7047028807) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 11476885643) (lf 1835104) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 1089990970954121427) (lf 139104664576213)) (node (lf 954862087519248530) (lf 1499191) (lf 136904298930329) (lf 3244301)) (node (lf 120409073868939) (lf 68723570860085) (lf 6376087639) (lf 3539287)) (node (lf 1035923583082487942) (lf 6107537483) (lf 1630362445917470794) (lf 126453501706256))) (node (node (node (lf 3154239499) (lf 136355683172466) (lf 3154239499) (lf 3154239499)) (lf 3288719405) (lf 16443482325) (lf 13872528070709319761976)) (node (lf 118209782161559) (lf 100617260679318) (lf 121510733439179) (lf 3162407)) (node (lf 990895282651873420) (lf 1135011022429913260) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 12416524425) (lf 5436448781) (lf 1062978719843958954) (lf 138548666662936)))) (node (node (node (node (lf 10134610055) (lf 1490998) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 1712209) (lf 63228563054643)) (node (lf 936845489248256136) (lf 100617462112403) (lf 1777753) (lf 139104597410012)) (node (lf 119309428007061) (lf 136901614182553) (lf 68725987057693) (lf 3359035)) (node (lf 6509830169) (lf 5839069255) (lf 1612345848116068390) (lf 3506547))) (node (node (node (lf 1138699) (lf 1753174) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 50033618214931) (lf 68727597867123)) (node (lf 14161207443) (lf 4094074901) (lf 119311441764505) (lf 3162371)) (node (lf 14698127515) (lf 102816351084699) (lf 139103322218653) (lf 3359055)) (node (lf 10847144912192706764806) (lf 14027399367) (lf 66527500755017) (lf 3408255))) (node (node (node (lf 9887652997286160605194) (lf 128658296356966) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 97318524510351) (lf 7852433491) (lf 136905641074869)) (node (lf 47830433718291) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3162395)) (node (lf 51129505521691) (lf 8389107765) (lf 15101321431) (lf 3440987)) (node (lf 3825541159) (lf 129207314784459) (lf 131407546245347) (lf 138548129792016))) (node (node (lf 9731956871) (lf 3288670225) (lf 48934106587207) (lf 136904835801273)) (node (lf 12282159239) (lf 3825655833) (lf 120410684874907) (lf 3359023)) (node (lf 14966546575) (lf 4094107697) (lf 123709958095064) (lf 3457383)) (node (lf 32438747504683) (lf 14832738507) (lf 1639378441399517228) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 14027432077) (lf 130307900154029)) (node (lf 783705509597364358) (lf 97318457409680) (lf 12617996333166656798742) (lf 136904768684216)) (node (lf 1253401) (lf 8120639541) (lf 1810525) (lf 3522863)) (node (lf 14899429518) (lf 1441222253529727024) (lf 63229100089443) (lf 3342697))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 6510223377) (lf 134706483716307)) (node (lf 3422740499) (lf 133603213631667) (lf 53332287348761) (lf 1139544861982818492)) (node (lf 972878684850651272) (lf 33539064487979) (lf 139103322218715) (lf 3375425)) (node (lf 1482921) (lf 118210990497927) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 133605092925651) (lf 68727597867061)) (node (lf 10182981059645284720658) (lf 16443154611) (lf 119311441666201) (lf 3350935)) (node (lf 120409073885339) (lf 846779546229620890) (lf 9298167940976811344028) (lf 3539279)) (node (lf 127005875314855) (lf 15638077641) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 1917034) (lf 95118293082253) (lf 95118293082253)) (lf 131403384938639) (lf 14564368595) (lf 2039929)) (node (lf 10268893331) (lf 101717107859607) (lf 51133398212635) (lf 3522845)) (node (lf 121506572230805) (lf 139100906021045) (lf 1843297) (lf 3440993)) (node (lf 11879653543) (lf 128656552321162) (lf 131407411962059) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 5436432455) (lf 138554371571884)) (node (lf 44533509398537) (lf 32439284441139) (lf 122610110881991) (lf 14020102025498824900668)) (node (lf 48932092911641) (lf 94300641405253634983526424) (lf 53332555816989) (lf 3359031)) (node (lf 2214830105) (lf 11806492700915523780640) (lf 133606435250403) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 133053390143546) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 123159329734856) (lf 134156727894226)) (node (lf 5570453523) (lf 1089971177462849682) (lf 53332287332377) (lf 1949918)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 139103053766861) (lf 3506497)) (node (lf 30239724216359) (lf 126457260597382) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 10403045515) (lf 138553095848026) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 120410953375891) (lf 139104933028083)) (node (lf 117108525703317) (lf 12685058197) (lf 136903762026649) (lf 3547567)) (node (lf 14698111115) (lf 4094124077) (lf 6510338139) (lf 3424599)) (node (lf 127005338427527) (lf 15638012041) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 1982578) (lf 1171471) (lf 1171471)) (lf 1071953480082833550) (lf 14832836821) (lf 13872528070710125199448)) (node (lf 14429659287) (lf 101167352135830) (lf 12765570287955624935450) (lf 3260709)) (node (lf 846763051944411276) (lf 139100905971869) (lf 53332287299617) (lf 3162467)) (node (lf 12416589993) (lf 7315497035) (lf 1071986469458690250) (lf 1245208)))) (node (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 1504253957957566478) (lf 131407344877742)) (node (lf 936828446616682632) (lf 11289920813158069854226) (lf 999917878962176150) (lf 139104664527037)) (node (lf 119307280507029) (lf 136901614297257) (lf 53332555767837) (lf 3506487)) (node (lf 6509830173) (lf 1745101) (lf 1892455) (lf 3359091))) (node (node (node (lf 756688309946753158) (lf 123159664394326) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686315) (lf 63227757764691) (lf 1099011914909499570)) (node (lf 14161191059) (lf 4094107701) (lf 103972048137830297449857048) (lf 8658034785)) (node (lf 10537361555) (lf 103916399648939) (lf 123709890928797) (lf 3293509)) (node (lf 56628540203047) (lf 5973352521) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 13624369291) (lf 133055940280416) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 981902380739747986) (lf 139104664576181)) (node (lf 954862087519273109) (lf 31339772796967) (lf 136903761928345) (lf 3277077)) (node (lf 8043618171440365453450) (lf 68723570860077) (lf 778331) (lf 3178841)) (node (lf 1035927981128999046) (lf 7181393995) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 3154239495) (lf 138554706460786) (lf 3154239495) (lf 3154239495)) (lf 3288719401) (lf 14832803989) (lf 136905641238745)) (node (lf 12282159251) (lf 1515577) (lf 121510733439131) (lf 3326247)) (node (lf 990895282651824268) (lf 1135011022429913244) (lf 106390194929471083827036192) (lf 3359079)) (node (lf 15637881001) (lf 7315628109) (lf 1071985919098699946) (lf 100066027552796)))) (node (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 6510223437) (lf 1666395641519816786)) (node (lf 936845489248239752) (lf 133602945179827) (lf 53332287348821) (lf 139104597409980)) (node (lf 828746454143238280) (lf 833265998702641304) (lf 68725718556701) (lf 3391803)) (node (lf 6509830161) (lf 6912925767) (lf 1612345298024710182) (lf 3539315))) (node (node (node (lf 1812045835) (lf 136353804124246) (lf 1812045835) (lf 1812045835)) (lf 12685025453) (lf 63227757748243) (lf 66528306159701)) (node (lf 12013756563) (lf 7852236853) (lf 123709622509769) (lf 3187075)) (node (lf 102814874558611) (lf 846779546229620890) (lf 139103053717661) (lf 3408207)) (node (lf 100617059377319) (lf 14564270279) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 1884262) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 6241853525) (lf 1135043461982863540)) (node (lf 47830433718279) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3244315)) (node (lf 51129237069845) (lf 4094009373) (lf 1843423) (lf 3473755)) (node (lf 7046766631) (lf 120410282221707) (lf 131407546245323) (lf 85772107743256))) (node (node (lf 96216999387271) (lf 11215841098488869093392) (lf 48934106587159) (lf 136905574121688)) (node (lf 14429642887) (lf 8120639543) (lf 999920078253867210) (lf 3408175)) (node (lf 14966513807) (lf 4094107681) (lf 123709958095056) (lf 3506535)) (node (lf 58827026571307) (lf 15906480331) (lf 1639370194860736556) (lf 123155772080156))))) (node (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 15906611405) (lf 139104127393965)) (node (lf 44532435656719) (lf 97318457376912) (lf 12617996332616565440534) (lf 1121530463204868280)) (node (lf 31338296188951) (lf 3825541145) (lf 53332555817045) (lf 3211569)) (node (lf 14899396750) (lf 1441222253529727008) (lf 194620672491619) (lf 3391851))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 53331750363153) (lf 134706483716275)) (node (lf 5570224147) (lf 133602945163411) (lf 48934106505241) (lf 1056863)) (node (lf 1269787) (lf 33539064487963) (lf 123709890977949) (lf 3408193)) (node (lf 1482925) (lf 127008023044231) (lf 131407143526599) (lf 3375481))) (node (node (node (lf 10403029131) (lf 1785946) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 118211795902611) (lf 13724918087124272185396)) (node (lf 86321931657363) (lf 12685090997) (lf 136903762043033) (lf 3449251)) (node (lf 12550627475) (lf 102816283967642) (lf 9298167940976811278492) (lf 3162451)) (node (lf 127004935774343) (lf 14027399305) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 14832804051) (lf 66528306077785)) (node (lf 100615582834835) (lf 100617327796375) (lf 12765570287955625001034) (lf 3178789)) (node (lf 121508719730843) (lf 103916399599773) (lf 53332555800657) (lf 3490145)) (node (lf 12416524455) (lf 1679437) (lf 131407411962027) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 5436432399) (lf 16040943847)) (node (lf 114908697059469) (lf 63225878454323) (lf 119311441649815) (lf 14020102025498824769596)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 51133398294557) (lf 3408183)) (node (lf 53328528777241) (lf 178126521466952) (lf 15705358563) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 114912656949392) (lf 134156727894194)) (node (lf 10134659219) (lf 1089973376486105234) (lf 66526963769417) (lf 8658067577)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 121510733389981) (lf 3522881)) (node (lf 56628003282983) (lf 126458200121478) (lf 1071984270166999238) (lf 3219847))) (node (node (node (lf 11476787339) (lf 126458870415456) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 133605092909203) (lf 136905641320661)) (node (lf 117110136316053) (lf 16443220149) (lf 136904298930377) (lf 3383707)) (node (lf 14698373275) (lf 4094124061) (lf 6510338135) (lf 3473751)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 59930565173323) (lf 119856431841296))) (node (node (node (lf 1140973575) (lf 2031736) (lf 1140973575) (lf 1140973575)) (lf 1071952929991475342) (lf 16443449557) (lf 13872528070710125199416)) (node (lf 100615582834823) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3309861)) (node (lf 990878240020267148) (lf 139100905906333) (lf 106390194929471084095537232) (lf 3228003)) (node (lf 11879653513) (lf 6241787981) (lf 1071986469458690218) (lf 133051108442136)))) (node (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 1504253957957533710) (lf 1990771)) (node (lf 7674638247921714299016) (lf 11289920815357093109778) (lf 999917878962077846) (lf 139104664395965)) (node (lf 119307280507017) (lf 136901614297241) (lf 68725987057741) (lf 3522871)) (node (lf 2214797329) (lf 14228750536) (lf 1612345848116297798) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 126458199326806) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 63228026200147) (lf 133605831098546)) (node (lf 10403111059) (lf 3825639445) (lf 123709622509781) (lf 1056889)) (node (lf 10537361547) (lf 103916399648923) (lf 139103322218701) (lf 3342661)) (node (lf 56628003266567) (lf 7047094345) (lf 1071983720075411622) (lf 3359103))) (node (node (node (lf 13624500363) (lf 136354475212896) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 139104933028053)) (node (lf 1237015) (lf 30239992635415) (lf 9150593986187843240136) (lf 3375385)) (node (lf 1286173) (lf 68723570860061) (lf 778327) (lf 3359067)) (node (lf 1384489) (lf 6107521035) (lf 1630362445917274154) (lf 1179664))) (node (node (node (lf 9731956875) (lf 138555109113976) (lf 9731956875) (lf 9731956875)) (lf 3288719377) (lf 16443416725) (lf 136905641238713)) (node (lf 14429642899) (lf 3825655861) (lf 122610245066955) (lf 3244331)) (node (lf 10403111055) (lf 1135011022429847708) (lf 123709890961617) (lf 3408231)) (node (lf 15637749897) (lf 100344827939109294114947084) (lf 1941613) (lf 102265050841116)))) (node (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 837765199746654346) (lf 5436448785) (lf 1666395641519816754)) (node (lf 1204243) (lf 102816485367955) (lf 48934106603545) (lf 139104597278908)) (node (lf 972861642219094152) (lf 1116994424628740264) (lf 68725718491165) (lf 3506491)) (node (lf 368681) (lf 5839052807) (lf 131407277777123) (lf 3277173))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 63228026183699) (lf 66528306159669)) (node (lf 14161240211) (lf 12416622771) (lf 136904298930391) (lf 3227907)) (node (lf 120407060603027) (lf 103366643826858) (lf 139103053652125) (lf 3440975)) (node (lf 96218610196615) (lf 15638012103) (lf 1621353597059530792) (lf 3473791))) (node (node (node (lf 112709673787531) (lf 133056342933606) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 7852466261) (lf 1117027414004367540)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1794139) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 8389107757) (lf 14967070935) (lf 3490139)) (node (lf 3825606697) (lf 129207314768011) (lf 131407546245291) (lf 100065759117336))) (node (node (lf 11745239183) (lf 97318524526737) (lf 48934106488855) (lf 136905574121656)) (node (lf 14429905047) (lf 66524279136297) (lf 999920078253867162) (lf 3440943)) (node (lf 10335993998) (lf 4094042145) (lf 123709958062288) (lf 3539303)) (node (lf 58827831877675) (lf 13758980237) (lf 1639378441399271468) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe5a43cc44b0921 0x1ee43ba487b8786 0x21f63d586fe8eeb 0x1fb243fc7b90e49) (w 0x220643788530966 0x1ea2397c6cd0e5d 0x220e39487a98f56 0xe5a442c58d0b5d)) (q (w 0x1ee437d4887898a 0x1b3c3db86a89113 0x22363dc87629117 0x1d8c447c7b90f6d) (w 0x224e2ba88918d52 0x1dea38dc7b90e35 0x225e2ce88958d92 0x1bea447c88f0f4d))) (q (q (w 0xbd417646fb90fe 0x226e0f585ca9133 0x9ba44ec3f910f5 0x6d4128489f8432) (w 0x3bc0e482f09143 0x211c28688029147 0x229e3e086a8914b 0x22a635486cd0f85)) (q (w 0x125a455c34f1005 0x80c12940f181e2 0x22be1548008915b 0xa5437387ad0e11) (w 0x3fc0c442958342 0x22c617e82d88e13 0x198a459c3510709 0xf0c24b48b58596)))) (q (q (q (w 0xafc15548b78776 0x8dc11d869c9173 0x22f638d87249177 0x227245fc55d030d) (w 0x13fc2bd857d08ca 0x16c2460c5590a02 0x193431848c38396 0x231e268857e918b)) (q (w 0x60a464c0ed030d 0x3b440848cb81da 0x232a466c18301d6 0x1b3c3d848cf8ac6) (w 0x3b4262811e8d9f 0x1d9e3b4876691a3 0x23562b988d38e5a 0x1d0a3a0c7930e81))) (q (q (w 0x235e38187438ed2 0x1c9a363c6c70e21 0x1d5a393c7b30f6a 0x23663b187578f72) (w 0x1c7246dc6cb0e3d 0x236c3af48dd8f6a 0x237e359885891b7 0x238609e81410011)) (q (w 0x22471c8d50711 0x239e09a88e5826e 0x68436a87910dd9 0x1b1439b40c5818a) (w 0x1aa236ac6f1071e 0x22a438b47bd8f7a 0x14dc29983969153 0x12ee25d888691d3))))) (q (q (q (q (w 0x20ca443c1cb04d1 0x1c02475c5550aae 0x1cac12a88ed8d92 0x15442ab88348e57) (w 0x23c60a6800891df 0x1ee438648f38292 0x220e44186708e1b 0xb7447ac70d0e49)) (q (w 0x1b2e365871491ef 0x14942be889d09f9 0x1eac3a647158ab2 0x1d263dc87488e9b) (w 0x1aa438087930f7d 0x1c1247cc2550e03 0x23ee12a87058d9a 0xbca47ec74d0e7d))) (q (q (w 0x14b41cb48ff8396 0x2044251881c9203 0x1d243b14811902a 0x24163da87b29207) (w 0x215a483c1eb0351 0xe3a484c81505fa 0x1574356490b8e66 0x68436286f0921b)) (q (w 0xe3c15b87370d8b 0x243e04081848de3 0x51c488c0e50305 0x245632686809227) (w 0x241a48bc55b0d59 0x241e34086850ca2 0x24661a08053067d 0x1d8a48dc04f068d)))) (q (q (q (w 0x234c1c4491d9112 0x24860a78188923f 0x22491c2170011 0x249e0a58925828e) (w 0x622494c21904d1 0x24b60a5892b8102 0x18ba497c2190be1 0x16342f749318c9a)) (q (w 0x1cae39583889267 0x1cea49ac1490305 0x1ed43ac473b8f72 0x13aa49bc74b0eb3) (w 0x193433e49398872 0x1ae435b88569277 0x1c4643e8710927b 0x21f60e586130b69))) (q (q (w 0x210a49fc1cb04dd 0x202242fc85f0872 0x1eda4a0c351069e 0x21fe354838910fe) (w 0x594069494386c2 0x21420b2c0b108ea 0xb0c06949458b0a 0x25262238494928f)) (q (w 0xbb23e0c7690f81 0x21024a5c0e70546 0x25363fe88590a22 0x253e11b82450be1) (w 0x25461ab82030661 0x1e624a9c2770715 0x155442047998f56 0x124027809292ab)))))) (q (q (q (q (q (w 0x1ee63dc879492af 0x25660d181a7063d 0x210a393c727070d 0x1c3a4adc813036a) (w 0x1e524aec7970f6a 0x1e9c33946cf8d9e 0x257e07b80088f2b 0xb1c1a0496181fa)) (q (w 0x22f41974963857e 0x1eb435d4965870e 0x68400086e712cf 0x7f60fe820512d3) (w 0x16724b5c7b50f2d 0x1ed43bb496d8356 0x11c406947778f2e 0x25be1e580368f2f))) (q (q (w 0x1aee35e86bb0001 0x88a35ec63b0c41 0xbf43f84971846a 0x22f4198497385f6) (w 0x22f63538351070e 0x20524bac55110a9 0x53c27f49778aa2 0x25562a8895492f3)) (q (w 0x622366c6cd0e41 0x6d42ce472181ae 0x1b26364871292f7 0xa2c14983471049) (w 0x14c02a85f48e27 0x13c02885f492fb 0x260617e838a92ff 0x2596353834f12c9)))) (q (q (q (w 0x260e31c83490d3d 0x94a4b2c29312c9 0x14a4480498580da 0x240605d81828a53) (w 0xb6a4c3c46f0cbd 0x13d41a1498991ea 0x141431c869e9317 0x1e263c98788931b)) (q (w 0x1e4e35082cf0d35 0x263e11b823d04d5 0x1dea4c8c1e504d5 0xa4c19746c98d92) (w 0x264e10185d68ef7 0x1a723c3c7b50f0d 0x17dc35049958c72 0x2666366832c932f))) (q (q (w 0x1a824cdc1b505b1 0x1eb43a3499d88e6 0x18e433847478e66 0x26862dc8596933f) (w 0x20344d1c2770fad 0x269e2258502934b 0xe5a3bcc7ab0ef1 0x11b41cb47ab8a46)) (q (w 0x100445b84951353 0x26b61de84949357 0x6224d7c3fb09fd 0x69c14449b18292) (w 0x26d623783969367 0x26de25b84bd072d 0xe5a4dcc23d06e1 0xa2c17949bb899e))))) (q (q (q (q (w 0x26fe0d18320937b 0x15f24e0c54b030d 0xb2c33049c38a96 0x1eaa4e2c67d0d0a) (w 0x152c35649c78a42 0x272e25486709393 0xa1614381a30509 0xb72143c54b0309)) (q (w 0xc72364c59b0d92 0x7d42e449cd857e 0x9ba4e7c67d0d02 0x1e242eb49d18436) (w 0x2756476825293a7 0xbb44ebc1e703a5 0x2f44edc2f313b3 0x1cca4eec0f50306))) (q (q (w 0x1cce1c7800112ce 0x259e30986110b1d 0x277e146829112d1 0x278634b82cf0cc5) (w 0x224f1c4670af5 0x1dc0c249e5817e 0x27a62aa881293cf 0x18ba4f5c5550fc9)) (q (w 0xa9417949ed8b06 0x15fc200857a93df 0xe441ca84db13e3 0x27d6152834693e7) (w 0x15ea36ac6d50341 0x1a6a4fbc57d0786 0x155c41d49f988de 0x27f6326869a93f7)))) (q (q (q (w 0x15c24ffc3bd0755 0xe542a3491f923e 0x112c24a45458a8a 0x28061ed85008a8f) (w 0x18b2078c4bb01e1 0x15744894a0388e6 0x281e292869e940b 0x28262e384c30cf9)) (q (w 0x282e33e81f50d01 0xe2a4d6c9ad0931 0x25a47ac2db11ea 0x24ca506c4010812) (w 0x40400449338c1e 0x26bc2814a0f81f2 0x28461528636935f 0x21ba14dc29b05d9))) (q (q (w 0x1ae435b8853097e 0x2856214857c9427 0x223e354888f0ce1 0x22442b84a178c76) (w 0x286e3ac87ba9433 0x142c50ec6a909ce 0x1cca50fc54d0d62 0x18b2510c3d307ae)) (q (w 0x1541f24a238b1a 0xe1a512c4ff09fa 0xe1a513c6b306c2 0xd02441c6b71106) (w 0xcac3114a29829e 0x17ac1a34a2b8bb2 0x10ec21987328bd7 0x13442658396945b))))))) (q (q (q (q (q (q (w 0x26ee26489ba945f 0x704004820f0351 0xb3c19f4a31839a 0x142c2764a33858a) (w 0x26464c8826e946b 0x28de27588d90ae1 0x1d7c30e87690f35 0x28ee152862e9473)) (q (w 0xb6a51ec13b0309 0x28fe14588a99152 0x1d42520c07702fd 0x1aa2365c2db0d96) (w 0x1b40bf47bf8f7e 0x291610e89f49487 0x15c2523c4210ae9 0x1eec3544a498966))) (q (q (w 0x1ecc525c7b50f77 0x1aa43e087508f67 0x29363d9868a8f83 0x87a527c51b1431) (w 0xc4c1784a518476 0x286252ac1c314a7 0x1cdc1c74a578a16 0x15ba52cc41d0e6f)) (q (w 0x1d423dbc7b7111a 0x87445747518ed2 0xccc36687c2911b 0xeb42484a5b8d52) (w 0x297e3978a2694bb 0x1cc438b4a618ed6 0x124401184948e2f 0x29960cd8a1894c7)))) (q (q (q (w 0xcba533c3170d01 0x106c2be4a6986ae 0x29b638b82de94d7 0x1a1252eca6314b9) (w 0x12fc4e74a6f862a 0x29ce25f857894e3 0xbac176802103a5 0x29de1ce848094eb)) (q (w 0x29e620384030af1 0xbb253dc1ed05e1 0x79c3424a7d8176 0x18ba53fc5c50b62) (w 0x1ab2540c651053a 0x941d54a838c1e 0x16da542c5af0b62 0x1c7244dc5af1136))) (q (q (w 0x292e198871d9496 0x2972543c2cf0681 0x19e41764a89897e 0xf6c29184fc9517) (w 0x2a3e0f585c8951b 0x18e43474a918d0a 0x18c254ac9cf1527 0xe3a54bc651053a)) (q (w 0xf6c27e47358e6a 0x2a6e2c1862c9533 0x18b431b82c50cc5 0x16740ee85c0953b) (w 0x1edc35441dd8b2e 0x2a7e2b086ac8f6f 0x1a021c7c747071d 0x1da43af4747899a))))) (q (q (q (q (w 0x2a860a985028ebf 0x15c2551c4b714b9 0x15c1f14a6194c2 0xcba552c5ef0bda) (w 0x14cc34d471d8e3a 0x2aa64488572954f 0x286e3548a1b09d5 0x11b42bf4aab8256)) (q (w 0xe742094aad8afa 0x2ac60938182955f 0x2ace0c1804d030d 0xe6420b4ab58d56) (w 0xbb401082ea956f 0x251e05989469573 0x27824d3c55f134d 0x15744f849e188e6))) (q (q (w 0x29ce2ad8a729577 0x274255ec55d13cd 0x3bc52a49d18102 0x28d62a68a3494ab) (w 0x295a48fc6b9123d 0x153451b4a578a9a 0x250e3598942946f 0x2360c6c10001)) (q (w 0x1afc00046c38d86 0x4e36880128003 0x68235fc6e70341 0x1bac0d046d18dd2) (w 0x1ba637681a08dcf 0xfda0d0c6ef0341 0x1f0c35443f78e72 0x1b863da86e08d53)))) (q (q (q (w 0x1b8a1fbc7b507ed 0x1cc436c46e38ed2 0x1b9639886e48db3 0x1db2009c7310025) (w 0x1eb436d46eb8f5a 0x1bb63d686f28db7 0x1dba368c7af0da1 0x1e9400046ef8f4a)) (q (w 0x1b9e3d286e68003 0x1b02374c7910dd1 0x1d8439a46c18ec2 0x1bd639186f48de7) (w 0x2742361c7230d85 0x1acc45947238c22 0x1cd63588a568e63 0x1cf239cc3d5155d))) (q (q (w 0x4ac53447618eb2 0x1db617188b88ed3 0xbca3b7c0c10c5d 0x1dbc22a4791803a) (w 0xf54277476f8c5a 0x1eb61a783868f4b 0x28723d7c7590f75 0x185435647b587aa)) (q (w 0x16ec2de86d48f87 0x274600d81029167 0x276a50ec0530441 0x88252bc0050176) (w 0xd1c534c341046e 0x2afe00380bf155f 0x1c2a560c88b0e49 0x6ac178470b8d82)))))) (q (q (q (q (q (w 0x2b161ee85009587 0x280a47ec8fd0831 0x11a431b4a0388ce 0x24dc2774ac78c5e) (w 0x1b409381849593 0x12442d386ac9597 0x2b3e122860a959b 0x2a9e5538ad18d3e)) (q (w 0x1b12569c1390681 0xe6c3994ad586be 0x3d40044ad7873e 0x10c454d4ad981f6) (w 0x2b6e2c185d29537 0x34256ec0bb08a9 0x5bc0b980af059a 0x73c1784adf8306))) (q (q (w 0x2b8e29c8a1495c3 0xe2a572c04f0441 0x10c43184ae79582 0xa52575c28b15d3) (w 0x49c3904aed8612 0x2bbe00281548e43 0x27b2578c06d030d 0x3d41764af38516)) (q (w 0xa2c44c4af5854e 0x2bde2ac857c9133 0x2be6093843109fd 0x29a61528a6913e9) (w 0x126257dc3f909f9 0xe9c24c4afd889e 0x105a580c0fd15ff 0x2882037c06f0742)))) (q (q (q (w 0x1cbc1c343a1887e 0x2c0e2ae857e887f 0x1df2582c7b30d1d 0xe742cb84e70ebe) (w 0x156c5444b0787aa 0x2c2656083869513 0x1a3c3b4861909d5 0x2c3614586209617)) (q (w 0x1a7a587c55d0af5 0x37c2414b1186d6 0x2c5600e80089627 0xe7c58bc39b1441) (w 0x2c6e37987829633 0x2c762fe86f30f19 0x2c7e36887810b7d 0x12042e987890e9d))) (q (q (w 0x10e41ea839d0b0a 0x2c8e03d81869643 0x1a6a592c0db1441 0x2c9e32b8ad195a2) (w 0x1a3c17a86390d01 0x14440958b0a9653 0x295e0608a569617 0xd02595c2cf0cbd)) (q (w 0x139a596c1270516 0x7c24c4a399472 0x1a6c59586a0965f 0x61403684189657) (w 0x2b6e2fb8ada9663 0x1252599c5630d59 0xe5a59ac56301da 0x2ce629e8b378a7e))))) (q (q (q (q (w 0x2cee093806d0301 0x27e2529c1c514a5 0x2cf659589f988da 0x124259fc19b070d) (w 0x2d0627383990862 0x125c24880bb08b1 0x17f63c585fc9687 0x125a5a2c3a30b5d)) (q (w 0x183c4424b4781da 0x12140068418910b 0x16342f6400d873e 0x19225a5c60f1693) (w 0x18b2324c6730572 0x19b25a6c653088a 0x195431746498c92 0xfbc1f58412969f))) (q (q (w 0x1214053844096a3 0xff41f240a78902 0x2d4e05d80088883 0x1ab25aac5610a01) (w 0x40457f4b578abe 0xfd41f585d295ff 0x223c1be868e87d7 0x12421fac7bb120a)) (q (w 0x234c2b84b598746 0x73c17948d3870e 0x2d7600d800896b7 0x2d7e2db83bf0b61) (w 0x2d861a383690441 0x2d8e34f86290681 0x2d9631886970681 0x16345a483fb1549)))) (q (q (q (w 0x2d9e1d384969693 0xd0c5b4c2c10559 0xe5a5b6c34716d7 0x22bc1a34b6f874a) (w 0x2dce0a0834296e3 0x1c941c54b75843a 0x140405f845696ef 0x148c1ed8a8d16f3)) (q (w 0xbb25bdc559072a 0xd4443f4b7d817a 0x2e062ae89f696ff 0x2afa5c1c6690d1d) (w 0xe742424abf8182 0x17b410a860c970b 0xeec5a14b878bea 0xe8c5a14b898726))) (q (q (w 0x10c43104b438726 0x28825c6c28b1717 0xf942804b8f873e 0x2e4e31c888e9723) (w 0x34a5cac2a505d5 0x2e5e0918125015e 0x2e664478983070d 0x14ae297852b072d)) (q (w 0x82e37386f70415 0x125a297c0fd16cd 0x4ec0c146f7874a 0x940e84b9b8ac2) (w 0xaba5cec5b10b5e 0x2e7e17982f1057e 0x1a025d0c0fb039e 0x2e9617a8ba38936)))))))) (q (q (q (q (q (q (q (w 0x2ada5d3c3871432 0x2ade0c4849700da 0xe5a5d4c2f50cfd 0x2d125d5c4c30972) (w 0x4045b34b458b86 0x16bc1de8a84975b 0x13542668396975f 0x2ece23989c49763)) (q (w 0x21ee236840110f5 0x6a25bccb7909f9 0x253c3504bb5858e 0xd441c34bb78c06) (w 0x4fe09f84fe9773 0x7425ddc3510711 0x16cc01081e705ca 0xc4433f42e5892e))) (q (q (w 0xda43504bbd8cb2 0xd9434f4bbf8c06 0x2f41564bc18cb2 0x2f1619f8bc38686) (w 0x27125e3c60f0b21 0x18725e4c393078a 0x16145e5c7bd0f32 0x2de444e8af6979b)) (q (w 0x2de615182f295ef 0xc443404bcf81f2 0x2f4e2b18a8297a3 0x2a0a5eac5c514dd) (w 0x6943304bd78aba 0x160c2f74bd98b92 0xdb41b781a897b7 0xe8621b83a097bb)))) (q (q (q (w 0x5fa21bc5a305e1 0x10e453b4bdf824e 0x60a5f1c7c117c3 0x2a2c3174be58aba) (w 0x2f463288bd09517 0xcfa393c7270d1d 0x2e725f3c2a5042a 0x91434f4a7f94fe)) (q (w 0x101c1fe84fc973b 0x2fae29689fc97d3 0x2eaa570c0ef15c1 0x2fa6225855f17d2) (w 0x18c25f6c2a50681 0x2faa5f7c6510542 0x29725f4cbab17d2 0x1940494beb8ac6))) (q (q (w 0x1a741b5854297e3 0x15fa5f9c64d13fa 0x183c5a24bf58ab6 0x14145874bf78b1a) (w 0x2c2e1ab8b0a97f3 0x25a25fdc1f10b91 0x1b443834bfd86be 0x195c4e7427d84fa)) (q (w 0x180c34e47078726 0x2c4e2528b1297ff 0x19f2593cb27072d 0x300e3498c01878a) (w 0x1402602c1ef006d 0x1804595452b8a56 0x18ec3474c07872e 0x302e1c985429813))))) (q (q (q (q (w 0x6c62de81b10b31 0x191a2dec2b10529 0x26a2606c6f30f42 0x117c6064c0f87f6) (w 0x3e424a4c11857a 0x193c3164c13889e 0x1a44608868a982b 0x305e22784949823)) (q (w 0x135a60cc0a90d75 0xd1a26bc391072a 0x1bcc3d04c1b8552 0x267e17a899e8f43) (w 0x4fa60cc03f1831 0x119422c413f88a2 0x1e6e3a8879a983b 0x307e2e2831b0d09))) (q (q (w 0x1a7c34d8403159d 0x171418a867e959f 0x308e2c485d89843 0x182a612c3050d89) (w 0x10e42414c27872a 0x2d1e25d8b469853 0x220a615c4390901 0x22bc1a04c2d8c76)) (q (w 0x30c607a8182985f 0x30ce2738937090d 0x301a61ac8db0661 0x19643404c0791d2) (w 0x30e62398396986f 0x15fc2be84cf11d1 0x30f6292857c9877 0x198261fc2410d39)))) (q (q (q (w 0x3d41574c4188de 0x61a621c2eb05e2 0x4ac2754c4581d6 0x226e2c6889a988f) (w 0x6225a9c02116a5 0x85c1a14c4981fa 0xadc05080c49897 0x77c117810b08c2)) (q (w 0xe240b0815f09d6 0x1cbc3728757070e 0x3161a7876b0ec6 0x8bc1f984610de1) (w 0x42e0b0815f03be 0x2982117c4c1092d 0x146c48f43f38a36 0xc2c40e446186c2))) (q (q (w 0x298612580848dcb 0x22626c219068d 0x23545dd4c4f80a6 0x16342fa4c518a16) (w 0x3156560873098a7 0x13b262bc3570d21 0x8741a34c5987aa 0x12cc18588d298b7)) (q (w 0xc141ad838691a7 0xe1c15c868e98bb 0x9d435f4c5f86b6 0x14d41cb4c6184e6) (w 0xc0c1c34c638a72 0x9d40d04c658696 0xb041a34c6784e6 0x18c2635c34318d3)))))) (q (q (q (q (q (w 0x143451b4c6d88aa 0x11bc232862c98df 0x31ce03e826c98e3 0x31c263ac2190685) (w 0x119422a4c778b1a 0x31ee160869e98f3 0x1eaa056c0ad0529 0x25c4137429588da)) (q (w 0x7042d847ab84da 0x31f609c818492e3 0x119456e4c7f8aba 0x32061ea85d895bb) (w 0x320e2b888d909cd 0x23f61ce88fd17c1 0x2b2621c8ac917c1 0x24de27789370901))) (q (q (w 0x17d42f783fd07c5 0x19263d08648990b 0x5d23d0c2a90681 0x752643c1730162) (w 0x19443174c8983d6 0x7041344c8b8542 0xd0c05e833e991b 0x5c41218068991f)) (q (w 0x4ac4a8406982de 0x324629484fe92a3 0x273a5d9cbb30cf9 0x18725ecc9c517b2) (w 0xb1415647778eee 0x12445a984969927 0x2d7605c8b5c96a7 0x26c264ac70504a5)))) (q (q (q (w 0xb041bc49b181ee 0xbec47a4c97847a 0x23de47b838a91eb 0x2264ccc1d092d) (w 0xb141554c9b8172 0x1eaa64ec6370c5a 0x1a3264fc26f00a6 0x3f447845f98bf2)) (q (w 0x152c4d88187030a 0x24d2478c8ef12aa 0x20c00489b181ee 0x25542a588f10102) (w 0xef41d64ca191de 0x329624c84951947 0x112c31b444d889a 0x18b41628636994f))) (q (q (w 0xaac31b4ca98896 0x2db2655c44b1952 0x1a9c47a4cad842e 0x32be479895491eb) (w 0x23da658c1cb05e1 0x7ac0e848f785f6 0x1f92659c5af0b6e 0x3f40c34cb58336)) (q (w 0xd3c0c88388996f 0x32ee2c185d89973 0xa2c14982f312ed 0x25d4392871b065e) (w 0x126413b844b1972 0x7400f834f0fa2 0x5dc41287fd00f6 0x49c0a7813b195e))))) (q (q (q (q (w 0x328440586a70a96 0x1c4c47a417791de 0x269c13b819712ea 0x1dc028804f0fa2) (w 0x3dc4bb87e70012 0x35c07f80fd01da 0x23bc47881770306 0x328440589550a96)) (q (w 0x1c4e203860c82ef 0x202e2fa8a510bd9 0x5da477c0f70305 0xf242da41778aa2) (w 0x23d64af87e291e3 0x6940f382af05d9 0x150a0e9cb9f03a6 0x1a7c34e8955880e))) (q (q (w 0x25de317833712eb 0x18824d3c2930c41 0x1c141284a5192d6 0x32be14982d89943) (w 0x125a37dc6fb04a1 0xcb265cc3c9077e 0x32fe16c8cbd849a 0x1a02660c07104a9)) (q (w 0x7c6514cc385ea 0x17ca651c499092a 0x33161ed8501080e 0x331e0e9801d173d) (w 0x332600e801f0b6d 0x622665c2771775 0x1402666c1490176 0xd02667c13b0a62)))) (q (q (q (w 0x119c2804b6196c2 0x40a550caa108ae 0x2612668c003000e 0x3ec64d498583f2) (w 0x115a669c2f105d6 0x18c442a4cd588ce 0xe5c2248c9099af 0xa341a9832c9923)) (q (w 0x3366074800886a7 0x181c3504cdb81ca 0x337e2c2861e99bb 0xaaa670c64d1475) (w 0xfec16085f3066a 0x338e300869b0d3a 0x1a7427983350be5 0x1a644c544f38d36))) (q (q (w 0x17d435585008d33 0x177427b86ac9317 0x1a7c19b898a8bbb 0x13c434f46998d32) (w 0x1a642ef83350d5a 0x19fc45c84f30bba 0xe5c5d583c90ede 0x18bc31680c119c6)) (q (w 0x1a7219acc710c9a 0xafc0d4860306d2 0xcd43408a0b1172 0x1934317862d0182) (w 0x17bc1fe85f4866b 0x1ab4244876e89e7 0x31c431685e907b6 0x12242b0876e8bbf))))))) (q (q (q (q (q (q (w 0x18b463886ad0d33 0x338e1ce84169317 0x1362380c70104ad 0x2b7407485010a46) (w 0x60c1e4839701fa 0x262c355862d18e2 0xe5c19d888d0bbe 0x17240d282ab18e2)) (q (w 0x18bc31680c10792 0x211c39a88528bbf 0x5bc1bc498b90e2 0x23e60da88f899cb) (w 0x339e203840b19c9 0x17cc1fd83ff19c9 0x1dbc26380d119ce 0x68c19a8cc50686))) (q (q (w 0x3042e481a50556 0xe5c27986ab0c5e 0x33163168c710792 0x694155814f0edd) (w 0x177c662862f0182 0xf243168c710b92 0x339e1b087fc99cb 0x339425f844b1315)) (q (w 0x3396316849b066a 0x33a63eb819d10a5 0x61c026800900f6 0x31c43b784bf0916) (w 0x53c317862d0182 0xaac66286ab19ca 0x172431780c1034a 0xf241cb85df09e6)))) (q (q (q (w 0x26ea2efc62d18e2 0x1dbc0a782951402 0x152c0bb84cf097e 0x148c2804a0198e2) (w 0x53c662c55907b6 0x177c33f88b91376 0x3396316862f0182 0x6a430282150be5)) (q (w 0xe441ed84d90636 0x22e41cb8ceb857e 0x1d045984ced8182 0x126c1ce84810e9e) (w 0x1b2c5894b319076 0x213c40b87e901be 0x13ec59886cb906e 0x10c414583d109ee))) (q (q (w 0x266c40644f785ea 0x1d4c38b881b1337 0x20ec24d839d0902 0x13dc5c386110d96) (w 0x33946758ced09aa 0x10c414583350896 0x22e450082f518e2 0x18b406085df0cfe)) (q (w 0x4e40c144f78c5e 0x21c435887bc8d97 0x21744cd86c710a6 0x122435686111036) (w 0x280427b876f097e 0x177c33f82f51172 0x18b4060828b066a 0x15c227bcc710c5e))))) (q (q (q (q (w 0x1a6454145df8a36 0x13de27b8c710c5a 0x1561a1805507c5 0x11242f782450bea) (w 0x6a410a84f3072e 0x1a0445c8a0b057e 0x18b427b862f0182 0x18b42ee876e8d33)) (q (w 0x177422580548bbb 0x17bc12286990726 0x22e410a84f30bea 0x282c34082bf0352) (w 0x18bc31680c109ee 0x1776076831c80ab 0xafc30789cf1972 0x19f43178a0b0d02))) (q (q (w 0x1a6602a86ab09ee 0x266e42e839d0831 0xd9c4a380e9023d 0xf7c1a18009063a) (w 0xafc0d4821509f6 0xd0a27dc0c11172 0x17cc1228a01829e 0xf3434c876f09f6)) (q (w 0x15430789cf0726 0x22e415f81a9042a 0x13dc3408a0b0cfa 0x156317862d0182) (w 0xd4427bc9990d51 0x82436086f889f7 0x1a660a783468413 0x3a437cc083030d)))) (q (q (q (w 0x2cc60a489109333 0x2c525c3c7610829 0x2c561358269009a 0x2c52672c14b0685) (w 0x834675c343191e 0x1a74239865e99db 0x72407782f299df 0x18bc56388b499e3)) (q (w 0x33d600e818699e7 0x20467bc0830011 0x33ee05e82f299f3 0x33f61a382370681) (w 0x60a67fcb5f0755 0x16342db4d018ac2 0x3416163833e9a07 0x9a2683c0bf0c61))) (q (q (w 0x2efa684c1ed03ce 0x33be1b4860319de 0x2f12685c3990b6d 0x119c22a4d0d86d2) (w 0x158c34f86311a1f 0x140c4d783e49a23 0x26764ce865e87cb 0x1eaa5cecb9d0d35)) (q (w 0x17ba689c26f0422 0x18441088d158c06 0x3466040817e9a2f 0x346e106898f0685) (w 0x341268ec6110d59 0x79c1334d05857e 0x267432e4d1f83da 0x142c28688088cbb)))))) (q (q (q (q (q (w 0x34864938824933b 0x552691caff1945 0x158c4cc4d258896 0x34a62d686ac9a4f) (w 0x1f92695c9670c5d 0x1ab2696c84b0966 0x184c356426584ca 0x125433c862c9a5f)) (q (w 0x34ce3098ca49a63 0x34d6412850d0fed 0x9a404181e703a9 0xf542094d3784d6) (w 0x34ee09a88ee9a73 0x14e42be840502e9 0x34fe2278ca49a7b 0x23be2b1814711dd))) (q (q (w 0x350607e80830311 0x32126a1c1c905e5 0x3041a34d458c22 0x352603d80089a8f) (w 0x183c2da4d4b80ee 0x353e3dc86209a9b 0x3fc6a8c5630305 0x258c15683409aa7)) (q (w 0x1fec28d884c9aab 0x10943ec499d933a 0x61402783429aaf 0x27c42a44d598296) (w 0x2d741a04d5b8af6 0x193434e4b5d830a 0x357e2c288169abb 0x24c04d840500d5)))) (q (q (q (w 0x2d766ac8b5c9ac3 0xac09187970239 0xf4c516479781d2 0x101c3054d6387ae) (w 0x359e26b81209acb 0x4726b4c365067d 0x3940bf4d6b83de 0x8646a24d6d828e)) (q (w 0x227e308889e9a8b 0x18e45744d6f8042 0x158448083e495d3 0xe4c2a44901800e) (w 0x26744a64d718722 0x35ce6b889f6929b 0x1a7a683cd070f41 0x343a6b2c69d1aca))) (q (q (w 0x1f41334d7589ea 0x35e614081bf1aef 0x10a46bdc42b072d 0x100c1e2842c9afb) (w 0x6c010826c9aff 0xbac64d86ab1b03 0x14a42a14d8385e2 0x11cc59c840111d2)) (q (w 0x1a041e48a8e9b0b 0xe4c5484a8f8cfe 0x2a46547866108de 0x1aac11d824104d1) (w 0x9b402782229b0f 0x79c0d18d091b13 0x189c2c84d8b83da 0x363e018811e9b1b))))) (q (q (q (q (w 0x1a82117c55b045d 0x28926c2c69d1b0a 0xd9434e4d918ab2 0x1ae45324d938cb2) (w 0x36562b2817714cb 0x13fa6cbc7050ea5 0x1ddc2cb4145828a 0x36661b6869e8eef)) (q (w 0x172a6cdcbab18f1 0x367633d81f50792 0x22126cfc2030ba9 0x16c26d0c3c9077a) (w 0x235c12a4da38b8a 0x369e2e183969b4b 0xdd61ba81a706ed 0x1a921bbc6b911bd))) (q (q (w 0x2b9a46fcb3906de 0x36a60cd86b905f6 0x225e2c288970f7d 0x9a619c4391865) (w 0x36ae04180fb0392 0x36b625184a90fcd 0x36b43f884a510ad 0x20d425987e29b5b)) (q (w 0x3d467d8c308967 0x15ec1e28c3899f7 0x27c62ae857f13e2 0x10ba61cc39d0b35) (w 0x15e46d7c393072a 0x20f24e2cbb3138a 0xbaa259cdad0966 0x184c49f4dad858a)))) (q (q (q (w 0x12441df8a5c927f 0x36ce02782689b63 0xe54299860b0d49 0x36de1d684969b6b) (w 0x9b26dcc3c7006d 0x1e6c3114db39b66 0x9b23cdc4391852 0x1c226ddc1f103d6)) (q (w 0xa7c1a04dbd924e 0x36fe0a58c4a853f 0x37062c781c10351 0xd041a182171935) (w 0x142c1fa87349b87 0x371628684ec87eb 0xe5a025c04b00d5 0x149c4604dc78cb6))) (q (q (w 0x372e4db857e9b93 0xc646e6c0cb0249 0x12f414a4dcf9762 0xe441ca84d8852b) (w 0x2b762458adc9ba3 0x24ba43cc55f10f1 0x158c384492f8c22 0x333e2b08cce8e13)) (q (w 0x2eea464c5631191 0x158451e4bbb8d66 0x26c62b189b0947b 0x3022666c5611999) (w 0x154c6144c098d5e 0x32363098c8c9853 0x2cc26e9c0e91645 0x4046a14b318ac2))))))))) (q (q (q (q (q (q (q (q (w 0x1ce62aa87389a87 0x2f825c4c3c31711 0x1abc62e4be18aaa 0x34ce3558d3298bb) (w 0x2cfa677c1a719dd 0x145d04b3f8d72 0x2f8e2aa8be29743 0x11825a3c563168d)) (q (w 0x6c6914461832a 0x1e5e0d287969a47 0x285a480c1491201 0x155c0064a178d5e) (w 0x1c9e3598726801b 0x3142564c5551591 0x1ad44694c518a9a 0x24de2a9893691a7))) (q (q (w 0x2c1a62fc6b318bd 0x158c55b4b078aae 0x2a362ac8a8c956f 0x30aa589c54f1625) (w 0xaa46834c2b8aa6 0x332e3598cca9a0f 0x1e5a656c0071959 0x158c6de4797800a)) (q (w 0x1ed62aa87b49b7b 0x31425a4c60f1691 0x66c4694c518d72 0x226e307889a91a7) (w 0x2dfa47ec55711f9 0x1acc27d4b7f8d66 0x30ce2a98c3289f7 0x2c82688c5611a21)))) (q (q (q (w 0x4ac0624b218aae 0x37561a7887e818b 0x105a6ebc23b0c15 0x153c1ce842500e2) (w 0x2b1c331862e8a9f 0x2cbe00d8b2e9bb3 0x1c9a6edc1c9173d 0x10cc5104ddd86c2)) (q (w 0x2436309890c9bbf 0x2cca6f0c50509fd 0x16142cc4de38c26 0x2bbe0018aee9bcb) (w 0x10943ed4de78312 0x37ae21287c69bd3 0xf8a6f6c0f50535 0xf5447e4def87f2))) (q (q (w 0x37ce16082ec9be3 0x30c26fac01b05e1 0x72c5474df7826a 0x37ee05f86369bf3) (w 0x37f607a82a705e5 0x334a6fccdf905e1 0x14c58a4dff921e 0x16c45af85ca962b)) (q (w 0x61c55a8cf69c03 0x37b40d44ab58d56 0x3d45be8c309c07 0x381e09b81849c0b) (w 0x14c0bf4e098102 0x22fa705c08104d6 0x14343e74e0d80fe 0x3846501876e9c1f))))) (q (q (q (q (w 0x2b1664885291589 0x87a648c0eb0305 0x384e2f785ed00ae 0x385666981c90011) (w 0x61a70bc0fb0011 0xb141764e1980fe 0x13cc3064e1b8cfe 0xdc434f44f38bde)) (q (w 0x33fe67f85b69c3b 0x6125bec0f516f9 0x387e040814d0ac2 0x15f2710c14d0309) (w 0x30a441a4e238aba 0x389e42a8e259082 0x3292714c0d702fd 0x2d042094e2b8ac6))) (q (q (w 0x38b62ac85009683 0xd02717c0b70681 0xa946794a1d943a 0x38ce11d833e9c63) (w 0x6a271ac539136d 0x18ec4364e378532 0x34bc2c74e3990e2 0x38f62398bd89c77)) (q (w 0x298a71fc44b0c59 0xd9c71b4e418896 0xcf2721c3470686 0x17ca722c3630532) (w 0xcfa5e3c5f1178e 0x841764e47854a 0xbb2724c2a5172a 0x392e01081c31c6e)))) (q (q (q (w 0x26a232ec65d0d39 0x393624a8499077a 0x197a727c4a91851 0x309e6b2865d184e) (w 0x1a126fac01d1be9 0x3912728c3c50786 0x9042f74e458282 0x3e41764e5389e6)) (q (w 0x37862188de09cab 0xbb417881c51c6d 0x1b3e3678c089caf 0x1ece35787b31811) (w 0x13ac574cae90d1d 0x229c445875f0f62 0x396e07f8cb09cb3 0x6a272ec29305b5))) (q (q (w 0xd0272fc311062a 0x2a1c51d4e6186ca 0x398e18e8680950f 0x39963f189b70921) (w 0x6441b089730e4d 0x27143ef87f10c76 0x399427a818301fe 0x149c3ee854b0a0a)) (q (w 0x1f141e285250fe6 0xeec43c87ef1afa 0x148c4db8521072e 0x155c3f189eb02ee) (w 0x5dc2a5857e938b 0x148c4db89c51ccb 0x155c3f1817713d6 0x11e407e88f4938b)))))) (q (q (q (q (q (w 0x27ae55f863091eb 0x399e18981bd05e1 0x19fa734c20d191d 0x37c44104e6b8c9a) (w 0x20a441688271046 0x2c6e58d85c09be3 0x39b600481d51b65 0x39be0d581f904d1)) (q (w 0x1f12364c1b50d91 0x224a738c193031e 0x155469c4e738d6a 0x1e962aa87a49ceb) (w 0x235e12988d70829 0x13fa650cca10d51 0x157c22589af1c9a 0xeec1e18878935f))) (q (q (w 0x39de041826e90f3 0x22c42cc863915e5 0x1ea436387790cde 0x2bce1508b4e8cdf) (w 0x22d268ac2151a29 0x6c0c148b588de 0x39ee14882de9cf3 0x150273ec40b0c19)) (q (w 0x39fe0b8816d00ce 0x269a713c7511c4d 0x27c434249a78872 0x3a0e26986811d03) (w 0x216a5d1c6391745 0x105c20a839d07aa 0x31563598c549d0b 0x21ba141c1ed0505)))) (q (q (q (w 0x1c1554e878d6e 0x2b9e17e8ae69d13 0x882745c2a50c61 0x26fa746c9670bce) (w 0x30d427649bf834e 0x3a3e0e58d86986b 0x3a4612382410131 0x612749c50502e5)) (q (w 0x3a40bf4e958aba 0x33aa74cc0831d2f 0x144c3794e9b8432 0x3a7e1858b3e9d3b) (w 0x239256ac35b15a9 0x2d740c14ea19332 0x6a2751c13916bb 0x1cda752c27f0502))) (q (q (w 0x291a753c5170a26 0x145c74e4a47895e 0x3aa630b8c429d3b 0x944129800f0375) (w 0x16c46dd8e009d57 0x3abe09e80089d5b 0x3aaa758c1351221 0x612376c6bf0dda)) (q (w 0x86c1354eab80fe 0xeaa75ac97f1d67 0x3ade5af85b71992 0x222c3d88b831431) (w 0xe1c52386c51d4e 0x2e0e445876318ba 0x2e0a75cc13713cd 0x27ba5c1c88b0e4a))))) (q (q (q (q (w 0x11443184ebb803a 0x3afe26986809d7b 0x16346d1c1c11b45 0x1b9c2fe4ec18c22) (w 0x15ec29a8d7c8bfb 0x2b8c517857f1d87 0x39409a817e945f 0x18dc56384549d8b)) (q (w 0x287c3d88ae89d8f 0x13b2574c50b1116 0x15fa2e8c6910ba2 0x23541c54ec99afa) (w 0x192e22d864a91ab 0x13fa5c5c6391715 0x9040d44ecb8ab2 0x3b3e23881749d9b))) (q (q (w 0x15ec2be84cb1af9 0x3b4e326869e9da3 0x2aa276ac2930e39 0x1cbc5d34ed78a1a) (w 0xecc2e04ba78d52 0x9421d9c5990b3a 0x1aa43828c5505aa 0x6a22e0c4fb0d66)) (q (w 0x3a0475f4ed98b8a 0xbfc0d682d89d03 0x3afe257856e85ff 0x167227bc20309ed) (w 0x26ec2bf4edb8b16 0x33060da8cc09dbb 0x15f42bf85391375 0x187c32586229dbf)))) (q (q (q (w 0x3b862c683348c97 0x17642ea83ed0bfd 0x3b96294869e9dc7 0xaaa773c1fb04a1) (w 0xf144744ee98182 0x23a42bd4eeb9876 0x35342c985b29ddb 0x5fc5208d489ddf)) (q (w 0x3bce2c68cfe9de3 0xcb277ac04d0011 0x2a42de4ef78406 0x2e9a2dec331065a) (w 0x326a5d3c6b91526 0x32c41758db31b02 0x1ec45d34ef98396 0xb145484ba79116))) (q (q (w 0x1b45ef4efb951e 0xb2c163869c97bf 0x360e6d98d829dfb 0x2fea77fc5850c45) (w 0x2fee48a8e6b0792 0x39ac76983c91671 0xf243404f01922a 0x3c0e5de86590b92)) (q (w 0xcca782c29d169d 0x6ac0bf8127137a 0x80c456825100da 0x1a124dec7050d9a) (w 0x3c1e18b85c309aa 0x3c2623183ef1165 0x3c2e36287850765 0x3c3616082c705d5))))))) (q (q (q (q (q (q (w 0x310a4c9c3d51325 0x26ec7614f0f837a 0x15ea788cae31dbe 0x15f42148f139376) (w 0x3c5421588e89e2b 0x10ac4634f159876 0x201431d88089e2f 0x3c6e03882529e33)) (q (w 0xde278ec2fd0fe9 0x1c2c14b4f1f847a 0x21dc285884a852f 0x260613b89808e17) (w 0x390a5b9c21716e5 0x8dc1bc4e438282 0x319a790c341068e 0x8ec1a14f238d82))) (q (q (w 0x9b44064f25848a 0xa5e05482969e4f 0x1a2a794cc950d51 0x3a9c39b857307e2) (w 0xe2a345c4a1093a 0x10e450d427b84f6 0x181630285f09e57 0x31e24bdc39d12f5)) (q (w 0x18ac02a4f2d817e 0x15843fd4f2f8c52 0x3cce5d886809e63 0x188279ac2150c09) (w 0x1d443cc84831746 0x22a445387bd05ea 0x3cde1e680369747 0x16d279cc4250fad)))) (q (q (q (w 0xf2426c4f3b8b8a 0x3cf6340867f08da 0x9aa582c50b1609 0x1f7a79fc20d04fe) (w 0x9b2372c9730dca 0x1a027a0c1bd14f6 0x1dba7a1c6590632 0x25546ae4f458c9a)) (q (w 0x282c0d449559da6 0xda41b281a89e8f 0x19c44c685709e93 0x1ca439687a90ece) (w 0xc4c18781a89e97 0x38ce1b48e329e9b 0x2f0a7a7cf4d05d9 0x323a5e1c1a70476))) (q (q (w 0x196415680070442 0xcfa5e1cbc31aca 0x18045d84a1d943a 0x17143b7858f1ea3) (w 0xc6c5058e6b099a 0x3d4e32682a10352 0x6a41fd8bb11415 0x27f432686ab0be2)) (q (w 0x3d5e21c87b49eab 0x9dc3ec82fd0f91 0x28627acc389070e 0x11027adc88f131a) (w 0x34a220c0570bc6 0x1f3a7aec0b108ee 0x251a7afc7db0a16 0xd844384f6188ee))))) (q (q (q (q (w 0x268c46a4f639006 0x1cda46ac80d1e72 0x22c228ac5190a2a 0x1bca28cc2570e22) (w 0x38cc7a74711883a 0x139c05586ba9c67 0x1d4039840f09da 0x3d9e71b8f4e9ecb)) (q (w 0x36960da8da519c5 0x1c7252cc49d14b1 0x7146214f698516 0x3db61bd8f5a9ed7) (w 0xc14184834d0341 0x109c4a9887f0de6 0x145461283868343 0x222c50c84210e4a))) (q (q (w 0xbd417844279126 0x145612a838b0356 0x254e42d8b750011 0x3b840d482151789) (w 0x29b65368752984b 0x3dbe60f8f431849 0x8d400480290125 0x1941a187a10426)) (q (w 0x13344aa4f7186ce 0xfa42764955922a 0x14243dd8aa90eb2 0x3dce286880487d3) (w 0xe1a7bac06502e5 0x11c44a34f779ec6 0x39827bcc123023a 0x22ba730c1a91c6e)))) (q (q (q (w 0x6a27bdc34116ea 0xb140d44f7d86d2 0xbc400b8f789eff 0x1a0255cc0ef1572) (w 0x373c5d880311b8e 0x32c18c816d00ce 0x2ce45d88d8e9b8f 0xdbc0638c870a7e)) (q (w 0xdbc7ba4c8780ca 0x19c5d881249b1f 0x31c0d4816f005e 0x3dd6065811c9b9f) (w 0xf3453a82e70245 0x1a0432b83971e0e 0xf3618b8bb10d0a 0x29d61b7853f19b9))) (q (q (w 0x5c2783c1e90239 0x310a7c0c0cb06da 0xdbc53a83cd1e02 0xf3618b81a70346) (w 0xbc40d480171ee9 0xe2a7c1c0ef14aa 0xeb27a5c6b91e96 0xc6c0d44f858006)) (q (w 0x3e261b48be69f0f 0x21727c5c2a51e9d 0x7e47944f8d9dc2 0x26342754f8f8686) (w 0x94a4c6c4390c42 0x160c6854f9183f6 0x7d40f385b09a17 0x3840fe4f938d56)))))) (q (q (q (q (q (w 0x5fa0fec2f905ee 0x3e5609c8b7519b6 0x211a7cbc1951285 0x35c51f4f998ac2) (w 0x4e40bf8341147f 0x3845fe83849f37 0x223c454872f0c8a 0x7f25fec2fd0d52)) (q (w 0xa2c16f82d901c6 0x1c5c65081f9067e 0x4e440041fd8d52 0x32840fc834303fa) (w 0x1b7409841fd836a 0x28d421d80018002 0x142c42d83d50f6a 0x5b408a8c1e9f3b))) (q (q (w 0x326c7b8805d0352 0x5fc6e380e9055a 0x1f5440081390682 0x1bbc6114dc79ada) (w 0x4c41a186dd03f2 0x28d421c843b024e 0x3e746e383d50f6a 0x229c3af850b03fa)) (q (w 0x3e5c35c87bf0f12 0x4e474b89528263 0x5fa0fecd6d0ffe 0x12842b746dd99b2) (w 0x28d421d840f1bbe 0x3362377c50b09d6 0x49c1a1817f043a 0x1d403881310dde)))) (q (q (q (w 0x229c3af876700e6 0x4c60368d6d0d72 0x1d7c51a80ab0001 0x1ae44538f970f6a) (w 0x20e44a9c3d50a16 0x2dd466c8ef09847 0x3e5c3fc4b758272 0x1c43e68c2316ea)) (q (w 0x35b4098807300ea 0x207a098c87100da 0x3e5c3fa4c2392a6 0x1d461188191f2a) (w 0x1b4098881f00e6 0x150420080948263 0x5b40b980cd0222 0x5fc074800900ba))) (q (q (w 0x1fdc3778ec5024e 0x3e5c3e5875f0ece 0x20c403a8071114e 0x203435c81311076) (w 0x4c60368f9909be 0x22a417e895310d1 0xd040bf828b01ae 0xf544004c238d72)) (q (w 0x371e0938139146a 0x3e5c453875f1846 0x3a44464c238d72 0xd0c0bf8f191bbf) (w 0x128c09383f50682 0x308c7ca88070dde 0x1d9c3af807300ea 0x1b47cb86b9114e))))) (q (q (q (q (w 0x3e544a988189d2f 0x1b43fa807300ea 0x2dd43e64ef19f2e 0x1d403887f91846) (w 0x3e5c7788e9700e6 0x20225bac06d1ada 0xbf457381951f36 0x1ae45ba8877103e)) (q (w 0xbfc5fe4b7580da 0x1c5c32286ef052e 0xfd450b875f0ece 0x128c17e88a70d52) (w 0x20c4417807300ea 0x4c45ba883b101e 0x4c67cc880d0d72 0x10742078a2d09d1))) (q (q (w 0xa5e2b885730942 0x94c0fc8dc70685 0x1aa47cb875f0e0a 0x201217fc6b9114e) (w 0x28d421c83d118a6 0x1fe41a1812709d6 0x7f41298f9503f2 0x1aa47cb875f0e0a)) (q (w 0x23e428586ab114e 0x3dea0fec5cd0d72 0x103e09c817f01d2 0x3e3a0fec1fd05fd) (w 0x1ae40fe84e982f6 0xbfc7ca87f483fb 0x7f60fe84e91f2e 0x1aac2c68cc91119)))) (q (q (q (w 0x203435c81fc89d3 0x7f643881311f32 0x20b2102c20512a5 0x13ac1e8843918a6) (w 0x3ada5bac50b146a 0x2e8c4164bfd8d56 0xf442518c53105e 0x3840548a1f0906)) (q (w 0x2dd402080010876 0x7e40d982051052 0x1d7c382825304aa 0x3e5c45386a90ea2) (w 0x203c41888f9104e 0x3e6409881fd1076 0x640686b90d56 0x19f2098c1951e95))) (q (q (w 0x181c7488bb11afe 0x19346ae8d111ea6 0x32120fecd6d0ac2 0x15844094b758d56) (w 0x17847a9833e9847 0x314e6ae83350c06 0x32166c98f511e85 0x35fe0d4831b0f2d)) (q (w 0x371e0ca819d0f8d 0x255417a81fd11aa 0x34447a98f250272 0x357432686b91ada) (w 0x3d4a0feced30a0a 0x7f40bd83411e4a 0x143414b41fd9aba 0xa5e35c8801032a)))))))) (q (q (q (q (q (q (q (w 0x13bc27684391ee5 0x49c09c829707aa 0x2f0c6c982ac91ab 0x1cc03a88d50682) (w 0x1d9c3af806d1ada 0x150a46ac6b9114e 0x3d0c5e08407099a 0xd0c5e281391b26)) (q (w 0x94c46a883a9787 0x235635c86a90e0a 0x4e46428d7f0011 0xab26bfc215043a) (w 0x35b46bf8341190a 0x3a460368f289aff 0x7e435c88d51afe 0x3e6426f81fd1786))) (q (q (w 0x65457348d5901a 0x128c17e888e9aff 0x143434f88070c72 0xa5c1ea84ed0a0a) (w 0x1ae445387670ebe 0x20f46bf87f8852f 0x1ae40398075052e 0x128c17e8130852f)) (q (w 0x4c641c88691002 0x15ac2868ae7100d 0x1d7c1ea841509da 0x4c445382970e86) (w 0x4c635c81270272 0x21841ea8cbb19fd 0x6ac0da82fd10d2 0x1efc65088a90f12)))) (q (q (q (w 0x5fc06b80e90d56 0x3ca40fc86b900da 0xd041a1828b03f2 0x47a098c6b90262) (w 0x6a42a1802b08da 0x1a7c301840702ca 0x2dd400486270d3a 0xa840bc81390296)) (q (w 0xa5e19f8343191e 0xac2a184d7023d 0x178400481a90d42 0x3b1c32a86531eba) (w 0x8740bc833b1a22 0x5fa26bc297042a 0x103c26b83411bbe 0x4c426f82971ada))) (q (q (w 0x103e4068f9911aa 0x13a43ec854f10c1 0x87441e800900f6 0x1a7c2f08e1089af) (w 0x128c41b44e98d3a 0x18e4313867117fa 0x14640d581b509d2 0x1ea43a184d705fa)) (q (w 0x1e8437f87030516 0x1b40bd82530682 0x4c414b81f9081e 0x20347cc84df0d72) (w 0xb41cb429791aa 0x474004840708da 0x341434e869f0242 0x5e40a582c31466))))) (q (q (q (q (w 0xcfc1a18c8f178a 0x21cc2868f2a881f 0x30a226bc83d100e 0x2014251898d05ae) (w 0x1d7c3cc81950ff2 0x1ef46508ae70ea2 0x4e426b86b9114e 0x35b436e86b9024e)) (q (w 0x4c4207821d03f2 0xa5c20781f91d22 0x3e6440686b911aa 0x2a6c3da41319036) (w 0x3b4c2fb85050ba6 0xa5e1ea864d1aba 0x18045d88f431e8d 0x103e3268d5d0c06))) (q (q (w 0x600081311055 0xd0c09c8ab9124d 0xbc40d58ca103f2 0xc5c35c80eb0263) (w 0x14660e7800889af 0x3cc440486ef05fd 0x2ae417a838b032a 0x229c3b3875f0016)) (q (w 0x49c35c86a90e5e 0x51c0a580090272 0xd0c4c2817e85ff 0x1fe47cb883e8ba7) (w 0x174c09c82ff0dbb 0x3ac35c86a90e0a 0x1bbe5f38f8a85ff 0x1bfe79889391009)))) (q (q (q (w 0x3e5c50c84a310ed 0x229c3af86ff032a 0x1ae40938139133a 0x1c142e946ff8ac2) (w 0x1b72439c0eb0d52 0x1ae443981390dfe 0x135c07582ff0dde 0x141471986a085ff)) (q (w 0x10e44c684eb0516 0x135e26b880c8dbb 0x3b1c28cc5190b1d 0x27bc1a08919028e) (w 0x3d6a37fc561054a 0x128c0ca8ab905ea 0x1ae442587fb0012 0x23561ea8dc490e7))) (q (q (w 0x21cc36e8867100a 0x1ef43cc88a70ebe 0x23543fc48678d72 0x52c43388331072) (w 0x174c0938139028e 0x229c354875f0e0a 0x158407586ff0d72 0x174e40682ff09ae)) (q (w 0x33bc7b383130261 0x3ac2e984d70dde 0x4c640686b905fe 0x1c14102807504a9) (w 0xbfe35c86a91942 0x20aa26bc03f04a5 0x28d2000c0010262 0x1c14102895309ae)))))) (q (q (q (q (q (w 0x229c35481b30ebe 0x4c61ea86b905fe 0x14142b48b930d3d 0x16640fc8bda840b) (w 0x225435581b51942 0x108475f42ff8f7e 0x13b41d084ea89af 0x62b180008b33)) (q (w 0x174e18c86510d01 0xdfc56a868b1431 0x160c3168639160a 0x49c1a181f90bb2) (w 0x1ec43c4886d146a 0x10c421c875f0ece 0x1ed4453888b0f7e 0x20ec423850b07aa))) (q (q (w 0x9d435c887110ca 0x219e0da8c388d17 0x175a345c5610d15 0x1ed43c48505132e) (w 0x21b41ea84390f7e 0x7e4432883b108e 0x1ae434581fd1786 0x4415880d0ac2)) (q (w 0x18e456a8b0483fb 0x128c33948738ee6 0x3c9246ac6b905fa 0x200c34e8d650272) (w 0x3d6c33881950c72 0x21bc41d82fd0946 0x1ae444587a71036 0x11b423a811e9233)))) (q (q (q (w 0x203448c868a9273 0x7f600081fd1056 0xe5c1ad83e70bf9 0x18e43278b05149a) (w 0x21742c685c300aa 0x9d413985b910ce 0x1efc44a850b0b9a 0x1521adc6b91036)) (q (w 0x1ae42c1858b10e6 0x29fa345c6170b9a 0x25ec42e858d175e 0x9d4355835b0d16) (w 0x20ec40d87bf112a 0x384791435b8d72 0x18845d1864101c6 0xf5c09383410516))) (q (q (w 0x21b421c8a1f09d6 0x1ef43af879906b6 0x20ec423850b114e 0x158435c881b10e2) (w 0x1a2e3888c668c83 0x191432184d70ade 0x128c453888f0ece 0x20ec423850b05fa)) (q (w 0x1ae440d887110de 0x203400086410e23 0x1a12320c1fd0ac2 0x126c2dc8f431f0e) (w 0x3092439cbe110ce 0x187248cc5c5190a 0x16bc2c185e1132a 0x126c61583991232))))) (q (q (q (q (w 0x1e64439885d1ede 0x1efc3de8751112a 0x211c4368439114e 0x314c355881b1076) (w 0x15846298bc3042a 0x6d42d8885c8c3b 0xa2c2f088b10356 0x16e409c83410686)) (q (w 0x65446a869d1006 0x3d6c38b87a70c72 0x1aac354888b111e 0x21ce25182fd0d72) (w 0x3a448cc07b02fd 0x21bc439883a92a7 0x190435c861d1036 0x7f641581fd101a))) (q (q (w 0x2e0a30ec9a10d09 0x190635c838106f6 0x219437f8f5710d9 0x21ce2b088471076) (w 0x29040bf82a31a91 0x13ac4c2c1270682 0x21b421c88a70ebe 0x211c28588730dde)) (q (w 0x20ac4d288711076 0x265607585610d72 0x24d0c06d04ad 0x2c324cac1fd132a) (w 0x1ef431c8e330f32 0x141421c869f0d42 0x3ac37f887310da 0x1bfe2b088471076)))) (q (q (q (w 0x1d7c3cc89850db9 0x1bbc43688a70f7a 0x269441d88470dfe 0x265407585611056) (w 0x158c00086b903fa 0x7f656083848003 0x211c43281311035 0xd8c76c41318ac2)) (q (w 0xbfc401885d06ce 0x18e42fb867f0b72 0x211c2858b050d22 0x65444587b10ac2) (w 0x1cbc1c282f510fe 0x206c35c83490d52 0x21fa098c8710262 0x2217fc6b9033a))) (q (q (w 0x1dc03d887b1b9e 0xbc18d8093013a 0x5ba36ecbb100ce 0x4c440646ef90f6) (w 0x6a436e8a0a8263 0x200c09c836706c6 0x2c145d38639032a 0x269443888470a16)) (q (w 0xd2435c813104e2 0xd8c0d441318ac2 0x1bfe78e88068dbb 0x21ce61182fd1095) (w 0x206c43dc2fd10dd 0x1aa43978385130b 0xbf443b49958d72 0xd244ca4a4d903e))))))) (q (q (q (q (q (q (w 0x4c42b08711132b 0x4c64158001101a 0x21fc53fc1951005 0xdac1a48a9b8d72) (w 0x1cdc17b86c49573 0x2aa4397841d070e 0x1ae4250849d0d52 0x2c3640181951036)) (q (w 0x28625c1c97b10b9 0x200c0ca86b9161a 0x9cc41d8561114a 0x20341b58ab904ea) (w 0x4c4000882b0692 0xc6c2e2867e8263 0x4c62b181309573 0x2c364d28a410011))) (q (q (w 0x1b46fa870504aa 0xcdc0d5817f0d52 0x252c07582ed05e2 0x440686b9062e) (w 0xd9c7b34b938262 0x1b447d4baf81d6 0xcdc0d5817f0d52 0x7f247dc2ed05e2)) (q (w 0xd2435c88fb05ea 0x128c1f941fd81d6 0x20ec4378641032a 0x9cc35c880310e2) (w 0x2c321f9cbaf04ea 0x29541bc894b0272 0xfcc0d281a30626 0x20345c980eb03fa)))) (q (q (q (w 0x3de20fec1310002 0x3d3c18982f103d2 0xdac1b480eb0352 0x4c400081fd06ca) (w 0x2902000c5631056 0x6546ea4131826e 0x10e4219864683fb 0x11ec3da43f3943e)) (q (w 0xf9c5d846419a72 0x1a44323c6810bfa 0x211c582850b0c72 0x191a47dc88b0f62) (w 0x191e10181fb0c72 0x80c47dc1fb11f5 0x158440683510b82 0xbdc43886b90002))) (q (q (w 0x21c25c9c2f505f2 0x206c0008b9318aa 0x128421088929727 0x4640bd8e7e975f) (w 0x19c20d809d0132 0x126c2668bb10ade 0x142c58286390d02 0x19e2b087d7108e)) (q (w 0x9c435c88a70ece 0x31c636411984ee 0xa4c0b6886d019a 0x292c27d81270516) (w 0xd44032824903f2 0x1a4431c85f70352 0x1f5c423850b160a 0xd4435c888b0f62))))) (q (q (q (q (w 0xd4408c83190636 0x2e4c13b82710ac2 0x206c438880d0002 0xbe417b8646819b) (w 0x1fd42e0868f0d22 0xe140ca82f51012 0x1ec4354872f0712 0x46635c89411116)) (q (w 0x92635c8a7f174d 0x10cc1c38baf0de1 0x311c0ca83e902be 0x92442688090256) (w 0x1cbc08c827304ea 0x229c35486e30ebe 0x1ae40668941133a 0x42b0883b101a))) (q (q (w 0x17c41e883f2819b 0x7ec37488690f3e 0x170417e81f90406 0x2c1415c86ab05f2) (w 0x1b1208cc6b906a2 0x242c39b8f651f22 0x135c1848643083a 0x464408881d0ade)) (q (w 0x2c1434882b90bee 0xd4462a88730a16 0x1c1445387670ebe 0x1ae444587b10d52) (w 0xa4c21c86228233 0x33408c88708493 0x2034000883b0ac2 0x20342b080cd0e22)))) (q (q (q (w 0xae631c89a6819b 0x29620fec6b903f9 0x1b1450c8aa9175e 0x1ae417c837d07e7) (w 0x328419282d88c8f 0x16a378c6a90e2e 0xf4c1fb84ed007a 0x127432087370bf6)) (q (w 0x13aa01ec56d0942 0x1cdc12984330652 0x15bc20e84211eca 0x1b4c3c5803d00b7) (w 0x6b435f86e70d8a 0x191c1c5819d0de2 0x1d7c3a187bb0d12 0x1c1439788a70ece))) (q (q (w 0xd340fe86b90d52 0xf43dd43f78696 0x16c453875f0e86 0x1b9c36286d30f16) (w 0x229c3b3875f0d7e 0x3e6201ec6a90e0a 0x269c436405b87ee 0x1414769869f0c72)) (q (w 0x1ef43cc8f9900b6 0x38c4b4405b8d72 0x2e8c097812d03f6 0xa4c21c898d065a) (w 0x1aa436688a70ebe 0x21b42b6c7bd0f32 0xbe417b8f011f32 0x1cbc02d838505ea)))))) (q (q (q (q (q (w 0xf202dc6b90d52 0xe2c378819d035a 0xae4402403d8c8e 0x201215cced30d3e) (w 0xbe417b89550ada 0x14141fb838505ea 0x158402d8f310572 0x1ef43cc86a90e5e)) (q (w 0x440d81fd0d72 0x107436a405b901a 0xd2c1bf83f28573 0xfce13a82730d72) (w 0xa5e207829710c9 0xcb412682f7195d 0x1b3438b82930ada 0x21b21fbc2750d52))) (q (q (w 0xfcc1fb8297852e 0x1ae47cc87bf0f12 0x18e44d3829687ef 0x1e241fb85050d3e) (w 0x3e643de87990f7e 0x203402d881b0d72 0x16e066883b0002 0x6d40d684d7163d)) (q (w 0x1bc4102834d0696 0x21cc46a8ae7070a 0x1cbc45387671096 0x1ae444587a70d52) (w 0x1aa4397803c840b 0xd2c1a681fd0d72 0xbf42518670807b 0x1ae434f863910de)))) (q (q (q (w 0xf443d8384852f 0x222c3d382970a0a 0x1ae4354872f0d12 0x1a2a01ec81b040a) (w 0x28645548baf093a 0x81635c838105ee 0x1bcc2df843314ed 0x319c368841d0f02)) (q (w 0x128c46a84d70ade 0x229c3b3875110de 0x9cc35c888b0f4e 0x32fa1fbc50504ea) (w 0xfcc10283f7051a 0x1c5c42382970a0a 0x222c3d386a90d9a 0x16c01e881b0d72))) (q (q (w 0x20ec4068561019a 0x3634547403d8002 0x4dc5ba800915c2 0x1c741a8894110d6) (w 0x1b40bf812716fa 0x26f4650825503f2 0xbb414582f10356 0x1aa4382831701d6)) (q (w 0xd44438405b8ac2 0x1da40338802819b 0x229c3b38871108e 0xa2c2b086a90d9a) (w 0x33418b80eb05da 0x1ae402d827104ee 0x16e01e8001101a 0x15bc348841d0bf9))))) (q (q (q (q (w 0x9545ef871c80cf 0xbc417681ab0516 0x334102c38505ea 0x1aa4382872f01d6) (w 0x141c39b42978d72 0x1b141f98baf0a12 0xd2c1bf8351109a 0xfce13a82730d72)) (q (w 0x191432182b90add 0x2c1443784a309ae 0x229c3b388470a16 0x9d41f988710d72) (w 0x16c2b0829704e6 0xf4000883b101a 0x2634780886c80b7 0x49c14bc8471006))) (q (q (w 0x7f412a806d02fe 0xbb414582f10356 0x1c14453875f062e 0x1ae43de87990d52) (w 0x5fa15cc56101d6 0xa5c09383291342 0x6a214bc561069e 0x16446f68c87038a)) (q (w 0x745ba8f010012 0x7e40bf8a411006 0xcb443281270256 0x269414b84f70e3a) (w 0xa2c17881ab108e 0x229c3af831705da 0x1e6435486cd0e0a 0xae42b080eb0f7a)))) (q (q (q (w 0x1cbc10242978d72 0x3e0a102c6a90e0a 0x2dd4004862717fe 0x3b144c6813710da) (w 0x1b40fc832902fe 0x6ac14582551942 0x1d7c2b082f105da 0x1ef43cc8705114e)) (q (w 0x3ac35489bd10ca 0x6a431c8bfe8573 0xbd4189830f111e 0x200c43284a30572) (w 0x26f42b0884710de 0x7f410280eb0d52 0x3db215cc6b901d6 0xbb21f9c6b906fe))) (q (q (w 0x17dc145869d133e 0x6a21fbc99309ee 0x246f680c71e0e 0x5fc5208803003a) (w 0xa2c38e81270256 0x211c07582f105da 0x2862207cf4d0ac2 0x18e428286710702)) (q (w 0x103c301869d0d42 0x128c1f983f710ca 0x15844d2886f108e 0x1e2444587a701d6) (w 0x26821f9c6b90f7e 0x49c179817f0356 0x80c27b8a4b0516 0xae21fbc6a90e0a)))))))))) (q (q (q (q (q (w 0xf402d829707e6 0xf6000883b101a 0x21c443282030b81 0xbdc47d405b9036) (w 0x206c43885c105f2 0xe1417a805b0b9a 0x1ae4354872f0692 0xc34360871880b7)) (q (w 0xac405482d503b6 0x292c650807300ea 0x1c1410188ad09ee 0x90c0b742978d52) (w 0x158402d42b186e6 0xa4c574886c80b7 0xae627b83d50516 0xa4c657824d09f5))) (q (q (w 0xae4432835b10da 0x211c2858ba70702 0x1aa438b881b10e2 0x20341a4805b0d72) (w 0xfec0b7405b8ac2 0x29044a780c707c6 0x744d28865161a 0xdcc093824302fe)) (q (w 0xbb414582c10e3a 0xc5c10283f705e2 0x1ae4355805b01d6 0xc8c1ba85610692) (w 0x29341c2405b901a 0x1ae4354872f0232 0x4662b083490e22 0xfd4285864500cd)))) (q (q (q (w 0x21bc43888470946 0x222c3d888a70ece 0xfdc13982750d72 0x16c08c80eb040a) (w 0x20ec40686b90ac2 0x16e01e83490002 0x19e35c8195084d 0x46634a86011e65)) (q (w 0x3d545fd8957043d 0x924436421f9dc2 0xbc423821f1036 0x160c3de87990fae) (w 0x6a419186ab1c26 0x4642b0836f06da 0xbd414b88651536 0x21fc397819d070a))) (q (q (w 0x203435c81050d52 0x81210fc6650692 0x1ae410f820581d6 0x24c210fc349101a) (w 0xa4c2ec886d0b06 0x80c27b83d50516 0xd2443288471036 0x90e3df87890ac2)) (q (w 0x9244bd8f8d10d9 0x8dc70942979036 0x32ba15cc6ab0bde 0x46419682f5049a) (w 0xcd443682b90526 0x211c40d82970b06 0x1b3438b83490646 0x1e643df88950d52))))) (q (q (q (w 0x1ae42b082430f7a 0x4ac1e688028233 0x1c744d28847081e 0xbb414585610646) (w 0x87c08c831701d6 0x20341a4883b0d72 0x6ac06b82dc8233 0xa4c65e8cae843f)) (q (w 0x18e44f6886c8487 0x223c121828b0bb2 0xbf410184f707aa 0x2194423881b0946) (w 0x1b3438b834910de 0x1ae43df87890d52 0x18b4774862e849b 0x160c2c68b82852f))) (q (q (w 0x18e4436836d052e 0x19c44782431006 0x21bc40d84a305fa 0x9cc1a48323049a) (w 0x1aa4366871704ea 0x90e35c87bf112a 0x128c033836f1005 0x90c4d2886f081e)) (w 0x9cc2b083490d72 0x464406883b04ea 0x19e000803d00b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67708073929986562555887674),(6,12619077197077225750535),(9,130868802688602808906743815),(30,554664543110347114676711333982),(37,918845935957803149),(42,9187577560622870315190),(45,623989487873941800645439529054),(51,554664543110284052733297934385),(52,66498447057536491931697290),(55,12322888963682014994439),(83,6937420966373282454330931436748870),(86,34457448261756137867935784),(98,7160007531152248088733600360693789),(102,16911933499),(120,8191322754810400415879),(133,386576056749472643801173466243810168381466),(140,42041886238875215772800416729315131451),(152,86321730297995),(159,8966117539901095518355),(162,8191345281055680061597),(178,121508115734677),(187,1835103),(208,29231460159023548709892364514936360317275508834321),(216,13208413748962376736809),(233,599232499111764944048062873734),(238,108816532174561988473061446),(254,436900844861259805),(258,453132300513839294402938667055),(260,17531121683048928624328710),(261,32038452888361113923944458),(271,1396207703839670327),(279,1013428126947156118),(292,111829881506892948957519927),(306,122057536102543),(317,11806492698715493761041),(318,1918682085339255078928),(321,101716705263788),(322,11879694480),(323,10335928415),(330,1013431426891849943),(333,828762948898046099),(335,846779546430816403),(344,623988277693617491513252724884),(370,4706091024657837519533771406647470),(383,436900844928368657),(410,9335174031210683580598),(425,11585118260682304167978),(443,16913268865),(455,186372858675272),(464,4243161010154053894150),(473,108816532174561988472799270),(498,8634076146023963771018),(500,38689205319406831163146266),(501,1630361895557636173),(539,8597223194669492920470),(543,1950129011422593056),(544,15906463915),(550,69521425968616430548181126),(560,4612122919274195320861),(601,1117015867252736089),(605,119311441690777),(619,106390195037559124554121289),(628,626471413319574997075018350763),(633,9298230999068712468650),(635,38689574254271261716135983),(637,563001634427650090),(650,6491118844266153752427700827717646),(652,8634098644228005576842),(660,139103053766856),(661,8191340768109532520602),(663,1040453574210543751),(674,1135030266232520860),(675,8966117539351138853014),(679,12322888965331752443921),(716,856689267271199337874691670022),(734,6368958884011645846577117779017768),(744,517286689427102108695301729244003095109658),(745,1121529912375025817),(750,7932933217693809836183),(751,871548477895258300936769241117),(757,8670992143371883397274),(764,114852675792886373519163437),(766,4021867631414115401768),(770,8781708637711677890730),(782,108208048306936699987705926),(804,62476312257366017395436919340032163912),(805,921139219441970303187357696050),(814,9335169527061367193780),(823,8539496120686536751460354921783334),(844,120409074057386),(852,28992077918),(861,213856219643910),(862,13651153631026661179442),(863,213308745809960),(864,222652312666118),(865,224851335921670),(866,224853617901608),(867,3449143),(868,31435871654542306642878486),(869,122058341326998),(870,3547451),(871,13688047119174080364604),(874,3099395317540793450536),(876,3547417),(877,3186971),(878,851283145454321821),(880,3416349),(881,3514653),(882,136351656902713),(884,220455571390504),(885,3187043),(886,6125540256393235927987932551790632),(887,8006828266634064593036),(889,222656742391880),(890,3350823),(891,8191327264457543041159),(892,122057535963271),(893,1445681871819456550),(895,1116992773615460380),(896,4722789847075960176654),(898,3547439),(899,1139547610359202005),(900,118209782169742),(901,9298276025712023183453),(902,3383607),(905,138554371711148),(906,9335065931624279081170),(907,3547447),(909,3383611),(910,4722789854223926706202),(912,122055320363031),(913,129204361674891),(915,4612208486565724749856),(917,38687840053155601924227086),(919,3547457),(920,1441220604195176496),(921,3099395317538511470598),(922,563003285842886688),(923,224306009833544),(924,12322906983029065572432),(925,3383631),(928,3481935),(929,3514703),(931,1121530461929537689),(932,3383639),(934,3449175),(936,3514711),(939,3383643),(940,3416411),(943,3514715),(944,2842959),(947,3514721),(948,11585118278274758623261),(950,837771247530205330),(951,9003105606939157643476),(954,3383655),(955,35063091988392191936053318),(956,3449191),(957,11585073225236054728730),(963,3416427),(964,3481963),(968,824256598411174023),(969,139104060407989),(970,15200693644016407478328),(971,828755250638954631),(972,3449203),(973,284755831186615783449415794710),(976,1094478076094660755),(978,1558304301049856026),(980,3449209),(981,71939720181062681064751242),(982,11806492700365767835677),(983,23287824478),(985,4612231017210527318076),(986,576519582350270546),(987,4722803383716721393744),(988,3383667),(989,27918336094),(990,28186771550),(991,28455207006),(992,23019389022),(993,128658297307310),(1029,71939757254709658328088714),(1032,9150593984536427307062),(1071,8929260079443331440723),(1075,13208337187767973240879),(1084,1094495120404390089),(1085,16643465271),(1086,1044962120432017583),(1087,576512433376854048),(1088,136354475475033),(1089,4464634531777025081376),(1090,1094503917638443206),(1091,8781690611216795689130),(1092,3383599),(1093,27717009502),(1094,8966176068551625236614),(1095,4722911482202540408888),(1096,23690477662),(1097,4722803383716452892704),(1098,3481959),(1099,38689869460746878073749542),(1100,100615380738099),(1101,9150679564477508681926),(1102,119311240405195),(1103,1058448728514674830),(1104,11142297321521979711530),(1105,828762948495417479),(1106,119857237205085),(1107,28723642462),(1108,4722789852024635015190),(1109,10469482555),(1110,11142315338119512449038),(1111,1094477525801844870),(1112,1396182408629731366),(1113,36573880323514957748928556),(1114,1135043461982658745),(1115,999917328803635350),(1116,837771247731761298),(1117,139104596893867),(1118,37782437010074333683646490),(1119,15100723342),(1120,123709823869082),(1121,8781695141208057634991),(1122,1139547611231568050),(1123,1013431975909335193),(1124,14429659278),(1125,122060220350617),(1126,999883789939949622),(1127,14429667481),(1128,968384431072116872),(1129,4464548966684787441689),(1130,13872496536165609562167),(1131,28412708573288342992797710),(1132,2892123),(1133,2842939),(1134,3416379),(1135,9335151509361906786461),(1136,102814874558598),(1137,316941969976585266139268251680),(1138,86322065850502),(1139,10537361542),(1140,139103322218696),(1141,14631485535),(1142,3481903),(1143,14429937811),(1144,8781690629910171271334),(1145,14698111110),(1146,968357492902936600),(1147,38687655585709916623675414),(1148,38689426680315922522431502),(1150,34760417753075723381850126),(1151,1040432131183337622),(1152,15705268371),(1153,2892119),(1154,3416445),(1155,9187573042176412975271),(1156,1117015865104793657),(1157,213310893555784),(1158,15503990959),(1159,122057535996043),(1160,122056126701715),(1161,122058341294227),(1162,1139547611231617208),(1163,15973753047),(1164,84672462856327),(1165,842270997189091467),(1166,2892079),(1167,29319919527920163138961440),(1168,999919526350078094),(1169,842269349062525062),(1170,102814740201606),(1171,12550627462),(1172,8781708627814328426662),(1173,999895334879674507),(1174,999901933358727307),(1175,1062978718233223343),(1176,1139547611231699122),(1177,1094504467595583658),(1178,122060488753299),(1179,27506309415048039130251290),(1180,995412625906122888),(1181,1139547611231748312),(1182,16644833409),(1183,1040432130981970062),(1184,138548934582331),(1185,563001633689305117),(1186,8634085096041432768608),(1187,116560246309013),(1188,8191327264458348347539),(1189,842274297670213779),(1190,1135030266030686301),(1191,1071985917487980717),(1192,94905289007702009469853725),(1193,84672664182919),(1196,136351858475181),(1197,8486484158686758821927),(1198,3039543),(1199,118207634555014),(1200,14429642890),(1201,102816753819802),(1202,284754923200821343185275166746),(1203,16040878255),(1205,3416435),(1206,1612380482732572742),(1207,977373487780929670),(1208,8781695141208057569449),(1209,136349642858551),(1210,76473561110659443088392348),(1211,42041784876348427154792627861454028955),(1212,999920078253867195),(1213,13208332681419566800943),(1214,1071985919098314891),(1215,1071985919098216587),(1216,96718788480618998257680401),(1217,139102985822269),(1218,16644489273),(1219,1117027414004408500),(1220,1445686270402904086),(1221,1135030266030129184),(1223,1071960626908471438),(1224,1071952929991499918),(1225,13355929156955450859567),(1226,9150436340951579082800),(1227,139102986403949),(1228,122057535987847),(1229,12323460920835161276430),(1230,1135026963334570077),(1233,9664077871),(1234,11678122033),(1235,111829918476942290041921591),(1236,121510599164104),(1237,8191349782456284356758),(1238,999917328870744214),(1239,1094495120403939478),(1240,14698602643),(1241,99517681959056),(1242,134704738697416),(1243,123709622509772),(1244,851282596235452572),(1245,136904298930380),(1247,136351858401432),(1248,10067492959),(1249,123709823778911),(1250,121506236194840),(1251,123709890977992),(1252,1949791),(1253,113643749955257344492765209),(1254,833265998635532440),(1255,1121530463070650568),(1256,7896026202252887867535),(1257,1914089222441615402),(1258,1914056233065988110),(1259,1035929630799093894),(1260,69519986937908557633470598),(1261,8486326530506415587462),(1262,8486502173640662081670),(1263,17833685210871661313736710),(1264,136355885326525),(1265,1013431976446304467),(1266,116008879734918),(1267,122056126636171),(1268,119858982019126),(1269,73753441168057331587858579),(1271,1094477526070509718),(1272,134705812611288),(1273,9150598492536249622680),(1274,1094477526070542490),(1275,123709958095049),(1276,139104060383445),(1277,1753183),(1278,1139547611231781084),(1279,119311374540934),(1280,120409141239978),(1281,133605831188693),(1282,123707608735891),(1283,1139544861244612796),(1284,1121530462063894697),(1285,136905573990569),(1286,8154384215269987958920),(1287,118209782145162),(1288,1094498968359362743),(1289,14564384897),(1290,1013431976714674321),(1291,4612231017210527285304),(1292,4722803383716721393696),(1293,4722789871818260496410),(1294,8633923006042299809964),(1295,563003285842837578),(1296,3357685765020355543046),(1297,1099011915513651410),(1298,8634076146574324023500),(1299,1441220603993653277),(1300,120409141239986),(1301,7505387856700126030729720984199195),(1302,27506272503542194532073478),(1303,1013431972486389905),(1304,8523206506205483950226),(1305,134702725243050),(1306,12765709902292852490266),(1307,316941969902793790644325449754),(1308,287236849347507371761057022026),(1309,1099011914909311159),(1310,14698127502),(1311,6604614492306805293111),(1312,84672462856331),(1313,10335993871),(1314,8966176068551893532811),(1315,106390195037559124553965600),(1316,871548477747684348347361263641),(1317,4722789854223926640666),(1319,38690238350587407785787421),(1320,1878064824006098994),(1321,1040432130579177622),(1322,100616656593031),(1323,1035943925054292115),(1325,4722789853673566847002),(1326,8486502191785355919560),(1327,1950127361886519325),(1328,648596970684858415),(1329,999917878962176135),(1330,436900847076179993),(1331,1121530462130856089),(1332,73450877460088965743984778),(1333,123709958094929),(1334,1544764912113598486),(1335,1121523865061089449),(1336,9187577553475373555912),(1337,1121520017039089872),(1338,139101979648157),(1340,1067476821644869837),(1341,824256049930616982),(1342,950360688727310483),(1343,10469777441),(1344,1121529913046130869),(1345,15772475614),(1346,8781695141208057888968),(1347,73450582312183786861117594),(1348,9187514500331140169928),(1349,75264598406563314047271062),(1350,1058469622188753101),(1351,1121530463070388391),(1352,76171514204267911373553831),(1353,14020628948305098539068),(1354,7707932213048403402548177932091452),(1355,1121529911972389045),(1356,8670969634721743126733),(1358,9298276039463033012434),(1359,1949915),(1360,4908892835657731691631724427624587),(1361,69521536662591675915976904),(1362,8781713157805590659276),(1363,76473561155699288189870284),(1364,4722803383716721328160),(1365,38689094629935189986861085),(1366,123709958037712),(1367,8633918497494601515146),(1368,14899396635),(1369,14899396747),(1370,131403384799378),(1371,100953275899619970961358928),(1372,1121530463137374361),(1373,15101264077),(1374,123705394077835),(1375,1053958323832209555),(1376,21542994014),(1377,101167351906343),(1378,76473524208164645364777099),(1379,133605831123122),(1380,34760417753075723381850138),(1381,14898389007),(1382,8523418201229513908434),(1383,1139544861848600785),(1384,1139544861848600780),(1385,103366643826845),(1386,224858516987944),(1387,3210111812980367835146),(1388,12282159242),(1389,1630433372470599754),(1390,119861331779735),(1391,67103500510853794400239756),(1392,1040432681274515591),(1393,1013431975707648145),(1394,1053937981860438159),(1395,4722911470105294929952),(1397,134156726722611),(1398,299615945996093090830559313938),(1399,981886983818403975),(1400,14899396623),(1401,1139544311555645621),(1402,133603012305043),(1403,599230989282822656998403391700),(1404,999920078252826651),(1405,8191345281055680241869),(1406,8966117537150907105427),(1407,8523395679382683443335),(1408,1040453574143393927),(1409,15101264080),(1410,38690238436157450376405052),(1411,264950604278852041718247383122),(1412,576512433376919584),(1413,63145348290971402350547985950191345693),(1414,6420160574466710093873),(1415,15101296856),(1416,1139544860908806301),(1417,12618009843415447429145),(1418,8781442908837834277003),(1419,27506272508045244336586758),(1420,3357699280767241740306),(1421,4427691501835755520040),(1422,4021867635813772754988),(1423,3874275662226906251304),(1424,34760602292582301121052759),(1425,122055858200711),(1426,225331384385906642155544436742),(1427,9335174026261874442440),(1428,940909693458729988909940834361),(1429,9335169527061367455956),(1430,103366642786331),(1431,999917328870269063),(1432,14698094739),(1433,1949911),(1434,118761685926041),(1435,1139532215988322461),(1436,139103053611165),(1437,122055857233935),(1438,9335169527061367455961),(1439,1441205211099496473),(1440,57495885692215898530502626413422182474),(1441,73148535482366097423524041),(1442,9187550532427432255689),(1443,118211191816345),(1444,8966180598543021744346),(1445,1094504467595583690),(1446,1139544311555875029),(1447,1139544311555596466),(1448,1504253958830006342),(1449,8191327264457341853834),(1450,120960977551514),(1451,15973703895),(1452,8523395679932775022793),(1453,1040432131183132807),(1454,122058408681626),(1455,1071983720075436198),(1456,76473192009122789901680778),(1457,76473524199153047258488986),(1458,76473524203656097062863002),(1459,8523395679932774531207),(1460,1089975025887764626),(1461,73146911988722182323912850),(1462,8929066404872709161106),(1463,968390481809039495),(1464,8965959886421984624774),(1465,846779546028187787),(1466,8670987650769452613770),(1467,1855553418979311648),(1468,842273746773524627),(1469,8929282601297611768013),(1471,563001634427633696),(1472,15101296841),(1473,13208904638572242853935),(1474,12618036868861905264662),(1475,1562800753113382926),(1476,8929224050653896777929),(1477,1666466566462398514),(1478,1666447872617250931),(1479,27506272508045244404129810),(1480,70730351792736861997449354),(1482,1094477526137757862),(1483,65289816507438526236926088),(1484,6490997537324055928356931486810144),(1485,14698127510),(1486,139104597278893),(1487,8929061901822569136274),(1488,1089998115900416135),(1490,136905572950073),(1492,136905574121529),(1493,136903762043084),(1494,8523395679932774801543),(1496,136903761952921),(1497,9298280542513307295960),(1498,103916265373864),(1499,9335124487215729164461),(1500,11806492736649853075488),(1501,1441220604195110944),(1502,1139547610493149365),(1503,1139539913106481325),(1504,1139547609687875765),(1506,8929070911221921120426),(1507,1090000867967975594),(1508,9298280542512233455817),(1509,4722888963654916227154),(1510,38689906390266022139248722),(1511,968376736504135827),(1512,1121529912375042229),(1513,15772475607),(1514,1121523315305275561),(1515,15772475617),(1516,76171514204267913521299656),(1518,139100905865373),(1520,12618090917005437370455),(1521,4722884453457749278807),(1522,15100756118),(1524,9335174031209609765079),(1525,1035946675981140168),(1526,1094478076094898330),(1527,1121529911972421813),(1528,6494033123002691993736),(1529,5132066197314388150353245138157755),(1530,123709555400912),(1531,9187573052624927908041),(1532,15101263965),(1533,9335174031210347692209),(1534,8523413698179507732623),(1535,1139544861915447469),(1536,1121530462131069129),(1537,76473745636648624875774153),(1538,900817241917956230),(1539,76473708765686172778922184),(1540,14020088512500852293692),(1541,8265136760399987286172),(1542,36272091640008665385730100),(1543,121510599155912),(1544,63140926257734053179022696360545189960),(1545,8966117537701804040339),(1546,1121529913046376658),(1547,8966117537701803770003),(1548,1751928294405693446),(1549,1094477525197996179),(1550,1089990971155439762),(1551,1121523315305160857),(1552,1121530463137489065),(1553,122607761047606),(1555,76473708765685620539818156),(1556,12618090910408166268950),(1557,12618090910408166268998),(1558,37783396492985339107278880),(1559,8965964399367460831366),(1560,122058072866963),(1561,34760011924705551143452694),(1562,232760536037143348928926007322),(1563,1139547609419415733),(1565,1139547610023706832),(1566,1139534415682822352),(1567,1139544858761240749),(1568,1135041812513890484),(1569,8929061902373466046630),(1570,122058072858766),(1571,104575551798932480008347677),(1572,999917325112164487),(1573,846779546028163211),(1574,1058448728716075162),(1575,94018647244934),(1576,37782510941179011878223904),(1579,114852675792881974466011165),(1580,12765628835850359627802),(1581,1058448728715903115),(1582,1441220608355901472),(1583,14020966716625668972576),(1584,213308745850927),(1585,123709890822301),(1586,11806492700365566509081),(1587,222104838873135),(1588,851283146058317978),(1589,102816485294234),(1591,316941969865886788396133883930),(1592,133605831155925),(1593,8781442908838572466311),(1594,1058449279075868826),(1595,1094503917571219669),(1596,981904030141407378),(1597,1139544860908757171),(1598,122058341326990),(1599,123707608768654),(1600,1630361895557619754),(1601,2596388618048186549767876863672352),(1604,1049465169229701254),(1605,1121529913046163637),(1606,1040428282691272873),(1607,103366643761299),(1608,122058072866969),(1609,1103514961828012178),(1610,1950085030084952078),(1611,1135011021960126620),(1612,599230082440861471039386992786),(1613,98416425255046),(1614,8966135548799832473746),(1615,71939720181062681064857742),(1616,4722789847626051567654),(1617,8486502191235264069775),(1618,8486502191235264069766),(1619,1094498968963571890),(1620,1094498968963571893),(1621,73450582456316567458594962),(1622,8929066404873044705419),(1623,11437499272096421175334),(1624,1040432681274695830),(1625,71939609680754869359984774),(1626,981868288160776225),(1627,122060220252295),(1628,1049460773398061206),(1632,11142297321521979711505),(1633,136905573990457),(1634,1058469622188712090),(1635,599232499111764944048062873743),(1636,1071983720074961031),(1637,11806479189566281744401),(1638,120410684416142),(1639,139102919409821),(1640,963870386017198219),(1641,101167352037514),(1642,1089992620221554834),(1643,9003020029747459407968),(1644,84122774159498),(1645,10268893322),(1646,1139531665762648237),(1647,13651113095330943262770),(1648,9335174031210079281335),(1649,12322888963682485272590),(1650,103366643761291),(1651,1008892086827352125),(1652,15033565217),(1653,8781496958631842013354),(1654,8781496958631842013357),(1656,824256600088977543),(1657,9298276039463032791218),(1658,122056999092359),(1659,96217066496138),(1660,11745247375),(1661,122058072965267),(1662,102816283992218),(1663,8781690634858845749382),(1664,14698102934),(1665,8966189605742276296870),(1666,102816753819818),(1667,1099011912359174291),(1668,1071958427885191337),(1669,1071983716048068679),(1670,76473487157030168680571050),(1671,995415378779332754),(1673,71937949244090909535092874),(1674,9335124487216131694765),(1675,1139539913509036205),(1676,96217603424395),(1677,8781492448434943377550),(1678,15772401839),(1679,833262149740863630),(1680,1008891537675518010),(1681,8191322758107928584327),(1682,601703846640862854327546560650),(1683,118209245290631),(1684,127008492806311),(1685,1099011915781652655),(1686,9150566928848098377817),(1687,15503966383),(1688,616567590146589204267715207318),(1689,8818512056613516525702),(1690,8264979100320718872634),(1691,71939572602610340723024042),(1693,122060220375187),(1694,8302034744999134077076),(1695,73450730043779953600913542),(1696,999917326521548935),(1697,968374537145409671),(1698,8670987648018593210506),(1699,950362337122140307),(1701,9799082127),(1702,1058473471284658342),(1703,1860050425496617010),(1704,14429667478),(1705,14429905050),(1706,73146948904731627220058258),(1707,1116971880478941265),(1708,122058408681611),(1709,76170628670473785845645468),(1710,1139547611231781052),(1711,8486321992267675230262),(1712,53199082445646305766228104),(1713,3357699280217485934598),(1714,1139544861848338604),(1715,614085967227576838220386844820),(1716,1139513522210095274),(1717,6789199049178161004692),(1718,102814606057614),(1719,8670811983991209574535),(1720,1135028616763613340),(1721,9298172445126194438300),(1722,995413179554291858),(1723,6494042137350181625991),(1724,788223404620783751),(1725,1013426478418329745),(1726,123709286916241),(1728,1071953480082710663),(1729,71939314343690258917744806),(1730,1139540462124204220),(1731,1067475718978773158),(1732,589330187723269991831885406374),(1733,8781704123665549222057),(1735,9335043388333347782801),(1736,8634089657373206134988),(1737,1139547610761617589),(1738,53332488683545),(1739,2810159),(1740,1139544860908757149),(1741,9187460452737296728210),(1742,15638143161),(1743,13355929156955920621615),(1744,1094503917571219657),(1745,9187550532427431927977),(1746,255044061059643067450268180494),(1747,1121524415823773900),(1748,436900844592824345),(1749,891813343278465159),(1750,1103483076057931942),(1751,14295900304),(1752,8597218688323234226386),(1753,1071953480082833547),(1754,76473561155699287719903404),(1755,69521425955105635021537414),(1756,941344690761965702),(1757,1071984816164249742),(1758,968376736503939206),(1759,103366643802251),(1760,8634098642579275219111),(1761,6936818041062713122950),(1763,85771571437601),(1764,123709756252314),(1765,1013431976379154636),(1766,7969822201690302128264),(1768,1008925627905581208),(1769,122056059527303),(1771,130307833036971),(1772,9298276039463032750258),(1773,73146875099735434166681735),(1774,4612208486565456117789),(1776,999919524135018579),(1777,15503909039),(1778,13208386729564038815782),(1779,67103426606783359226069127),(1780,1134986279256858705),(1781,702640713217220636),(1783,119860794843274),(1784,4908922549543368172693783256186894),(1785,851281496925184150),(1786,101167351849095),(1787,122058072891539),(1788,9187577528183787217046),(1789,1094498966211616915),(1790,133602945056915),(1791,8191183131675536441498),(1792,9150657044280012767398),(1793,828762948294213779),(1794,122058140213395),(1795,122056327938187),(1796,122057536020619),(1797,1071953480082702475),(1798,123706803404945),(1799,8043428987816261165072),(1802,828762948495360138),(1803,100615448576138),(1804,122057535963281),(1805,9187523484988258820246),(1806,76473561092627450245251228),(1807,14698274955),(1808,122060488687755),(1809,15101296848),(1810,846818694760842776950768074774),(1811,1062225701984066208323351543830),(1812,10335928343),(1813,1035946125889290374),(1814,1013430877135913114),(1815,846779546229465235),(1816,76171477315281164759933111),(1818,1013431426757615773),(1819,842273747646120104),(1820,138554706436213),(1821,128658095980719),(1822,623997044472097262901458043080),(1823,1099011914909573335),(1824,8966117539351138852999),(1825,6899906535768945041547),(1826,6899906541816393212043),(1827,1094478076094898346),(1828,1094477526137757831),(1829,6899911046515666509959),(1830,8191349782456284315798),(1831,103367622207080622914215958),(1832,136903225057464),(1833,9298230999068712509610),(1834,968375087236792467),(1835,8523238036351483216022),(1836,4929066279031579845472555744329754),(1837,1040449723772100783),(1838,11437499272096421175318),(1839,136901614297260),(1840,9334894775044209442970),(1841,75264635254996223537774744),(1842,14497218655),(1843,824254950418882710),(1844,846779546028318867),(1845,1139547611231748280),(1846,589328978649876424612765646982),(1847,1071953480081825831),(1848,684626314707345437),(1849,4464548966684519170080),(1850,1504261105521393734),(1851,1071952929991475335),(1852,122056126619783),(1853,11437247068317056942099),(1854,138554371309709),(1855,5111721883152100232445456947511441),(1856,1121520016770400409),(1857,136904298659993),(1858,827014676889007141744320053262),(1859,2031745),(1860,837769598330101899),(1861,1099011913835569335),(1862,1076485117055426698),(1863,8744797145060078903469),(1865,846763051944345693),(1866,15100756110),(1868,96217603448967),(1869,8781708628364822446255),(1870,1824026575072108616),(1871,1441218407722090521),(1872,8191142584983896662162),(1873,122058408681629),(1874,98967926202513),(1875,1837537373954220104),(1876,6863017558368784269427),(1877,122057535996049),(1878,74962182506741865060286606),(1879,842259452384067718),(1880,122056328028307),(1881,8781708621766947094667),(1882,8781708649254805168267),(1884,122056327962763),(1885,8965959893568541810823),(1886,1099011914439475347),(1888,9187573052624927580329),(1889,8302034751047857315985),(1890,86321931640974),(1891,8966135553199758000274),(1892,1013431976446296209),(1893,1013430877135978650),(1894,130304208937128),(1895,8117544790661948219532),(1896,1013431976714248337),(1897,1139547611231649980),(1898,38689869402176441069002778),(1899,38689205319406831364472861),(1900,1121524415823511724),(1901,108211921663782136048042022),(1902,1121520017173250252),(1903,1121520017173250205),(1904,9335174031210683621558),(1905,110025605586145804856688682),(1906,1139544860841803964),(1907,11142099159290017587238),(1908,950361788171845811),(1909,9335174025712454320349),(1910,1139534415682797768),(1911,1089998668676251814),(1913,73451025250240728497700998),(1914,85221950218374),(1915,11585037196439035723823),(1916,8781690611767021273263),(1917,76171514204267911373545639),(1918,139104060121269),(1919,13651108587333000773682),(1920,9335174031207529119901),(1921,76473745605103084304244904),(1922,1139544311555612853),(1924,299616854461565931802300153900),(1925,886401339703391376240919511078),(1926,103916131229862),(1927,73146875104243433854066857),(1928,1121520017172832401),(1929,1121520017173348556),(1930,1139547610023706769),(1931,1013431975439179921),(1933,1360113478899417105),(1935,1135011022027235484),(1936,9298001285247925452954),(1939,1071953479478657070),(1942,981904030141407387),(1943,9187573052623585460403),(1946,8781708637711678005421),(1947,1049431081818857606),(1948,9664471121),(1949,9187550532425552830630),(1950,75264635291046463315312792),(1951,8781492448434943303822),(1952,8781474434036165427342),(1953,1139547609419391129),(1954,76473745663672971553325268),(1956,139100906021032),(1958,101717107900569),(1964,792356585258722914493660520480),(1966,1103480875222524053),(1967,9298140877039728304144),(1968,134702188167317),(1969,16912711741),(1971,6899906536868456636566),(1972,6604510890821396422682),(1973,73148535320217816925634729),(1978,6789217056979600720008),(1979,11807051200050707759136),(1982,1139514622124392616),(1983,134702188298408),(1984,9335043392731394293913),(1986,126457260597387),(1988,9335147005211651268781),(1993,1040455773703315625),(1996,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2435c82051329 0xf402d811900ce 0x62b18001101a 0x45c5d8805f0125) (w 0x16e09786c0807b 0x16a000c00110a5 0xe4444d405b825a 0x45e11a81a880cf)) (q (w 0x46616082cf0c5d 0x816415820310c9 0x2172121c0eb05e1 0x19546b2424d8a9e) (w 0x3cf434f4297834e 0xc360cd87ec8573 0x30da1adc39d10b9 0x383c6f543758622))) (q (q (w 0x6643e343cd884a 0x20fa1f9ce710fba 0x15c21fac7f3094a 0x1fa21fbc5651102) (w 0x1c43e7440f894a 0x1fb40c78802884f 0x153e09c8342831f 0x5b40b9847501a1)) (q (w 0x31c42e384d88adb 0x29a22e0ce6b122a 0x6c4f745fb8bce 0x12640128ca48c83) (w 0x285c436464785e2 0x940e9468b90e2 0x125424b8a57173e 0x1b060d28f6a8d2b)))) (q (q (q (w 0x1e52368c68b10dd 0x30fc6b246d39116 0x12641de84dc8dcf 0x193454746f1892a) (w 0x181c2348a248e23 0x1c6634f86a10cbe 0x27fa3c0cd351045 0xa6a3c5c023091e)) (q (w 0x2a44621429b81ce 0x219471c8cde8f2b 0x31c08e480590da 0x21ce10e8008903b) (w 0x20ea47dc00302a9 0x224aac7ed094a 0x61c09b89579bea 0x25a657a8e170306))) (q (q (w 0x334a4c6c0771c41 0x2c8a4cac009039e 0x3fc0c3499f81f6 0x63c50c49a19a96) (w 0x27b60a689ae937b 0x212512c62b0b65 0x1340aa4a4d809a 0x29a62258b2e94b3)) (q (w 0xe253bc1491861 0x2a3e0498099078e 0x61a548c1370305 0x293607f8183149a) (w 0x39f254dccc7030d 0xb447ae4ae9848e 0x62a5800096fb 0x23d25c9c55f1c81))))) (q (q (q (q (w 0x184c46148f581da 0x231e2ae88c69187 0x3d025d1c55719c5 0x15844c64ba78d56) (w 0x2ebe1888e1a931b 0x2a1a5e1c0b91c5d 0x15445234a878532 0x2f6e3098ef8948f)) (q (w 0x135a5efc6ab1b05 0x158c4d044d78d6a 0x2a9e2998aa69343 0x27aa5f3c2c71be5) (w 0x154c74249eb8552 0x2c163588b04984b 0x291a61cc1a31cd9 0x154426b4a478d6a))) (q (q (w 0x15462aa8c5889af 0x2f22553c653154d 0x1adc4c04bc98786 0x154e2a9879a9303) (w 0x2c123cdc6b715cd 0x15542cc454d8a9a 0x2b9e0288aa08b33 0x2016437880510b9)) (q (w 0x115c23383951721 0x7c64c4b0587ca 0x8ec0d44b91965e 0x314e0958c6e987f) (w 0x163a62ac24b0c29 0x3ce43db4c598bb6 0x328c6f38ca48f6f 0x134702895698db)))) (q (q (q (w 0x255e07f8183030e 0x2652637ca83109d 0x3ae40044c859c0a 0xcf6145833c990f) (w 0x136e2bf8aad09b5 0x2f1a556c9f3085e 0x1442814c9987c6 0x3b3c2bd4cbb830a)) (q (w 0x25343d94cbd8a6a 0x32fe42b885510b2 0x1214614839d1085 0x337e20d8ba299a7) (w 0x22279c24509e5 0x184c7004ce38546 0x128c4124cef8396 0x184474d48219042))) (q (q (w 0x20dc25487e89a23 0x352630885ee9a73 0x35fe2bf8db90249 0x311a6c1c12b0aa1) (w 0x1c6c3ab832f15d6 0x2a344db8a5c8e37 0x6947874aeb8896 0x13f622584fc9b1b)) (q (w 0x33ec05f8d290931 0x3fc0c18a4d1342 0x34945974d299742 0x18ca692c04d000a) (w 0xa9c24c85ab116a 0x242278cfb1826 0x60c0c3804d1a4a 0x289417945ab81fe)))))) (q (q (q (q (q (w 0x2d9c0e783a71b3a 0x4dc0c38009165e 0x3fc4ab8df70306 0x28965ac8396916b) (w 0x16ae4ab88b50b55 0x9a245aca031539 0x128c4294b599b12 0x20ba692c86f1076)) (q (w 0x143442548219042 0x36e61518e549b13 0x3aca6e2c20d0351 0x22043684dcf80f2) (w 0x18c423786f09bab 0x113c60982a701f2 0x377e18587ec8de3 0x37b62b284b30da2))) (q (q (w 0x1f826eacddf1ba9 0x9845194df38336 0x34ac7188dd9172a 0x3762130c2a512ce) (w 0xa94522858f150e 0xa944ec89ee950f 0x383e0a58a869a57 0x17ec4fa4e118012)) (q (w 0x1c52b80b71422 0x1ab41308d2b1c22 0xf7c30a45fb9bda 0x1fb41a88e9e9bdb) (w 0x1c94708c8711056 0x17ee2fd8e139116 0x276a6eac5651ba9 0x276a70bc2a301f2)))) (q (q (q (w 0x1ab4152826101fe 0x222fdc5fb1baa 0x17ec7094ab39566 0x3ac67c81868bf7) (w 0x275c5bc4dd59296 0x1ab24a5c0e71296 0x14140a085011bda 0x1cd450c8803108e)) (q (w 0x3ae43eb4ded949e 0x37b40ca819d1006 0x17ec4a5800910e2 0x2b54633887e9bdb) (w 0x384e50c8ea71d3a 0x65440181391921 0x1a2c17a8dd49c37 0x276a345c5fb1bda))) (q (q (w 0x34940798495171a 0x1eec4b58e3910da 0x1a2c24d85fb0aca 0x21942188bcc971b) (w 0x349468e80f3092a 0x2e3442e8e3910da 0x17ec2b2868b0936 0x9840758d2a8d17)) (q (w 0x9862fd868b0d5a 0x1a2e19881271921 0x145c28988b303f6 0x38e41a8868f0cda) (w 0x1b44182887110ba 0x1e9c40685fb1056 0x1aa4366888b0f62 0x3cc34a4b8d84c2))))) (q (q (q (q (w 0x2e3424d84a31076 0x1a2a34ac2610bf6 0x19b434688b30456 0x1b3418285170a26) (w 0x1b443d987a70f62 0x38e442e888b0d52 0x20ac438835110da 0x2e7a336c5fb04c2)) (q (w 0x2192345c2f30182 0x217443688971a3a 0x125c1cc868b0356 0x128c41d80f3092a) (w 0x17ec34a866d0936 0x3ac70c466d84c2 0xf7c0a1852a8d17 0x16f400483b1040a))) (q (q (w 0x9d4139813f1c26 0xe1c2828803108e 0x293c39a8b7f18ba 0x1c941a886171432) (w 0x20ac35486cd1116 0x1f5c4ee8c868287 0x50c0ca819d1006 0x2620a1c2d3101a)) (q (w 0x2479c807900ba 0x200c4238271027e 0x1cd45bf85050836 0x1e650c8e73149e) (w 0x4fe0ce868b0fad 0x21c4415814300f2 0x1e633682610bf6 0x8c41f681af0da9)))) (q (q (q (w 0x1914348859b0e62 0x1ec43bc86670cd2 0x222c3de854d0e4a 0x12bc255880d143e) (w 0x142c415835110ba 0x1a442e785968287 0x15343d887790cce 0x219450f888b0f7a)) (q (w 0xd4428581431a3a 0x21c442e882b108e 0x125c218844b0732 0x128c41d80f3092a) (w 0x98433680790936 0x27645bc40798bf6 0x1a5c28040f38546 0x163c02b8a3b1d8e))) (q (q (w 0x50e5228341068e 0x6be1a183691cc1 0x50a130c14b121d 0x1dc0c44143854a) (w 0x6bc1098e608a57 0x50e0038142835f 0x3a8a2e7c5f70d45 0xa6461345fb86d6)) (q (w 0xd0c1a0821d0426 0x19a667183408c8b 0x2cfa336c7c11c9d 0xd0c44583490e4a) (w 0x19b44238aa100ae 0x1c41d814310da 0x60c06b80ff0616 0xbfa0a1c0790fda))))))) (q (q (q (q (q (q (w 0x2c343eb86450692 0x34ac03c80071482 0x1a6a0a1c14301d6 0x229431c85010bc6) (w 0xc2c46988830a0a 0x178e37d838885ff 0xdac17f894b0fd9 0x2d841a38d250692)) (q (w 0x241518e170cd2 0x249c03c85650286 0x1e470d830c80f3 0x128c24a883a80f3) (w 0x268c0d041438936 0x22942838eb90fae 0x1c947398a1907de 0x22020d0c8471116))) (q (q (w 0x159416984a3119a 0x35c241883a85ff 0x14421881890e12 0x684282850109fe) (w 0x20ac40682ff1432 0xbfe03c88a70ea2 0x1bcc1c382b718cd 0x12bc1a781fd02be)) (q (w 0x68440188a50956 0x222c36f8725026e 0x2034093884707d2 0x1e417f814d1056) (w 0x686618800880f3 0x28640a481351149 0xbfe05b80bf0286 0x1e603c80090342)))) (q (q (q (w 0x200c3eb8df7190d 0x1e603c8195033a 0x13fa0d0c4450c61 0xdac33443e98a62) (w 0x4844b7811c895f 0x20ec6928b848c8b 0x624384875101ae 0x21742b28081114e)) (q (w 0x126c55b8d248cdb 0x3ce44538e730e86 0x2407a818900fe 0x19b603c85650cda) (w 0x3b5c36f808b02c1 0x1f5c1a7888b03fa 0x234c3f680eb1c32 0x200c42388a5069e))) (q (q (w 0x52c09b814d1056 0xbfc004408b824e 0x22e03c866d0116 0x1e4045813f0619) (w 0x22e040870880f3 0x4fe15384510c6d 0x373a03cc07910dd 0x11946db41618c22)) (q (w 0x3bfa17fc4590726 0xbfc652466d8872 0x9ee184827a85ff 0x2e62184c3fb07c5) (w 0x2a82345c88b0e4a 0x28043348057000e 0x19a662586688d1b 0x1c2234ac96d05e1))))) (q (q (q (q (w 0x29f234bc343009e 0xb1463d46a38182 0x1f0654380088df7 0x2972440c0bd1bf5) (w 0x66c3e2488388da 0x280c2a048b3833a 0x234e2328396919b 0xcba346c6970d19)) (q (w 0x1cb438f83871132 0x152c25f8bac8d2f 0x387238fc9fb02ee 0x29e46c2494b973a) (w 0x5dc2a5839717b2 0x25be0028b9e92db 0x25b44b7833705e5 0x110c01283a514e6))) (q (q (w 0x12545c9849709ea 0x152c4fd8101097e 0x1c7e475871f02ee 0x12fc24b801f1381) (w 0x5dc2a5871f0202 0x5dc07d8be48e3f 0x1c54331471f8e3e 0x2e4c6548e3f096e)) (q (w 0x27ec38f81770896 0x125c2218b6e8cc7 0x5dc2a589b714c6 0x9bc0f68dc48e2b) (w 0x53c384496d84da 0x140e48083173e 0x9424b496f8202 0x25bc30a89c89383)))) (q (q (q (w 0x198e2c7866313f6 0x164c2d98d9d05e1 0x2bfc5d683a70896 0x4042a58663039e) (w 0x2a3438a466393f6 0x2a6a4ecc1770896 0x25bc38a8cc5029e 0x276400281770a96)) (q (w 0x1c564fd81010cc6 0x68c1778e57055d 0x12f42e58d9d034a 0x73c5d683a71a9a) (w 0x40433189d90e2a 0x140bb854b13f6 0x145c842ef8e3e 0x1c562aa88468cc7))) (q (q (w 0x15543e742ef85de 0x25be10b83468e3f 0x32921eec3dd1c59 0x112c177854b01fe) (w 0x194c0d049d993f6 0x12dc56e8a9c8343 0x193c5384653897e 0x276407f88ea9403)) (q (w 0xa9c227863694e7 0x32942278ab294fb 0x152c1778a7311d6 0xa8c5b049d993b2) (w 0x1404290845694e7 0x2a1e0bb854b0a06 0x1c62226c0f90899 0x2cac30581a7048a)))))) (q (q (q (q (q (w 0x14942a58d910886 0xd41e7471982ee 0x2a862a58a769537 0x2a84004814d050d) (w 0x144543428785de 0x2a84004814d050e 0x60a143c9d905de 0xa1c543c0ff11e6)) (q (w 0x10ba143c2ef0a96 0x11a45ec4aa19792 0xbcc132870888d3 0xbfc0608a57017e) (w 0xa1c47580ff194a 0x996177854b13b2 0xf72143c9c302ed 0x152c54343dd829a))) (q (q (w 0x208a4ecc9fb05de 0x15544264a578aaa 0x245078afc950f 0x52c48d4a0f8b26) (w 0x34a248dcdbd054a 0x2467d88ef0396 0x152c0c18187009a 0x9944fd80ff05de)) (q (w 0x2447785aa9567 0x12fc25e804d11d2 0x2acc2bf8183030e 0x3fc17781770a96) (w 0x16ae143826513f6 0x60c0c380bf1de9 0x2ade2aa87fa9567 0x12fc4db84031679)))) (q (q (q (w 0x22586c57b15fb 0x293402681cb19f6 0x12dc6be8183030e 0x16ac17781770a96) (w 0x2aca132c26501fe 0xbbe24a82ef0a96 0xbba2d5c9a11499 0x152c475826501fe)) (q (w 0x10c46a7426593b2 0x26dc3388a8d0f4e 0xbbe0bb86a70936 0x5dc2a58afb1b21) (w 0x2cac53c87188d4f 0x273a38cc1770a96 0x53c5ae49d99c7a 0x25041b08831149b))) (q (q (w 0x1f1253cc54b0692 0x3f45914a8d8322 0x1f1c0cb87dc9567 0x1c5414a817695f7) (w 0x3862143ce65050e 0x271c4e14b2381da 0xa1e0bb828711d6 0x270e0c681970f8d)) (q (w 0x152c595c0f7182d 0x2a3654687dc96df 0x2de63eb81970fd9 0x60a5b7cb6f0011) (w 0x15544244b859936 0x20fe2ab883e8aab 0x1aa3fcc5570ff1 0x1ae04a809b047e))))) (q (q (q (q (w 0x27ea424c54b1499 0x5dc2a5857f097a 0x18e43934287850e 0x155e2ab87e2949b) (w 0x1a0450589cd0c5d 0x2e36260857a939b 0x2e460bb854b0af5 0x2e360bb854b1719)) (q (w 0x15ea4b0c96111d5 0x271c3534b99897e 0xa1c0bb88790896 0x6446ee4bcd8e2a) (w 0x149c6be88030fae 0xa1c0bb85050a42 0x3d8c09d817297cb 0x10145bc8c2d0692))) (q (q (w 0x130425b89b71afa 0x38e45f28b910936 0x206c437886d05fa 0x2f34143826502ee) (w 0x1c625e6c8710e2a 0x1a9c225844315fa 0xa1c0bb8bcd0a4a 0x21e45e446a78e2a)) (q (w 0x5dc1438525138e 0x1a9c25f857b0e33 0x27ec38a81770a96 0x11cc5118a5c8d4f) (w 0x152c6b9854908ce 0x10040bb85770d4e 0x27ea511c8eb050e 0x5dc14389c710f2)))) (q (q (q (w 0x21c471c8be4979b 0x2f3413286e510de 0x65c5264bcd8e2a 0xbec1a8871f0cfa) (w 0x288c631842b078a 0x5dc14385770a0a 0x1c7e13289e9150e 0x3a5446e8127065d)) (q (w 0x10bc16d80770e1e 0xd5c4d580d712c2 0xe5c6618ab708ce 0x2e2414989f118c6) (w 0x295c38f85551766 0x152c54388eb13d2 0x10040bb857704ca 0x18e46ee4555850e))) (q (q (w 0xf14728867d05ea 0x1c644fd470f850e 0x15564e28bcd0aaa 0xf7c4db8b9316dd) (w 0x1a9c0bb84fd07b6 0x155438a89fb0a96 0x20b453c8c2c89fb 0x1c6645e882f0fee)) (q (w 0x2024418896510e9 0x270c0fc8719103e 0x22746be8403178e 0x4ec24d84b7136e) (w 0x5dc460857b024e 0x152c38a86a7050e 0x1b9427e89fb0aaa 0xbbc2bd471984ca)))))))) (q (q (q (q (q (q (q (w 0x152c35381770dca 0x1f7c14987f10c76 0x1fcc3f087ef04ca 0x1c5427e87190aae) (w 0x152c5cc42ef8aaa 0xbbc2aa89fb02ee 0x13f60a58abc85df 0x152c43c844b14b9)) (q (w 0x22bc75e4555850e 0x6c2aa8cd10206 0x60c0c28a8313c2 0x9940bb85771092) (w 0x152c353814f050e 0x112444e8b908aef 0x53c2bb84ff0a02 0xbbc143854b0e2a))) (q (q (w 0x2da443983468aef 0x21238cc6a704ca 0x2e41a38d7d0432 0x61400d8719000e) (w 0x5dc29088490306 0x152c353814f050e 0x1c5438cc14f1182 0x15de17781770aee)) (q (w 0x35f43fc89c30e1d 0x14142908527138e 0x152387c177050e 0x17a42f283470c52) (w 0x20fc38784ff0a02 0x33144dd85550aae 0x9944e48715029e 0x5dc2bb854b1506)))) (q (q (q (w 0x2a22132c6a705de 0x12fc5e489cf08d2 0x152c541828711d6 0x99438c86a702ee) (w 0x9960bb82ef0aee 0x2d2c1d6801f117d 0x11141cb83f90806 0x152c59a822f116e)) (q (w 0x5dc26086a7050e 0x2792177c8eb01da 0xbbc2608b350cc6 0x3b40c188bf009a) (w 0x9940bb854b11d6 0x11a65c6826485df 0x13d4249801f0011 0x2cc445f8183009a))) (q (q (w 0x152c0bb84c101da 0x34a132c26508d2 0x11a608f81230592 0x996177826513f5) (w 0x5dc143854b1619 0x21e457542ef84ca 0x1a9c38a854b050e 0x152c54189fb02ee)) (q (w 0x149417742878d4e 0xa1c0bb82650e2a 0x270c546417793f6 0x1f840c687f684cb) (w 0xbbe0bb888a850f 0xf82249c6af10e1 0x6c24b43e187f6 0x1abc437454b803e))))) (q (q (q (q (w 0x206c4b983868aab 0xeb22abc55506a2 0x1c2424b85778a96 0x6742b945e981fe) (w 0x1a9e0bb885906ee 0x1f3a387c19d0fad 0x6743ea4715833a 0x1c7e0bb8b7e8e33)) (q (w 0x1eba3efcac11771 0x6343fd47af82ee 0x66c3f547e18fca 0x5dc7b48e588fdf) (w 0x101c50185488ff3 0x1c6a416cb490b1a 0x2ee439387250c72 0x1c9e0bb86b306ae))) (q (q (w 0x20fe1c883930a81 0x2142424c54b0109 0x65c3e847198e32 0x21220cbc8b30fce) (w 0x3b40c18187026e 0x1f6a424c563032e 0x1a9e42c8de90d4e 0x1c060bb81b50e01)) (q (w 0x2d242c684071199 0x108462f8c0c90eb 0x1cbc482845f083a 0x1eec2a687351552) (w 0x1fe222fc1770d52 0x3b42ab454d86a2 0x156c4d28e5b0306 0x1cbc5dc82f516fe)))) (q (q (q (w 0x155e0bb85550d52 0x14e411783a3072d 0x1b9437f80ed0a6a 0x1cbc5dc85571342) (w 0x153409581270d52 0x156c59585050aaa 0x156c465422f82ee 0x35ec2bf455796f2)) (q (w 0x49c2ad822f0aae 0x4ac40185390a6a 0x8be28285550a9a 0x139c2abc3d510c9) (w 0x155428287bb0eb2 0x23ec1d6489d82ee 0x3fc24b8d710bd2 0x60c2a588e49167))) (q (q (w 0x156c07f88b3030e 0x2a74218889c9167 0x211c117858f1406 0x214c59a830c845f) (w 0x384244ec7b50862 0x10c4429886f166a 0x1aa439788650f6a 0x14140bb85550646)) (q (w 0x1fe2117c22f108e 0x2d0245ec3570256 0x8c458e83ed07e2 0x22cc40d82fd0e62) (w 0x17dc3218b491656 0x318c348868f0762 0x156c2e6880306a2 0x1cbc28288bd045e)))))) (q (q (q (q (q (w 0x1eec48287590d52 0xc8c2aa88a70e86 0x10ac2bf43ed82ee 0x21ba215c55b07e3) (w 0x15dc0c043ed87da 0x38442b180ed092e 0x1fe4093832310a6 0xd440bb86a90e5e)) (q (w 0x20fc43a886f0aaa 0x211c117850507da 0x14e46d3867c845f 0x227422f43ed8a6a) (w 0x117e30b885310ca 0x117a2aac0770011 0x1a3c31c83ed06a2 0x22f4482880306a2))) (q (q (w 0x8bc33285050f76 0x318c43a445f82ee 0x8bc22f8bf7105a 0x29c46008ede88bf) (w 0xd4454945778ac6 0x14146b889cf0c87 0x241432185768ff3 0x14143fc81770f76)) (q (w 0x190e0bb87bb120a 0x5dc3dd89051529 0x1944465856c8ff3 0x1fe41a489cf0ac6) (w 0x13ac2a081270812 0x2cac52e843108ce 0x1eec3ac85050ac6 0x117c321883f0a8a)))) (q (q (q (w 0x8be3598177045e 0x18b222fc5630a5d 0x1244297c67d0b42 0x156c23384730c87) (w 0x8be11788468ff3 0x1a1417286131689 0x8be117887085cb 0x2aa2249c49310ed)) (q (w 0x4ac393489d82ee 0x1fb4401830b031a 0x1c9e25f84c110de 0x1fec185818d0fbd) (w 0x1414393884b0fca 0x8bc25f86b30982 0x1c9e1178e3502ee 0x3b41bb8ab10a99))) (q (q (w 0x20fc23684dd0a0a 0x1536423822f0e4e 0x5dc4298a650fd9 0x1534263849b0a0a) (w 0x2682117c22f0e4e 0x10c4597454d9bee 0x1c9e0bb84eb0012 0x8ba3efc6750c59)) (q (w 0x2002117c8710ac6 0x22ce0bb87b5188e 0x2cac24a80ff1939 0x1eec3ac88b29183) (w 0x10c442388b382ee 0x232e2bf83bb0922 0x233646383bb168d 0x14ec47485051195))))) (q (q (q (q (w 0xe9407848cb845e 0x232e74388ca81e3 0x3fc0aa8f85092d 0x29243f545e98bd2) (w 0x1ed43b3885110d2 0x28623f5c177114e 0x23ae0bb88411a5a 0x299247dc5050fd5)) (q (w 0x5dc42087e51a5a 0x1fbe3f7885092c3 0x14144b088fb0f6a 0x15543ea48fb927a) (w 0x49c21283a50302 0x214427585731672 0x229c3da87590ece 0x1f560bb85050f76))) (q (q (w 0x1c640c083a50aa9 0x1ed427581271672 0x1ff24b0c1770a0a 0x1d9c1fb88511b06) (w 0x5dc3dd88a70eb2 0x10c44594965927a 0x211c49e8965166a 0x1544095880292cb)) (q (w 0x26ae0bb87bb0eb2 0x26ac2188b350fdd 0x65442048b39166 0x24f44b288b30ff6) (w 0x2192459c8cb0a0a 0x24f44b2c5050f6a 0x14fc29e8a250862 0x2d1c65a88ea9357)))) (q (q (q (w 0x26ac4208b390746 0x14fc465893d0a0a 0x2582475c22f1166 0x5dc3dd87d50eb2) (w 0x8bc47d80ed092e 0x22cc59588cb127a 0x23ac2c788c10862 0x1f562b188470646)) (q (w 0x1cbc37288ab070d 0x200a459c1770d52 0x125421888c1988e 0x1d6446688b301fe) (w 0x14dc29983970f76 0x22ce0bb822f0a0a 0xadc05082fd15d9 0x89c0af8c47070e))) (q (q (w 0x21fc37087590e5e 0x1eec354871d1496 0x215c3fe812b069e 0x5dc30b85051166) (w 0x14ec42940a19d0e 0x286050822f02bf 0x16342038b4d0a85 0x158c05042b79692)) (q (w 0x1d6446040a1908e 0x141452e84310f76 0x1b860bb8565127a 0x211a459c3911815) (w 0x1f5415b88b30dc2 0x284370c565045e 0x2564141809c9183 0x234468e812302d2))))))) (q (q (q (q (q (q (w 0x3ce407680311342 0x229c20d876707ee 0x159449e85051552 0x1f5459c81771656) (w 0x28611788c10142 0x2820b4c1010ded 0xeec44240a18ac6 0xadc2bf88e9078a)) (q (w 0x5dc55587fc8def 0x141452e843111d2 0x1d7c6238afa9183 0x35f41c888cd114e) (w 0xeec24884310726 0x230445981770afe 0x1f5411785050dee 0x1bde117815f0142))) (q (q (w 0x35f4460c1910f9d 0x14cc29d857f0ff6 0x28474386f71082 0x6543fd46f7845e) (w 0x1b8637086f69197 0x23d424b83a50011 0x15940cd88491d72 0x1bdc3708b391656)) (q (w 0x1f5468e822f0142 0x3bac33e40a18ac6 0x169424b43a58c9a 0x17722d2c0ff0d5a) (w 0x16844ba8497058e 0x169445c89310342 0x1934505867d122a 0x22e431741a19656)))) (q (q (q (w 0x2cac0d0858f0bd2 0xc8c45989150c9a 0x68611780a1074a 0x36c4317844f0ed9) (w 0x2ce42e18cb90b1e 0x19f448a83230342 0x68611780a10c9a 0xc7435685db1df9)) (q (w 0x273a2d0c0ff066a 0x2a0c32683a51166 0x32e45a385a08b4b 0x169429f8b39077e) (w 0x19f450589150342 0x158c11780a10c9a 0x125c0108cb28143 0x183c2c683a316be))) (q (q (w 0x168625e88e88343 0x16960bb8a7f1431 0x126c28285db90a6 0x28411785a11d0e) (w 0x57e117815f0bbb 0x3a1c24d830d1431 0x14140af84bb02ee 0x8bc2ee853f0142)) (q (w 0x1776372838a82bf 0x5dc35c830d0ae1 0x1b86095871a8bd3 0x1b8237bc4bf10a5) (w 0x17a43b1880302ee 0x131c326849b0dee 0x11b44ba88470692 0x12fc282822f0c9a))))) (q (q (q (q (w 0x130c59b80a102be 0x8bc050846d02be 0x57e0bb887e8143 0x356a117c6b30925) (w 0x1b9458444938ab6 0x130e7b1822f02ee 0x23bc2d580ff16b5 0x20ac69784c3054a)) (q (w 0x16ae2a2855b0142 0x64400484fd0f89 0x2af44e144fd831a 0x13f43ee80090296) (w 0x61c03d826489fb 0x23bc2ad84fd01fa 0x20ac2a285ab09fb 0x49c39345ab8142))) (q (q (w 0x24b40c181870eb2 0x156c6ad86530f76 0x18540bb8a9d089e 0x156c2d5858f0d5a) (w 0x284415822f0a8a 0x152c49345ab8a0a 0x156c07688c90306 0x28441585ab0982)) (q (w 0x245c2a245ab8a8a 0x12dc2488a5d0b4e 0x35c42d584671406 0x297a2d5c5450ab6) (w 0x5dc40786a905fa 0x60c2278a588ca7 0x194c07f818718da 0x13046ad46538fee)))) (q (q (q (w 0x15142ad8653050e 0x2a8a143c0a11062 0x20ba329c55b08ce 0x194c11780a1050e) (w 0x35c42a285ab105a 0x27bc4e08d2a850f 0x61c75d80088dc3 0x130426180ff1c1e)) (q (w 0x15142ad88ef0926 0x16ac4168653050e 0x13f2261cd710a8a 0xa1c26184930982) (w 0x35c42d5882d0ca6 0x22d2143c8470a8a 0x22249c4910b4e 0x1fe450044c39236))) (q (q (w 0x156c6b88d5b097e 0xa1e2a28287097e 0x15163e981b50f91 0x37122d5c08100b1) (w 0x2dcc61746538542 0x1c6e2b18b228def 0x194e1a186530681 0x2aba393c1cd18e5)) (q (w 0x4044f7476d915e 0x2b7454547d5839e 0x20b609c88ce8ff3 0x15fa424c56312ad) (w 0x38d451248b58982 0x22e62ad85350a72 0x22e4218822f12c9 0x234657281849173)))))) (q (q (q (q (q (w 0x2b4c0b38367068e 0x378c35684930c56 0x124e05082871056 0x11b4475c82d09b9) (w 0x20ac45c883f0926 0x124e2b180a1050e 0x117c3f58c87032d 0x158c475822f105a)) (q (w 0x280c54e8431089e 0x20ac45c883f0926 0x117e14380a10a0a 0x318c2e183a305c9) (w 0x12fc1f68a250c4a 0xb962ad85350a72 0x6a21f6c1390b55 0x70479d449386ce))) (q (q (w 0x298c45745358c26 0x3abc37b45ab8c6e 0x184c6d146f796e6 0x240a0856c8fd7) (w 0x22e409e87a09173 0x5dc2ab84189173 0x131c5f788b891d7 0x2b345808bab0812)) (q (w 0x284143845f1056 0x22e43158ad29173 0x158c05082871056 0x1d1439783849173) (w 0x1a0c1cc82f511d6 0x268c31586270922 0x1b45728eb9068e 0xddc59581850012)))) (q (q (q (w 0x28441585c5101a 0x397c0e282ea8d07 0x158c34148f5854a 0x2475c87b68d07) (w 0x214c2b1817711de 0xd241bb86830936 0xd9c1b181a902ce 0xa1c172882b1172)) (q (w 0x378c22f85050142 0x18ac59781848d07 0x71c2da86ab155e 0x17143418003074e) (w 0x59c1b183670352 0x117c050882b1172 0x20aa341cde3050e 0x5dc47147b79d46))) (q (q (w 0x268c4298f39032e 0x2b941a388af1d72 0x20341bb882d030a 0x16ca45cc3670692) (w 0xe9c0d48b530b8a 0x59c1b388b90006 0xb944158c8b0f6e 0x16ba3dbc5630a0a)) (q (w 0x1aac244848d0fbe 0x1d9c34786a68913 0x95437e8703120a 0x171431c85b30356) (w 0x3ae40d4862d1346 0x1db4036848f15ba 0x322c1bb81850306 0x2842246c80d0912))))) (q (q (q (q (w 0x16ca247c2a50ff2 0xe9c0d485c5038e 0xd240b38367091a 0x322c3db84891d46) (w 0xb946f186831056 0xa1c050850508be 0x4e4624445f908e 0x123609c8d408913)) (q (w 0x2dc2341c6151665 0x31fc487808304c6 0x1f0c2ad86ad0272 0x117c050882b0ab6) (w 0x1acc43846a7850e 0xfb610b83ec8dfb 0xfb4381c8ef0011 0x150420483e1091a))) (q (q (w 0x20ac353858f1406 0x158c143845f0142 0x34721f6c45f0d06 0x20aa22fc3ed0ab6) (w 0xd2467540a18142 0x24ba246c38704e2 0x2faa341c40707f6 0x1a0c2a0846708da)) (q (w 0xfb422f883f10ea 0xbf433746a78142 0xd244d183848cdf 0x20b4751842b0dca) (w 0x1c946318e350ab6 0x20340bb822f1116 0x8be14386a70142 0x304c0b488e10f81)))) (q (q (q (w 0x8bc5418e3518c6 0x2841f682870ab6 0x1a9e2338882845f 0xd1c1b185e71bb1) (w 0x152c24447b78682 0x18ac2f9888d0913 0x1ab426e8a5d0f6e 0xfec3538139105a)) (q (w 0xa1c3538541080e 0xfb443a883f0142 0x3a2a117c563045e 0xd1a26ec46708e6) (w 0x214248821d0c52 0x10ac0c1801b0776 0x4e463f85771dbe 0x12fc63182e50ab6))) (q (q (w 0xfb411780a108be 0x122400442e5850e 0x113c31285f3043a 0x21fa215ca5d139e) (w 0x2475c89a5032e 0x306c1a4818301fa 0x117e0bb81390686 0x122642e81b51035)) (q (w 0x7e463e806d04ae 0x1aa4382880d08be 0xddc21584c702ee 0x297431289ce86ef) (w 0x8bc1bb82868857 0x28434183fb080e 0x20fc43a86a70a82 0x398a1bbc3ed05ca))))))))) (q (q (q (q (q (q (q (q (w 0x119c2398bef1416 0xdde2b1837688bf 0x304c08088730be5 0x27d2215c6e10856) (w 0x123c2f38e4702ce 0x20fc14386ad0856 0x150434183fb080e 0xb9443a837709ba)) (q (w 0x21ca0b3c3ed045e 0x3cd472f8e491b72 0xfec0b386ab0be2 0x28426e8541080e) (w 0xddc1f682e5045e 0x6866d081a082cf 0x211a117c1770f79 0x3a1c143c8650f6a))) (q (q (w 0x14142d08a250862 0x59c2ad85330a6e 0x27840a58dc285cb 0x39343168a630b56) (w 0xddc218828686ef 0x14dc2ad86ad0c2a 0x14142d0858f1d0e 0x5dc3cd428782ce)) (q (w 0xb9414380a086ef 0xfdc24d8b34850f 0x222c42987630b4a 0x5dc49e87b50862) (w 0x60a172c50510ca 0x15440938b65147e 0x1ed421887bb0eb2 0x21421f6c1770a0a)))) (q (q (q (w 0xb941f68801032a 0x211c2b1893d05fa 0xa1c050816710de 0x12ac39942879036) (w 0x15c403a8073014a 0x95445882dd0b76 0x2224386866f0ece 0xe2c39287290e5a)) (q (w 0xb960bb82fd036a 0x14dc69781a1072d 0x163415b8b4d0ab6 0x14dc1cb41a182ce) (w 0x217466087d687db 0xe2c392888907f7 0x23341f88973134a 0x12f44068e870ab6))) (q (q (w 0x156c68e853711d2 0x206c0b382870342 0x23a446684fc8857 0x28421581670a6e) (w 0xd6425586d48857 0x1d941c3857109ae 0x2832239c1770e52 0x125c1d680190a96)) (q (w 0x123c24d85a4891f 0x11cc36382dd01ae 0x9c44d1827504e6 0x214c17e81b505ca) (w 0x1414437880310ba 0x206c459893d07ce 0x1a9c68e8543101a 0x10ac45982870342))))) (q (q (q (q (w 0xb96246838a850f 0x214a143c563050d 0xa1c1f3c803032a 0x17ec0b342878856) (w 0xfda143c0a1050e 0xa1a1fbc1771122 0xbbc3b142878ac6 0x11ce0bb8a1a8857)) (q (w 0x2fea1d2c4bf0749 0x2b740c1448d83da 0x18b44bb89cf091f 0x284697858f169a) (w 0xa1c1d288b30c9a 0x123c4e6449182ce 0x117a247c62d12ee 0x352c04b445f88da))) (q (q (w 0x6a4735828303e6 0xfcc48f40978b3e 0x214c0bb89a30507 0x25c33e84ab8936) (w 0x1854406864d0b3e 0x141435689eb091e 0xda41b283490922 0x1024200864d12ea)) (q (w 0xe94050845f0a86 0x25d204bc167050e 0x284353845f9efa 0x22cc0b382870c9a) (w 0x190c233845e891f 0x24545058319091e 0x2841d28097098e 0x158c0b382870c9a)))) (q (q (q (w 0x59c1d28286812f 0x7dc04e84aa874b 0x117e20484010a0a 0x6d450981970e55) (w 0xa0c4d18815109e 0x2b740c3828380da 0x5dc4d1849b0c62 0xcdc1418184891f)) (q (w 0xd2440689a3091e 0x7cc04e81770936 0x1414246845f1cd6 0x10041a48d1d101a) (w 0x282c26385430812 0x25d41b283690352 0xe940d088b30d4e 0x59c32680970142))) (q (q (w 0x5b204bc563050e 0x3c408980090282 0x33ac000409d9972 0x2734154809d0d56) (w 0x375c2c782471262 0x170c7808d650dce 0x19341b58bab0cfa 0x178468281a8813b)) (q (w 0x282404e83350c06 0x193429f853b1e02 0x14ec5f9836b1672 0xa1c04b853f0a7a) (w 0x313a04bc1670142 0x16845f68e4702d2 0x29f451d89e111d2 0xf545c384e6813b)))))) (q (q (q (q (q (w 0x304c26140f182ee 0x2742c785a10faa 0x276050809702ce 0x44e5f680531c8d) (w 0x25c05087d50985 0x278408980088283 0x163c30a8a3b1a86 0x28435682a50282)) (q (w 0x169c6524141812e 0x113c0738a7d141e 0x50400280070de2 0x158c04b86ad013a) (w 0x304c0b484c2813b 0x2840b388e90b42 0x33d469540e7812e 0x150c34180ff13de))) (q (q (w 0x59c26e80e7056e 0x27604b80a1013a 0x2741b5813917d9 0x158c0b380970142) (w 0xda447a81a8813b 0x1f54004811306ca 0x39e3268e8b089e 0x24540a0cadd05d9)) (q (w 0x39c2c78f891cbe 0x193467082a51d16 0x59c04b809d0142 0x2760bb8480812f) (w 0x15c2050c1770ae9 0x5dc27640e782ee 0x5a60bb84ea82cf 0x15ca0d0c17709cd)))) (q (q (q (w 0x5dc2b7428382ee 0xade0bb8484850f 0x120a1d2c177090d 0x5dc277445f82ee) (w 0x10560bb84148903 0x104a20bc177082d 0x5dc20c441382ee 0x120e0bb89428833)) (q (w 0x247a242c1771431 0x5dc50b448782ee 0x123e0bb88a8891b 0x1aa2248c177111d) (w 0x5dc3dd44ab82ee 0x13760bb88a68987 0x28e2273c1770f7d 0x5dc52d44eb82ee))) (q (q (w 0x29e0bb80a689db 0x1ba277c1771615 0x5dc5a8406f82ee 0x3160bb80c489fb) (w 0x224a2a0c1771335 0x5dc27d456f82ee 0x11860bb846089f7 0x225a2b8c177188d)) (q (w 0x5dc5e5457382ee 0x15de0bb8da88aeb 0x1eca2d3c17711ad 0x5dc38e45ab82ee) (w 0x190e0bb8c348b77 0x1742337c1771ce5 0x5dc27b45d182ee 0x1a0e0bb8ed689ef))))) (q (q (q (q (w 0x23e2353c1771941 0x5dc6d246a982ee 0x1b9e0bb8a4a8dc3 0x3b520fec17703f9) (w 0x5dc36846f182ee 0x1c760bb8cbe8da3 0x177a394c17719a5 0x5dc36945df82ee)) (q (w 0x1cae0bb8a4e8da7 0x1e2399c1771379 0x5dc345407982ee 0x5de0bb8c828d17) (w 0xb9c004801b04dd 0xbec36447658546 0x1d4415b46c981be 0x5060a086328f37))) (q (q (w 0x2a6a319c12b0c85 0x3fc07d83af875e 0x7c00a83ce8c87 0x1ede00e81d48f67) (w 0x20e22b8c8db0ae1 0x20ca3ddc3d5184a 0x198a3dec8431746 0x1740b746638036)) (q (w 0x1f062928b888f7f 0x12b625684b10e6d 0x2032258c399082d 0x80c2d347c38c26) (w 0x36b434047df87aa 0x27fc2d947f98622 0xa0a41fc5c517aa 0x1132439c41d0a12)))) (q (q (q (w 0x76c128444d8abe 0x1c1428a41db8dda 0x10ac14342518e5e 0x47a215c6b50946) (w 0x316a28ac57b02ca 0xbbc3d846ed8296 0x100c5e346918d22 0x21fe0038b1490eb)) (q (w 0x220e02e813702dd 0x222630882191321 0x1a2a445c20309d9 0x1e444ed468b8d6e) (w 0xa8c05b83468f23 0x54405d83e4911b 0xbb40e48ce2911f 0x26440d4489185e2))) (q (q (w 0xbb2449c2171a36 0x16246404897862a 0x18ee31d89ca914f 0xbb2454c43908e5) (w 0x10e466b48b9861e 0x1ae442948cd8862 0x235e21c84808d73 0x2c1a46dc2c70d3d)) (q (w 0x3d8409048e18b0a 0x23d62ae86b891c7 0xe9247ccd970749 0x1d643a681690e42) (w 0x1ab2390c73d0e7e 0x49c0b448fb91ea 0x20ec21c8846922f 0xc6c18c81a8923f))))))) (q (q (q (q (q (q (w 0x24f66828bc4925f 0x1a1a4a1c2931055 0x133c35c46878632 0x10e443649579d0e) (w 0x25824b2c9fd12c3 0x20ec37e88471e8a 0x25de1bb87d892c3 0x106c201896501e1)) (q (w 0xe5c29b84bf1076 0x1ae44ab8e870992 0x1c43eb49658dfa 0x15f421489651337) (w 0x13241cb853711ea 0x1bf435c89571d0e 0x32c433d88c292cb 0x37c4d5c85d1036))) (q (q (w 0x1d346148be101ae 0x164c21c81a10eb6 0x12fc41d849b10da 0x1ae474384d30fda) (w 0x26f671d8f448eb7 0x23d44b2880d0eb6 0x1ae474384c9097e 0xf5426f85cd0dfa)) (q (w 0x12fc47a89bc8eb7 0x1bf435c8e870992 0x23ea4b2c4df0b9a 0x2a410448fb8c26) (w 0x1764515822b001e 0x2c842ce803f0aa6 0x21742a08585073a 0x1d3c3c488950e82)))) (q (q (q (w 0x1d2c3ac848112d6 0x23ec1ea843908be 0x2594436824b0936 0x1ae474384bf1076) (w 0x23f459d8ac88153 0x2a406b80df1356 0x23d44b2886d0b26 0x1fb425f883b0936)) (q (w 0x173435c8e8709a6 0x35f42be40a987aa 0x38dc18a8e568413 0x8ae1a1834706d2) (w 0x26541cc867b0b65 0x51c0a58937039e 0x8141158127124e 0x164c21c849b03f2))) (q (q (w 0x29ac2d3422b8c2e 0x1bf429b82091346 0x3a1c2648957072e 0x8ac03888f50d72) (w 0x37c104881b0fae 0x134c3f688f501ae 0x255c26483970a6e 0x20341ea85cd0dfa)) (q (w 0x3a1c25f883b0152 0x2ea4087422b8d72 0x18e40c6815d0b8a 0xda431088030352) (w 0xd1c1a1828b06d6 0x1d4c36c84d30fda 0x20ec22f874b12d6 0x2f04093849b097e))))) (q (q (q (q (w 0x3a1c26483970a6e 0x20ac37e86b912ae 0x20343ad81f90406 0x1d2c3ac84810152) (w 0x10e424d822b08be 0x1ae474384bf1076 0x3c6c3eb415d87aa 0x1c140ae82091346)) (q (w 0x10e4115845f0ea6 0x12fc41d849b11ea 0x3a1c26483970a6e 0x203437e86b912ae) (w 0x100c61d415d8152 0x23d437e853713fa 0x3a1c4ab84c9072e 0x574436822b8d72))) (q (q (w 0x154e7a2886c82bb 0x8243eb807111fa 0x20340ae858f10ba 0x23d426f83d50152) (w 0x14dc25f883b0936 0x255c74384c9072e 0x2a62e686fd0d72 0x2bda0aec3111329)) (q (w 0xe5c29b88f5097e 0x1ae44ab8e870992 0x8ac05488470dfa 0x8ae68e880c8153) (w 0x6ac14582eb1035 0xe0c12a862105f6 0x1d2c397870512d6 0x2a0c42e45a78ea6)))) (q (q (q (w 0x1c42d38be10cf7 0x20344d28b790fae 0x211c21c8d1d0412 0x2dec31c86790692) (w 0x27f434d86a110da 0x126c47a88650c02 0x134c3f684bf1076 0x3a1c26483970a6e)) (q (w 0x2a437e86b912ae 0x132629d857a8153 0x2a447a857b0d71 0xfc61f88eec8b4f) (w 0x10e420987610341 0x1c411546d9873a 0x8ae73a841710ca 0x1d6420b8acb02d1))) (q (q (w 0x1d2e3a7874b0e82 0x48c16481650305 0x35c06f87ed023e 0x21b448f874b074a) (w 0x3a1c1e383c51276 0x149442388e90a0a 0x2a435c883b0b4e 0x21b20b2c8f50dfa)) (q (w 0x10c448f874b918a 0x1d3416d83a50516 0x8ac3a2873f0e2e 0x231c3f682fb01be) (w 0x211c4748e8702ca 0x1f5c41d85a70a4a 0x1bf405486b907e2 0x1c43e1416591ea)))))) (q (q (q (q (q (w 0x21942c980f10b5e 0x1d16069811e81e3 0x21b448f8a8301e1 0xe7442e85c31276) (w 0x3a1c40d81650732 0x149442388e90a0a 0xfc43eb883b0b4e 0x23d437e80a90d72)) (q (w 0x164c4b080f082cb 0x21742e18a831276 0x2a447a8399073a 0x14cc47485051d0e) (w 0x1ae42d38525108e 0x2882078c83b0dfa 0x127c052874f81ba 0x1fb431081a1074a))) (q (q (w 0xc5c31c891f1856 0x24ec342867d10da 0x23a41d885050152 0x1ae42d38525108e) (w 0x1886743883b0dfa 0xe9424f81290e9d 0x247c61586d902d2 0x211c47483b10a0a)) (q (w 0x169c29d88030a4a 0x154c41d86fd0d72 0x21743f685970b06 0x16e41e285c3118e) (w 0x25ac3a687790c42 0x8ac39e873f0eb2 0x23a4743816501e2 0x169c29288470a66)))) (q (q (q (w 0x2a435c83f10fae 0x20aa078c8f50dfa 0xd3c40d81f91c8e 0xe0c1fd82530692) (w 0x1dfc038872f0e0a 0x34742cb880d134a 0x170c2c1858f10ba 0x24ec17a8f450b72)) (q (w 0x14944748e87122a 0xfc43eb81910a66 0x14ec40188f50152 0x4a637e86b90b4e) (w 0xe0c0d4834917fd 0x1cbc17a8311134a 0x21943bf86811a3a 0x1ddc58385970c72))) (q (q (w 0x64429288470a0a 0x23d405483f10fae 0x171c2dc853b1006 0x1bf42d388e91d0e) (w 0x127c59241658d72 0x150461583a5036e 0x1c143a1875104aa 0x10620dbc77f0efa)) (q (w 0x32641e880510e42 0x14dc28288f50be6 0x1ae42d38525108e 0x19dc621422b8dfa) (w 0x180c11588bb042a 0x166c0d587f90352 0x20344d28071036e 0x5942c288651a3a))))) (q (q (q (q (w 0x1f5c29288470762 0x21b447a80a907e2 0x171c2dc859110ba 0x1bf42d388e91d0e) (w 0x1b2440d41658d72 0x219468e8165101a 0x141447a85b911c2 0x1ae42d38525108e)) (q (w 0x59642e886d0dfa 0x6a410a87b31bcd 0xc54321822b075e 0xfc441d853b1d0e) (w 0x106c46388f50152 0x21b448f88e901e2 0x1bf435c85a70a4a 0x23e41fd41b78b22))) (q (q (w 0x1c40db881b01be 0x1f5c68e880d134a 0x196434288f507e2 0x247c0b2867d0d26) (w 0x1fb4094852510da 0x23a4078841b118e 0x2a4743883b0d72 0x13aa0dbc6fd0b4e)) (q (w 0x6dc43283d50b0a 0x21740b2867d0c72 0x211c2828e870152 0x106c46387ed1076) (w 0x21b448f88e901e2 0x1ae42d385250252 0x1c440641658dfa 0x206c3a088c30832)))) (q (q (q (w 0x30cc0d080df0eba 0x2a0c432859307aa 0x21b448f81650b86 0x211c2828e870252) (w 0xfc43eb883b0a4a 0x231c3f688f50152 0x169c47480f10836 0xd2094c6b90dfa)) (q (w 0xf3c77781f3002e 0x21742e1893b0d0a 0x231c0948399073a 0x23d41f880f10836) (w 0x169c4748e870152 0xd641d86b90dfa 0xd404b8b891875 0x1ae42d388e90a4a))) (q (q (w 0xd637e88f51d0e 0x1aea054cdb10cf9 0x2f40c440f1807e 0x1c002808513b6) (w 0xbbc5bb412981ea 0x6be0a581ae82cb 0xe920dbc43902d1 0x3ec5cf422b8872)) (q (w 0x34143404253800a 0xebe2ae83f08707 0xf3e18a81bd17bd 0x16c21f8c5111179) (w 0x1aac7008bfd1b76 0x13ae3a883a487f7 0x130a2d3c7bb0829 0xb0431845c794a2)))))))) (q (q (q (q (q (q (q (w 0xd40af4621859e 0x19de3a084e68c87 0x28ba21fc43f0955 0x157475146938aba) (w 0x1b264e984e68d73 0x39a36ccdaf15bd 0xb2c18f46fd8a16 0xd9c36e47218cf2)) (q (w 0x23e04786ee8e7b 0xf0e1c983c30e89 0x2aba377c78909cd 0x13e422a473f8516) (w 0xd0431b8ac7017e 0x227cc2a10232 0x90468847458aba 0x1edc134474f848a))) (q (q (w 0xd24321475b84d6 0x1d865d889148ebb 0x23a23bbc0c10559 0xb923beced11e2e) (w 0xbba3bfc2190c22 0x14340b347b3806a 0x69c32c8d648f6f 0x1fe603f817e8f77)) (q (w 0xeca45ec1e1163d 0xc0424843b385aa 0x194c6ba86309187 0x231668381a50542) (w 0x1152364c3d50d91 0x238623384f5017e 0x23d619f82190b1d 0x12aa47cc50b1139)))) (q (q (q (w 0x10e43d248fb806a 0x1cda3d2c8131032 0x1ce247ec49d0942 0x240c61447398cee) (w 0x2272481c4a50142 0x1eda48fc6b10a36 0x26440ea47b78256 0xd3c321493784de)) (q (w 0xe743cd84dc92af 0x258664088128f37 0x2dd2348c3510d21 0x249c33449658b1a) (w 0x26ae0de8f490392 0x38dc0d482c705d9 0x72449349bd837a 0xa2c77d88049383))) (q (q (w 0x1cbc1c382f505da 0xd2411784ab0f32 0x64470687d6900b 0x3524402880307ce) (w 0xd44e089f50b22 0x26f4122823706ce 0x19a2402c9ab0396 0x72449388050392)) (q (w 0x6a2402c2f10cd3 0x9a468489ab847a 0x1aac49649bd858e 0x201410b8669137a) (w 0x20c4b649bd9b7e 0x2440282990cd2 0xa8c55a89bd0546 0x25ba334c66905e6))))) (q (q (q (q (w 0x3d407d8009124e 0x19a417188058cd2 0x25bc3558dfe92df 0x201419b866905ce) (w 0x9bc0408764937b 0x19a440282e7137a 0x1d946728e148ecb 0x1d964b78669111a)) (q (w 0x19a43b2821715b1 0x1de424d861c8cd3 0xe742c2822f0f36 0x21ac28888008c3b) (w 0x1bbe37785d88ecb 0x2016376821d16d5 0x13b24b7c0350985 0x2afc1f244ed8526))) (q (q (w 0x15f24dec00702a2 0xdac2a749c18a76 0x79c17081d08a9f 0xf2c4d449c3803a) (w 0x301a4d4c11d0242 0x17ea4e2c4cb09a2 0x63442087fb0aba 0xdac56949c9996a)) (q (w 0x273e10e8ce4939b 0x117a4a2c945109d 0x8bc3a684851bc2 0x8ae1ce822a93a7) (w 0x3372025c3ff0095 0x21d21ffc53706d2 0x3ec67143f987f2 0x1e6c42f845e90eb)))) (q (q (q (w 0x25e62b0897890bf 0x214a4f2c03509b9 0x217c41d49e992aa 0x27a401a89e50ea2) (w 0xc06b86ab19fe 0x217e2c980eb01fe 0x176e4a680350bb5 0x6a41098e4313d2)) (q (w 0x1ab430a883f035e 0x164c07580ff0006 0xa64173887510be 0xa9442f890f054a) (w 0x217e43a814b05ce 0x21924f8c7510e51 0xb8c42e80350c3a 0x1876152886d01ae))) (q (q (w 0x2de40afc9a502bd 0xd0c1a489fb806a 0x20fc30981a90426 0x164c001861d19fe) (w 0x3ac42f814b157a 0xa64173887501fe 0x187607f883b054a 0x1d4455e89e91851)) (q (w 0x211c41d89e513f6 0x273c1a4814b10da 0x35c152861d0e46 0x21d407580ff05ce) (w 0x158457381848c3b 0xa9407f814b0c3a 0xe2230ec8750546 0x3ce4429483f9ec6)))))) (q (q (q (q (q (w 0x1f1e1b087c690bf 0x215442088a91069 0x215610c8d48906b 0x21d63558b57012d) (w 0x280c31684f10edd 0x27ee14e88b889e3 0x28060f389630351 0xa74328814117a1)) (q (w 0x37c15b41418622 0x2332504c4a51407 0x187417848cd8516 0x9401189ee941f) (w 0x190600e8640804b 0x284e44682371785 0x28064fa82371401 0x284250bcbc30011))) (q (q (w 0x223405d8a131d1a 0x28045f6488d800e 0x280615282ed05e6 0x22044b385a91a55) (w 0x1444682f31402 0x69c686488d854a 0x182e6eb860b1427 0x3b9250cc15114e5)) (q (w 0x39a32bc3930cae 0x283c1754a1b8946 0x28660038a18941f 0x3bc0e1831305d1) (w 0x70c18a8a0e9447 0x11bc57e8af6944b 0x22237c57b187a 0x158453b4a2b931a)))) (q (q (q (w 0x28e6326862c945f 0x2a9a278c87509e1 0x1ac42ef4875872a 0xa6e187829a8bbf) (w 0x11321eec52307b9 0x1acc5dc444d800a 0x1c9e30987268a47 0x1bf251fc5591879)) (q (w 0x44c50b46fd8d62 0x25c63098970942f 0x246a079c00501e5 0x1abc31d491b8006) (w 0x1abe003888e8c77 0x9ea447c00714e5 0x1d3c42a427b8d6e 0x1d3e00289dc8d6f))) (q (q (w 0x372a104c55d0411 0xf1c1e148558ab6 0x271626989c48787 0x1caa304c60b0c11) (w 0x52c346460b8d62 0x1cae0a588928d1b 0x20fa402c0071009 0x4144e4483f806a)) (q (w 0x169601a85a49127 0x29ba1c4c0350711 0xc5417885b30f16 0x9aa3c5c5c5038a) (w 0x13224e4c2190c22 0x15744e049dd8aba 0x1a4635986909493 0x1a32359c3111e05))))) (q (q (q (q (w 0x204395468d8ac2 0x1b4633286d08e57 0x99a525c5c50b1d 0x3572133c083037e) (w 0x3d241cb869f080e 0x293632685c50b86 0x22527cf490d3d 0x26bc24c8149074e)) (q (w 0x27b6225855f13da 0x1ff21aac3550bf1 0x169c3de45f98256 0x15b6022856c8b4f) (w 0x12040d081271d25 0x21041f887fc8f7b 0x169a528c859104a 0x15bc4124a578cee))) (q (q (w 0x296e252873494b3 0x12941fa850b0fc9 0xfd623c80a10506 0x14ba52fcdf31049) (w 0x3a246ec452f8c9e 0x84435b8d1712ca 0x25962c681a919de 0x2a92531c43102d1)) (q (w 0x394c1354a658c1a 0xac40b8497f92fe 0xac61b586f682e3 0x1bde4b881f11919) (w 0x1aac0d482110eb5 0x1aac4bf8b7492e3 0x29ae0f28a7a92ff 0x3b4c4fe82450351)))) (q (q (q (w 0x3b4c12289fc94df 0x29ce17e852294e3 0x1aac00b801504d9 0x1fdc1b08830802f) (w 0x19546cc49419282 0x29e61bb887694ef 0x140a53dc39d0139 0x17d2280c50119aa)) (q (w 0x1f4253fc5ed187e 0x2a1e6e387fd0322 0x2a263288a8100a9 0x9e0748083004d) (w 0x195437d88d30c61 0x1b8442e46fb8352 0x2842108ea691a7 0x89c1054a8b81ce))) (q (q (w 0x82e197832d0082 0x391a085c3b50215 0x34aa113c1130442 0x35c2474a8d9c92) (w 0x1f40148bf09527 0x21544db8ec280fb 0x27dc4da4a9595c6 0x166a264c53b0992)) (q (w 0x1b843e9459b9586 0xd40b246e18f92 0x26d601a87b48f93 0x105254dc75912dd) (w 0x13a419f4a9d87aa 0x13a61b282a1052e 0x2a8e09182c9023d 0x282a552c5c311d1))))))) (q (q (q (q (w 0x80c3734aa78c9a 0x1dec4c189a69553 0x1f923bdc96b11ba 0x1b24432498385f6) (w 0x26141c34aab908e 0xffc7894ab5806a 0x19b442e4ab78aba 0x20ec436884710ca)) (q (w 0x197c1d78dae9583 0x2e7455b89870af2 0x32622bcc55d034e 0xffc3018215139e) (w 0x197e2bc852506d2 0x197c35686690c29 0x26dc5a146158aba 0x22a459685c6930f))) (q (q (w 0xd428283690872 0x2ade41d85790c72 0xd441c87af0aa1 0x22ec1a181271152) (w 0x197c2828369156e 0x211c4368579006a 0x23a232fc5790a4a 0x157430a865f130e)) (q (w 0xffe2bc852507fe 0x19044df80ef117d 0x8ec0048d5d1c92 0x1ab47238113111a) (w 0xffe2ae836907fe 0x236a2bcc31715c1 0x1df442b46158596 0x6440ca87f10fb2)))) (q (q (q (w 0xd3c373465f831a 0x1d1464847af8256 0x215c0ce87d88fe3 0x5fc2ae807f1073) (w 0x158c69f48db8306 0xf342b74987800a 0x399c7b343cd890a 0x2b0e18587dc956f)) (q (w 0xbe46308ee70d7d 0x1cc3804ac985ee 0x38473d4acb8402 0x24545538bb4959b) (w 0x16344404add9da6 0x36845a98b5e95c3 0x183c2c685630746 0x1c9416a873095cf))) (w 0x80c17784f70d4e 0x6543f34aeb86a2 0x6343fe4aed8fba 0x576caed0336))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(6,12619077197077225750535),(9,130868802688602808906743815),(11,1004399485672038535),(18,1094484123408851079),(19,7305698874393506152583),(26,129),(30,616559730283776518244101374091),(37,111611974221965),(42,9187577560622870315190),(45,1824007880823758854),(51,9150679564477508722886),(52,66498447057536491931697290),(53,62871669594184056575180936),(55,1504258905759424519),(60,74961887318280646809354337),(62,53199193202678539496857735),(69,968374536943911051),(71,65591937160266257146192015),(75,133605495619799),(78,1540279456911474758),(80,12987084341976047943712),(83,846853145309220565352855535686),(84,75264635318068610969821394),(86,34457448261756137867935784),(98,874024356756316928273247633437),(102,16911933499),(115,12987084341976316444704),(120,1751915099662180358),(121,8486344547653704138899),(133,47189460052425859396275059923991371802),(137,1094478076094898315),(139,98967926169768),(140,133605830926517),(148,8486502173640662081680),(152,86321730297995),(159,1094498968963309715),(160,9187573047676252905653),(161,8191300207120281772121),(162,8191345281055680061597),(174,9187518980838741131402),(175,783705508590092320),(176,1058442681200550027),(178,70372502667296),(179,1558296054712582170),(180,1558296054712647706),(184,76170444040882567483965588),(187,316941969902793790644325793824),(199,85772108308513),(203,123155504037921),(208,1558296054712647754),(215,1139513522344231051),(216,13208413748962376736809),(219,12765664863547799822362),(233,599232499111764944048062873734),(237,6125540257300004097690147737665578),(238,108816532174561988473061446),(254,53330273763357),(258,128655343083563),(260,123709823811729),(261,6368939076971017257972522568499240),(271,1396207703839670327),(275,73450877464594764998754476),(277,12618090917005437362198),(279,3440768),(289,101167352037529),(292,111829881506892948957519927),(294,12323460922484428496913),(296,1072111387911986396603986739214),(297,1089973376687325319),(304,122058341474443),(306,85772108693537),(307,792729753094529159),(317,1441218403963764753),(318,1918682085339255078928),(321,12987084341976316379168),(322,11879694480),(323,12987084341976316444752),(330,1013431426891849943),(331,1139544312092524725),(333,100617461899411),(335,846779546430816403),(344,9335146978822566682758),(347,1540279456911376406),(348,626472924513693461712236642456),(370,792353563128780953340575416352),(375,3383424),(383,599232500440088165882096926854),(388,121510666264714),(390,10201341985),(410,9335174031210683580598),(414,846779545692618803),(425,11585118260682304167978),(426,114852675792886373519155245),(429,15435751495),(442,1139547609419407541),(443,66524144861216),(449,9187577545776241746090),(452,175925887369248),(455,186372858675272),(464,4243161010154053894150),(466,1540278906820018198),(471,139103322177681),(473,7302553858654304744000000899833896),(481,63173790476715710720688274),(486,65892213201737008997400608),(487,9187482952041386860713),(494,123709756645515),(496,128657693294795),(498,8634076146023963771018),(499,15033663521),(500,9335052420824926757018),(501,1630361895557636173),(502,1139534415615656136),(504,8965694149300729634845),(505,702645114417979425),(506,7140032168157253376597763792961568),(507,9150269678078552408096),(508,1090000316467355818),(509,74961924229805188339589286),(511,1139534413333717165),(519,8486186877131357364311),(521,183623811153990),(522,183623811153934),(523,183623811121166),(524,183623408467982),(531,981863889644150799),(533,544988887400505424),(539,8597223194669492920470),(543,70372771168288),(544,15906463915),(550,1035948325248360595),(559,1540279456911474710),(560,563003285641232413),(564,65289816381322892860866696),(567,76473598085216232762212571),(569,576511335945879578),(576,1558295504352788506),(577,68722698223645),(578,576514084792107040),(579,3579082729847909646368),(580,126456051392551),(582,563016481593032760),(583,576491542320398358),(584,576527280542253112),(585,851283145991192733),(597,3539072),(598,1837521980254421017),(599,76471457997153916479946886),(600,183631797157902),(601,1117015867252736089),(605,119311441690777),(609,3408000),(612,9335156006915696853149),(619,1585333595798208585),(621,74961702850856957110714520),(622,3506304),(627,3473536),(628,76473561196227836142641333),(629,1932092074401251350),(630,4722884429266077171738),(631,7708172398800220013494626989596701),(632,1099011914909606109),(633,76171108353383043224281258),(635,4722848401019082522671),(636,8966135555948537143477),(637,68723436568618),(638,183624683593798),(640,73148203427459771806204050),(650,557140121031213908621675118728),(652,8634098644228005576842),(657,1441220604195176480),(660,139103053766856),(661,999883789739106443),(663,75264598429080764441837767),(666,1121523314097250473),(672,1504328725218017294),(674,8486322008206566809616),(675,8966117539351138853014),(677,999917878961627271),(678,999917327058444433),(679,139100771664029),(680,1558304301117038618),(681,76473745587107379573063794),(682,80274080784518),(683,15704219723),(694,465519862226156918735029526667),(695,576514084523606048),(696,11621863147636018077725),(697,4722884455657577693222),(698,576524531696156754),(699,53330005327897),(700,1121523313090437255),(716,104576326562183575138156550),(717,108205650081569638412247110),(720,1139534415615697111),(722,85768417280088),(723,100953940049995807582715918),(725,563016481593065532),(733,576493741612089370),(734,6368958884011645846577117779017768),(736,5132066197314019215469570044534936),(739,576524531696025650),(743,1139544860908814445),(744,63145347830456800377835441619514777626),(745,1121529912375025817),(749,1135030266030686296),(750,96723215973969597569564704),(751,12987070831177165439005),(753,38687840053155602192711712),(756,1585350638228439128),(757,8670992143371883397274),(764,8264843959346414444571),(765,139103120613533),(766,4021867631414115401768),(770,8781708637711677890730),(772,8929291613443661979830),(773,563003285641101341),(778,139102986379445),(782,1121499123834839191),(784,133604757184693),(793,27808651491857247890653213),(797,113643639274792352479641625),(800,1094477526070321287),(801,4026925088),(802,55616786497414924738887814),(803,69521425950599285541626006),(804,62476312257366017395436919340032163912),(805,921139219441970303187357696050),(809,8965964399368870363290),(811,1139547609620979900),(814,9335169527061367193780),(815,9335169516058465017885),(817,8929224050653896237191),(820,12550856879),(822,111829881547431942942285874),(823,544988887132012576),(827,2744448),(829,15772401766),(833,4722803382066648186909),(835,9187577554574280925337),(837,9335043359741414146080),(838,73148092607368896418242694),(840,68726725247035),(841,123705595469969),(842,108205650081569638345097286),(843,1059731987519132600452870570010),(844,120409074057386),(849,116010826260627),(851,576487143736950822),(852,4722830383871055749134),(855,8634076146022420242579),(857,9335174024060367970472),(859,1058470169796796589),(860,123707676123293),(861,213856219643910),(862,13651153631026661179442),(863,213308745809960),(864,8929264565456276480169),(865,224851335921670),(866,224853617901608),(867,3449143),(868,576520133112717354),(869,122058341326998),(870,3547451),(871,13688047119174080364604),(872,1135040155125219384),(873,576527279736946744),(874,3099395317540793450536),(876,549711876074233819284506804364),(877,3186971),(878,851283145454321821),(880,4665404862538723675837768451358734),(881,3514653),(882,136351656902713),(883,576493741612023834),(884,220455571390504),(885,3187043),(886,129205167079563),(887,576519582752784426),(888,4722884429816101527578),(889,222656742391880),(890,3350823),(891,1040455770481967273),(892,122057535963271),(893,626471110239488793536271581352),(894,12987070831177367224352),(895,1116992773615460380),(896,4722830383870988599310),(897,118210050474118),(898,3547439),(899,1139547610359202005),(900,118209782169742),(901,9298276025712023183453),(902,3383607),(903,9664471073),(904,9335174031210347692199),(905,138554371711148),(906,981863890114265121),(907,3547447),(908,1053965467771551777),(909,118209245290641),(910,623996742129880823407181561916),(911,68723436552224),(912,1103501218134016168),(913,129204361674891),(915,1040428282691068039),(916,103371644061172647422779414),(917,1071959527732404363),(919,3547457),(920,1441220604195176496),(921,5756068768515994910808),(922,563003285842886688),(923,224306009833544),(924,4722848424660730306640),(925,3383631),(926,103916399558813),(927,8633918495294235951155),(928,3481935),(929,3514703),(930,14966702233),(931,1121530461929537689),(932,3383639),(933,1139547609016713330),(934,3449175),(935,1035949972368244883),(936,3514711),(939,3383643),(940,3416411),(941,71939572589096243238879400),(942,12683968544),(943,3514715),(944,9335174031208602861721),(946,9298212941231439978587),(947,3514721),(948,11585118278274758623261),(950,73450877460084016599351430),(951,9003105606939157643476),(954,3383655),(955,1089987120515678387),(956,3449191),(957,8458391268877788209022059355234330),(958,1139534415682281617),(959,96722736381154323641860128),(960,8265123232005697019962),(963,3416427),(964,3481963),(965,1121523315976364201),(968,8486326530506415587471),(969,139104060407989),(970,623997044361362731071933178036),(971,828755250638954631),(972,3449203),(973,576517383058546710),(976,1094478076094660755),(978,856725237389530740534217719834),(980,3449209),(981,71939720181062681064751242),(982,11806492700365767835677),(983,576510784042254365),(985,413),(986,576519582350270546),(987,12765583798203610259485),(988,3383667),(989,1139547610627408053),(990,104579020079579251822182474),(991,8117274542246028517515),(992,626470808192523857961066045641),(993,16040910894),(995,702640715096104976),(996,3758489632),(1002,8966158069546815512711),(1007,32342123342433154566053902),(1008,981870490875019297),(1013,1121523315976298665),(1015,1053965468308422689),(1016,100616992145561),(1020,96217603424401),(1026,8929282580404407320715),(1029,71939757254709658328088714),(1032,9150593984536427307062),(1038,6789108968389319221384),(1040,9150593984536695742522),(1046,118210050629785),(1050,599230686903766729117768843290),(1052,1117015862554853409),(1055,1441290429693034528),(1060,14429913271),(1066,123709488234700),(1071,15033565265),(1075,13208337187767973240879),(1081,12987084341976249245728),(1082,1139544312092827861),(1084,1094495120404390089),(1085,16643465271),(1086,1044962120432017583),(1087,1071953480082743435),(1088,133605830647955),(1089,990878239617589387),(1090,1094503917638443206),(1091,8781690611216795689130),(1092,1058448728514699406),(1093,4722848400468722704410),(1094,1094506113641406611),(1095,76473192009125538680750227),(1096,6899911046515867697290),(1097,9335034388826177151001),(1098,3481959),(1099,1121496924475957398),(1100,100615380738099),(1101,9150679564477508681926),(1102,576514084792041504),(1103,1058448728514674830),(1104,11142297321521979711530),(1105,828762948495417479),(1106,119857237205085),(1107,109420847483397314911625258),(1108,4722884447410435317786),(1109,10469482555),(1110,11142315338119512449038),(1111,1094477525801844870),(1112,1396182408629731366),(1113,1008927827197239452),(1114,1013431976379154585),(1115,999917328803635350),(1116,824258249557745814),(1117,139104596893867),(1118,3874275662226906292268),(1119,15100723342),(1120,981863889644036125),(1121,4722911482202137485337),(1122,604188189569231917139658973359),(1123,123709018415257),(1124,14429659278),(1125,981870487184031777),(1126,73752739570232999381983283),(1127,14429667481),(1128,8634076121282402148506),(1129,69516444721628212988600334),(1130,13872496536165609562167),(1131,12765664862997775466522),(1132,2892123),(1133,9150373275167190089761),(1134,3416379),(1135,9335151509361906786461),(1136,121510397894811),(1137,74054676273596627674144918),(1138,86322065850502),(1139,10537361542),(1140,139103322218696),(1141,1504330924509675534),(1142,3481903),(1143,14429937811),(1144,8781690629910171271334),(1145,14698111110),(1146,8486524694388450672815),(1147,38687655585709916623675414),(1148,4722929486155488034848),(1149,432),(1150,1837521980254511180),(1151,1040432131183337622),(1152,15705268371),(1153,2596433184796258276661797782233110),(1154,3416445),(1155,9187573042176412975271),(1156,1117015865104793657),(1157,213310893555784),(1158,15503990959),(1159,122057535996043),(1160,122056126701715),(1161,122058341294227),(1162,1139547611231617208),(1163,1558330689396105298),(1164,84672462856327),(1165,1094492919501873291),(1166,2892079),(1167,563003285104230429),(1168,999919526350078094),(1169,842269349062525062),(1170,102814740201606),(1171,12550627462),(1172,8781708627814328426662),(1173,999895334879674507),(1174,999901933358727307),(1175,136901614207129),(1176,1139547611231699122),(1177,1094504467595583658),(1178,122060488753299),(1179,71939572589095693147291782),(1180,995412625906122888),(1181,1139547611231748312),(1182,8929070911222122463402),(1183,1040432130981970062),(1184,138550948626493),(1185,102262299353139),(1186,8634112177563386011744),(1187,116560246309013),(1188,8191327264458348347539),(1189,9335151500564874297500),(1190,1135030266030686301),(1191,1071985917487980717),(1192,94905289007702009469853725),(1193,84672664182919),(1194,117657945514073),(1195,32438814507037),(1196,136351858475181),(1197,8486484158686758821927),(1198,3039543),(1199,118207634555014),(1200,109415830275254040306040874),(1201,102816753819802),(1202,5030639291597622262496612872216744),(1203,16040878255),(1204,8966117520107470299274),(1205,3416435),(1206,71937986182618902122774670),(1207,416),(1208,581901339926824181354634535080),(1209,136349642858551),(1210,76473561110659443088392348),(1211,9150233609146070204432),(1212,120960977617083),(1213,13208332681419566800943),(1214,1071985919098314891),(1215,76170997623372407459143850),(1216,11806461172968749006865),(1217,981868287690743863),(1218,16644489273),(1219,1094501167717859475),(1220,1445686270402904086),(1221,1135030266030129184),(1222,14698029195),(1223,1071960626908471438),(1224,1071952929991499918),(1225,13355929156955450859567),(1226,1040432681274458250),(1227,139102986403949),(1228,122057535987847),(1229,9664061455),(1230,1135026963334570077),(1231,122058072793223),(1232,118209782104209),(1233,9664077871),(1234,11678122033),(1235,111829918476942290041921591),(1236,8154379716068944035988),(1237,103915929870504),(1238,999917328870744214),(1239,1094495120403939478),(1240,14698602643),(1241,99517681959056),(1242,58830046847058),(1243,123709622509772),(1244,851282596235452572),(1245,136904298930380),(1246,8634076146022420430995),(1247,136351858401432),(1248,1139534415682732189),(1249,833264349032538255),(1250,9335142501614574313625),(1251,123709890977992),(1252,1058448728581857422),(1253,113643749955257344492765209),(1254,139100771729565),(1255,129205234262155),(1256,7896026202252887867535),(1257,4503237196296244689220336678600726),(1258,1914056233065988110),(1259,1035929630799093894),(1260,76171514204267913856876744),(1261,8486326530506415587462),(1262,139103322177693),(1263,17833685210871661313736710),(1264,136355885326525),(1265,1013431976446304467),(1266,428),(1267,122056126636171),(1268,123159664853081),(1269,9003105611335123452051),(1270,1094501717742641302),(1271,1094477526070509718),(1272,129665780637790831972638742),(1273,9150598492536249622680),(1274,1094477526070542490),(1275,123709958095049),(1276,139104060383445),(1277,1094475326912929942),(1278,1139547611231781084),(1279,119311374540934),(1280,1094477526070411414),(1281,12617969311017995788313),(1282,123707608735891),(1283,1139544861244612796),(1284,12618009843414642122777),(1285,136905573990569),(1286,8154384215269987958920),(1287,1121499123901980838),(1288,1094498968359362743),(1289,9335142475223409205418),(1290,1013431976714674321),(1291,8965964399369407094918),(1292,76473192153242926384005267),(1293,106390195037559124419862560),(1294,8633923006042299809964),(1295,563003285842837578),(1296,3357685765020355543046),(1297,824256599686324359),(1298,1121499123834757255),(1299,1441220603993653277),(1300,120409141239986),(1301,120406322323590),(1302,27506272503542194532073478),(1303,14698340499),(1304,8523206506205483950226),(1305,134702725243050),(1306,12765709902292852490266),(1307,316941969902793790644325449754),(1308,1139547611231699154),(1309,1099011914909311159),(1310,14698127502),(1311,139103322202320),(1312,84672462856331),(1313,10335993871),(1314,8966176068551893532811),(1315,1585333595798052896),(1316,139103322112157),(1317,1121524965713928361),(1318,76473745663676820716421307),(1319,1139544860908806312),(1320,623995230308496479277219315808),(1321,1040432130579177622),(1322,100616656593031),(1323,70730646931632088215584782),(1324,67706708663723789920976928),(1325,4612122917624860639257),(1326,8486502191785355919560),(1327,1008908581313396769),(1328,648596970684858415),(1329,1558361475721682970),(1330,76171108344370895630467244),(1331,1121530462130856089),(1332,8966117539351071154311),(1333,100617193595030),(1334,1544764912113598486),(1335,9335174031209676570792),(1336,1139547611231649965),(1337,11806479223651947700256),(1338,139101979648157),(1339,1139544311152943261),(1340,9298275974030614200352),(1341,1540287703315832914),(1342,1094498968694874259),(1343,8781708649256550039720),(1344,1121529913046130869),(1345,15772475614),(1346,8781695141208057888968),(1347,123155772473377),(1348,1121529913650462901),(1349,123323420685049545634807840),(1350,73450729886136926427529366),(1351,53198934853679317580349574),(1352,122056328003723),(1353,680113916235669554),(1354,1013431976378736785),(1355,1121529911972389045),(1356,8670969634721743126733),(1357,347),(1358,1504261105521393678),(1359,1949915),(1360,9298280542511763652752),(1361,972877035583225992),(1362,9335174025712856998109),(1363,1139547611231617193),(1364,4722848401019082498074),(1365,1053962168162943018),(1366,74961702850856956573450384),(1367,8633918497494601515146),(1368,14899396635),(1369,122060220276871),(1370,1441288232414707744),(1371,6899906538517992513686),(1372,1121530463137374361),(1373,15101264077),(1374,123705394077835),(1375,1053958323832209555),(1376,111834567592453645356679218),(1377,702645112874147868),(1378,76473524208164645364777099),(1379,133605831123122),(1380,117276946601783268303298598),(1381,4722830386070548766731),(1382,11437373171306787553299),(1383,1139544861848600785),(1384,1139544861848600780),(1385,103366643826845),(1386,224858516987944),(1387,3210111812980367835146),(1388,12282159242),(1389,1630433372470599754),(1390,9335174031209676865708),(1391,67103500510853794400239756),(1392,1094503917570711699),(1393,1013431975707648145),(1394,1053937981860438159),(1395,8966176092743297212554),(1396,16913375373),(1397,38690238395604160391544879),(1398,123155772538913),(1399,981886983818403975),(1400,14899396623),(1401,1139544311555645621),(1402,133603012305043),(1404,999920078252826651),(1407,8523395679382683443335),(1409,15101264080),(1410,599233709365912283561411625098),(1415,15101296856),(1416,1139544860908806301),(1417,12618009843415447429145),(1419,27506272508045244336586758),(1420,3357699280767241740306),(1421,4427691501835755520040),(1427,9335174026261874442440),(1428,940909693458729988909940834361),(1431,999917328870269063),(1432,14698094739),(1434,118761685926041),(1436,139103053611165),(1438,9335169527061367455961),(1439,1441205211099496473),(1447,1139544311555596466),(1449,8191327264457341853834),(1450,120960977551514),(1452,71939720181063231424790694),(1454,122058408681626),(1455,1071983720075436198),(1456,76473192009122789901680778),(1457,76473524199153047258488986),(1459,8523395679932774531207),(1462,8929066404872709161106),(1465,846779546028187787),(1466,8670987650769452613770),(1468,10201727009),(1470,134700644655253),(1472,15101296841),(1473,13208904638572242853935),(1474,999897533902831750),(1476,8929224050653896777929),(1477,1666466566462398514),(1479,27506272508045244404129810),(1482,1094477526137757862),(1483,65289816507438526236926088),(1485,14698127510),(1486,139104597278893),(1487,8929061901822569136274),(1488,1089998115900416135),(1489,1504258906229702670),(1490,136905572950073),(1491,8228072111824878878862),(1493,136903762043084),(1494,8523395679932774801543),(1495,1121523862846480534),(1496,136903761952921),(1499,9335124487215729164461),(1501,1441220604195110944),(1502,1139547610493149365),(1503,1139539913106481325),(1504,1139547609687875765),(1506,8929070911221921120426),(1507,1090000867967975594),(1508,1135044011537080521),(1511,968376736504135827),(1512,1121529912375042229),(1513,15772475607),(1515,15772475617),(1516,76171514204267913521299656),(1517,1040432681274704047),(1518,139100905865373),(1521,4722884453457749278807),(1523,103916131229846),(1524,9335174031209609765079),(1526,1094478076094898330),(1527,1121529911972421813),(1530,123709555400912),(1532,15101263965),(1534,8523413698179507732623),(1537,76473745636648624875774153),(1538,900817241917956230),(1540,14020088512500852293692),(1542,36272091640008665385730100),(1543,121510599155912),(1544,63140926257734053179022696360545189960),(1546,1121529913046376658),(1548,1751928294405693446),(1549,1094477525197996179),(1550,1089990971155439762),(1551,1121523315305160857),(1552,1121530463137489065),(1553,122607761047606),(1555,76473708765685620539818156),(1556,12618090910408166268950),(1557,12618090910408166268998),(1560,122058072866963),(1563,1139547609419415733),(1564,589328978649876424613101191302),(1565,1139547610023706832),(1567,130304208887976),(1568,1135041812513890484),(1570,122058072858766),(1572,999917325112164487),(1574,1058448728716075162),(1576,37782510941179011878223904),(1577,316941969865886788397945847837),(1578,131407344877615),(1579,114852675792881974466011165),(1580,131407546204387),(1584,213308745850927),(1585,123709890822301),(1586,11806492700365566509081),(1587,222104838873135),(1588,851283146058317978),(1589,102816485294234),(1591,1058469072633380960),(1592,133605831155925),(1594,1058449279075868826),(1595,1094503917571219669),(1596,981904030141407378),(1599,123707608768654),(1600,1630361895557619754),(1602,1040453572062797962),(1603,999885438738112646),(1604,1049465169229701254),(1605,1121529913046163637),(1606,1040428282691272873),(1607,103366643761299),(1608,122058072866969),(1609,1103514961828012178),(1610,1950085030084952078),(1611,1135011021960126620),(1613,98416425255046),(1614,8966135548799832473746),(1615,71939720181062681064857742),(1617,8486502191235264069775),(1619,1094498968963571890),(1621,73450582456316567458594962),(1622,8929066404873044705419),(1623,11437499272096421175334),(1624,1040432681274695830),(1627,122060220252295),(1629,999919527893614731),(1630,8302034749397180588172),(1635,599232499111764944048062873743),(1636,1071983720074961031),(1637,11806479189566281744401),(1638,120410684416142),(1639,139102919409821),(1640,963870386017198219),(1644,84122774159498),(1645,10268893322),(1647,1504317181419773966),(1648,9335174031210079281335),(1651,1008892086827352125),(1652,15033565217),(1654,8781496958631842013357),(1656,824256600088977543),(1657,9298276039463032791218),(1659,96217066496138),(1660,11745247375),(1662,102816283992218),(1663,8781690634858845749382),(1664,14698102934),(1665,8966189605742276296870),(1666,102816753819818),(1667,1099011912359174291),(1668,1071958427885191337),(1669,1071983716048068679),(1671,995415378779332754),(1672,1058449279075877039),(1673,71937949244090909535092874),(1674,9335124487216131694765),(1675,1139539913509036205),(1676,96217603424395),(1677,8781492448434943377550),(1678,15772401839),(1679,833262149740863630),(1680,1008891537675518010),(1681,8191322758107928584327),(1682,136354475982937),(1683,118209245290631),(1687,15503966383),(1688,616567590146589204267715207318),(1689,8818512056613516525702),(1690,8264979100320718872634),(1691,71939572602610340723024042),(1692,8486466127797655748697),(1693,122060220375187),(1694,8302034744999134077076),(1696,999917326521548935),(1697,968374537145409671),(1698,8670987648018593210506),(1699,950362337122140307),(1701,9799082127),(1704,14429667478),(1705,14429905050),(1706,73146948904731627220058258),(1707,1116971880478941265),(1708,122058408681611),(1709,76170628670473785845645468),(1710,1139547611231781052),(1711,8486321992267675230262),(1712,53199082445646305766228104),(1713,3357699280217485934598),(1714,1139544861848338604),(1715,614085967227576838220386844820),(1716,1139513522210095274),(1717,6789199049178161004692),(1718,102814606057614),(1719,8670811983991209574535),(1721,9298172445126194438300),(1723,6494042137350181625991),(1724,788223404620783751),(1726,123709286916241),(1727,4564091871487851971928147270697094),(1728,1071953480082710663),(1730,1139540462124204220),(1731,1067475718978773158),(1732,9150566911255912357917),(1733,8781704123665549222057),(1734,8929061902373466005673),(1735,9335043388333347782801),(1737,1139547610761617589),(1738,53332488683545),(1741,9187460452737296728210),(1742,15638143161),(1743,13355929156955920621615),(1744,1094503917571219657),(1749,891813343278465159),(1751,14295900304),(1752,8597218688323234226386),(1753,1071953480082833547),(1754,76473561155699287719903404),(1757,1071984816164249742),(1760,8634098642579275219111),(1761,6936818041062713122950),(1762,842272098110234792),(1764,123709756252314),(1766,7969822201690302128264),(1768,1008925627905581208),(1769,122056059527303),(1772,9298276039463032750258),(1773,73146875099735434166681735),(1775,10201538617),(1776,999919524135018579),(1777,15503909039),(1778,13208386729564038815782),(1781,702640713217220636),(1783,119860794843274),(1784,4908922549543368172693783256186894),(1786,101167351849095),(1787,122058072891539),(1788,9187577528183787217046),(1790,133602945056915),(1793,828762948294213779),(1794,122058140213395),(1795,122056327938187),(1796,122057536020619),(1797,1071953480082702475),(1798,123706803404945),(1802,828762948495360138),(1804,122057535963281),(1807,14698274955),(1809,15101296848),(1810,846818694760842776950768074774),(1811,1062225701984066208323351543830),(1812,10335928343),(1813,1035946125889290374),(1814,1013430877135913114),(1818,1013431426757615773),(1819,842273747646120104),(1826,6899906541816393212043),(1827,1094478076094898346),(1829,6899911046515666509959),(1831,103367622207080622914215958),(1833,9298230999068712509610),(1838,11437499272096421175318),(1839,136901614297260),(1843,824254950418882710),(1844,846779546028318867),(1845,1139547611231748280),(1847,1071953480081825831),(1850,1504261105521393734),(1851,1071952929991475335),(1852,122056126619783),(1855,5111721883152100232445456947511441),(1856,1121520016770400409),(1857,136904298659993),(1863,8744797145060078903469),(1866,15100756110),(1868,96217603448967),(1871,1441218407722090521),(1872,8191142584983896662162),(1873,122058408681629),(1874,98967926202513),(1876,6863017558368784269427),(1877,122057535996049),(1878,74962182506741865060286606),(1880,122056328028307),(1881,8781708621766947094667),(1882,8781708649254805168267),(1884,122056327962763),(1888,9187573052624927580329),(1890,86321931640974),(1891,8966135553199758000274),(1892,1013431976446296209),(1893,1013430877135978650),(1894,130304208937128),(1896,1013431976714248337),(1897,1139547611231649980),(1900,1121524415823511724),(1901,108211921663782136048042022),(1902,1121520017173250252),(1903,1121520017173250205),(1904,9335174031210683621558),(1905,110025605586145804856688682),(1908,950361788171845811),(1911,1089998668676251814),(1913,73451025250240728497700998),(1914,85221950218374),(1915,11585037196439035723823),(1917,76171514204267911373545639),(1918,139104060121269),(1922,1139544311555612853),(1924,299616854461565931802300153900),(1925,886401339703391376240919511078),(1926,103916131229862),(1928,1121520017172832401),(1930,1139547610023706769),(1931,1013431975439179921),(1933,1360113478899417105),(1935,1135011022027235484),(1936,9298001285247925452954),(1939,1071953479478657070),(1942,981904030141407387),(1943,9187573052623585460403),(1947,1049431081818857606),(1948,9664471121),(1950,75264635291046463315312792),(1951,8781492448434943303822),(1953,1139547609419391129),(1956,139100906021032),(1958,101717107900569),(1964,792356585258722914493660520480),(1967,9298140877039728304144),(1968,134702188167317),(1969,16912711741),(1978,6789217056979600720008),(1979,11807051200050707759136),(1983,134702188298408),(1984,9335043392731394293913),(1988,9335147005211651268781),(1993,1040455773703315625),(1996,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c47698ce106e1 0x357c40c4af79e0a 0x2bf6251856e95f7 0x15f2450c2031141) (w 0xd433b4b0198c6 0x2c263078d02960f 0x3132534c55f14d1 0x3c5c4e34b0b915e)) (q (w 0x2b765388adc961b 0x1d8448a89bb1e79 0x65424347618c9a 0x2c760fb8f36962b) (w 0xe5a58fc0c7023d 0x10aa590cc771b42 0x6642b7442b8a16 0x39e451e4199884a))) (q (q (w 0x47a591c13b0ac2 0x15bc713411f88ca 0x26940b2446589ba 0x2cae27d8870964b) (w 0x376a596c75108bd 0xc3c7ba4b33800a 0x47e235811e966f 0xdbc0ba82470d49)) (q (w 0x2fc05d8a00848f 0xdbe1528a111d8e 0x1df2235c55b1169 0x6944d9477d8aba) (w 0x33240e68eac916b 0x3be0778b329367 0x1f76561863b0fb9 0x14aa279c4f30bdd)))) (q (q (q (w 0x85c634452b826e 0x15fa508cdc30e56 0x111452e4ac3897e 0xe4e2b183930972) (w 0x33fa207c40f109d 0x9bc011821712be 0x1eaa011c6130b6e 0x37da10bc0090106)) (q (w 0x2bbc0bf44b98aba 0x5524afc08301d2 0x29762c68ae112fa 0x34ea59dc58317f9) (w 0x158c65b4b418ac6 0x1ac635888f89687 0x236e06b812711b5 0x132465e80651b69))) (q (q (w 0x15742be8ae31afa 0x394c68844c98a76 0x13ce10c861109e6 0xbca47cc1cd1ced) (w 0x15640004ae395b2 0x141c2108736968b 0x21cc25684850ade 0x59239bc4dd0ece)) (q (w 0x1f220b2c275060e 0x128c15b430784ee 0x1b8c0854873873a 0x1374305891f087e) (w 0x19ac58d460b8a36 0x35ba0f1c1e30772 0xc0416e466b8106 0x3414519867e923f))))) (q (q (q (q (w 0x12a45014b1b8432 0x28ce10c8a329407 0x2d1e0d181eb16b1 0x1b9a5a4c31705d9) (w 0xffc5094b4b806a 0x13842094b4d841a 0x2d4615f88fe89c3 0x1a0a5abc0eb1961)) (q (w 0x1fc1364683832a 0xc2c254868a96b7 0x2da62928e2c96cb 0x6125b5c60f1de5) (w 0x564604456d8ada 0x19dc73a415982b6 0x2b74552893a82b7 0x21e643c89c68cef))) (q (q (w 0x271e1a88b290a45 0x283a4cbc36b132d 0x1f042174aa58396 0x1006200855b1542) (w 0x21b23e0ca9b0aa1 0x11f40b44aa19612 0xdfc3534b098ad2 0x142448546e78dce)) (q (w 0x13841434b298a0e 0x2dbe5a0800889c3 0x2dc6284841d050d 0x21b219ac33510d9) (w 0x2be42e34b77994e 0xf0a57cc29309da 0x37c40d4b7b81d2 0x1ad40504b7f8fda)))) (q (q (q (w 0x1f94254884a8d6b 0x2e1e15b83a50872 0x234a36bc70d0dad 0x234e40d87d700e2) (w 0x3b2a5c6c5630929 0x33cc4364b918a4a 0x2b0e2ad8ac29727 0x258640c8afb12c1)) (q (w 0x197231bc63710d9 0x10e40d0465d8c2e 0x2e664ef832c95f7 0x10c42c1861b0c6d) (w 0x2ea62ae8f148c37 0x20ea5d9c5050ef5 0x2ed624d84bf1852 0xf6610383d90bb1))) (q (q (w 0x21b22eccdd910d9 0xd43cd462f8c5e 0x2ee62b083e48f37 0x6a25e1c5611a39) (w 0x31ac30888891a36 0x306c4364bcb8432 0x261e4c3886c979b 0x3b1c64e8f2f1365)) (q (w 0x16342b186ab000a 0x2f7e108897e97ab 0x1634355806714c9 0x1d84000831c80cf) (w 0x1a74120860719da 0x1aac0d48f49149e 0x1fb2120c55d0ac6 0x4186460781be)))))) (q (q (q (q (q (w 0x9fc0d44be18aca 0x4e41358991150e 0x1594074817f0676 0x2f94395800897cb) (w 0xaa418686ab19f2 0x295a5f2c2a117c2 0x217c0fb89ff0b6a 0x97c063811d0242)) (q (w 0x6a4497806d00fe 0x35b40728cfd1e42 0x158c00281471836 0x295e01a86ab153e) (w 0x5fc08b81390f2d 0x3a4136826f12da 0x33e42c78009039a 0x2a7c3958a571d8e))) (q (q (w 0x2f942b285630d56 0x1fc1b18a868f2f 0x2a7c63c8d6d1a0e 0x2fbc2e985630d56) (w 0xc342b287970ca2 0x21fc004479797c2 0x399c0bf81a904fe 0x3ac57a807f13f6)) (q (w 0x2f8418b88a30d56 0x23940bf496d861a 0x2a1c0758af519f2 0x159418b88a312da) (w 0x1a124b6c30d17c2 0x242c785a3007a 0x5fc07280211d8e 0xdf41458331024e)))) (q (q (q (w 0x1b3416e82df05ea 0x158c11784ab0d8e 0xd40d586ab153e 0xa2c30d87b4807b) (w 0x208c16f850b1902 0x1b1c3c488311052 0x7e411784e7007a 0xc34136826b0356)) (q (w 0x1fc3558a9f0f2e 0xf601a8be10e1e 0x31e409386211cfd 0x32c7628551099a) (w 0x6a41f3850b0ba6 0x2a7c2b28563108e 0x9fc140807f0d56 0x1d645f0830d0e1e))) (q (q (w 0xd4261887110ca 0x32042c18ec68957 0x13ec3fa828b1d8a 0x206440f880f1846) (w 0x2a7c2b1803d032a 0x1fc355826b03f2 0x1c3c25584e70f12 0x25b43cb8be1061a)) (q (w 0x2c24143403d806a 0x106c47388cb129a 0x8e40498099002e 0x5fc093887f0446) (w 0x1d8c3af803d01ae 0x12ac13582ef09ba 0x2f843878a9f00fe 0x20ec35585650f2e))))) (q (q (q (q (w 0x169a01ec0350ac6 0x1aac44342ef80da 0x105658c84148957 0x77c14982f70415) (w 0x49c714848e8417 0x130e01a84ed0526 0x151226ec0351525 0x24cc436470f80e2)) (q (w 0x203e2c68a888f6b 0xaba225c44b10d9 0xa7443642af8c2e 0xa86150886c853b) (w 0x21b2328c65110d9 0x18b443646558caa 0x18c6318886c8c5b 0x21b231ac63510d9))) (q (q (w 0x185c330458d8b1a 0x208e457886c8cc3 0x21b22c9c6170b25 0x18ac43646278c4e) (w 0x1896312886c8c57 0xe321c5c0350715 0xd41c2438d806a 0xab630b82ac870b)) (q (w 0x28222cc61708b1 0xd407340a1806a 0x1936326886c81cf 0x19ca338c0350ce1) (w 0x11144364673806a 0x1126224886c888b 0x115a229c61708a5 0x114443644578c2e)))) (q (q (q (w 0x113e227886c88a3 0xa0a314c62910d9 0xd41434283806a 0x1a3e01a868e850f) (w 0x21b2152c2a510d9 0xaa4436464f8c9e 0xa9e153886c8553 0x21b21c3c035070d)) (q (w 0x185c2c8487f920e 0x121601a84848b23 0x123a443ca4510d9 0x27f4436448f806a) (w 0x241e4f7886c915f 0x28da499ca9710d9 0x21d4436496d806a 0x2216442886c90eb))) (q (q (w 0x8ba248c0350921 0xd4273422f806a 0x27be57a886c89cf 0x13ba4fecac710d9) (w 0xd460844ef806a 0x291630b8ba0946f 0x2f2252bcbe910d9 0x185c5c44a898c2e)) (q (w 0x1dbe3b7886c9527 0x21b254bcbd110d9 0xd45f14a9f96c6 0x2bd630b8b3c958f) (w 0x21b2062c0350189 0x31c4436489b9136 0x2c6601a8c649613 0x74a59eccab10d9))))))) (q (q (q (q (q (q (w 0x185c5cf41d38c2e 0x15602a886c96c7 0x23da2b7c0350add 0x185c5ec48f7806a) (w 0x2e7e645886c9713 0x19225d0c6171959 0x185c6634649806a 0x2f46698886c9793)) (q (w 0x21b22b9c0350ae5 0x185c6aa47a18f42 0x15d601a857497b3 0x21b2498c93110d9) (w 0xd444e4ac5958a 0x28ee51d886c913b 0x21b25f0ce4710d9 0x35744364b95972a))) (q (q (w 0x2d3e5a7886c97c7 0x272a5f2c617184d 0x39ac43649cb806a 0x2fae5f7886c97d3) (w 0x37c25f7cc9d10d9 0xd42dd4bf18c2e 0x26be4d7886c8b77 0x21b2579caf310d9)) (q (w 0x185c62049eb93d6 0x2f1e30b8bc697e7 0x13da2e8c0350ba1 0x3b4c43644f7806a) (w 0x245648a886c97ef 0x21b2540ca8110d9 0x3b844364bfb9d8e 0x300630b8efa97ff)))) (q (q (q (w 0x1a9a603cec110d9 0xd435446a7806a 0x2f1630b8bc48d53 0x1bc208cc11910d9) (w 0xa5c43646f1806a 0x1b4630b86d0852f 0x1c723cac6170f29 0x25a4436471d8c2e)) (q (w 0x302601a8c5292d3 0x21b22e0c5c110d9 0xd436947118e22 0x302e01a8c568da7) (w 0x1b02399c0350e65 0x185c6c646c18c2e 0x1e601a80789823 0x21b253eca7d10d9))) (q (q (w 0xd434b413f827e 0x178e01a85e28d2f 0xbfa331c6170cc5 0xd40bb42ff8c2e) (w 0x1a3630b868c82ef 0x21b248dc91b10d9 0x25c43648819102 0x1f563ea886c812f)) (q (w 0x1772380c0350e01 0x44c43645dd806a 0xb9601a82e48227 0x21b2329c65310d9) (w 0xd42394c139f12 0x21b401a83f088e7 0x276630b89d887e3 0x21b260bcf2f10d9))))) (q (q (q (q (w 0x185c129476d8eda 0x22a601a88a884a7 0x21b260dc6171ddd 0x185c58249f593ea) (w 0x24f630b893c960b 0x21b2128c03504a1 0x24ec4364a399472 0x308e30b8c929277)) (q (w 0x13b227cc4f910d9 0xd43d644ed806a 0x309601a8f588f5b 0x1bba481c0351205) (w 0x231443646ef806a 0x2fb65f6886c918b 0x21b2364c0350d91 0xd43bf46218c42))) (q (q (w 0x201630b88048eff 0x286a39cc0350e71 0xd44e94a1b806a 0x182630b860893a7) (w 0x21b21fac03507e9 0x293443644f189e2 0x2806500886c949b 0xfe250bca1710d9)) (q (w 0x185c5b643f98c2e 0x307630b8c1c96db 0x20d2237c61708dd 0x271241ac617006a) (w 0x294443649c58c2e 0x22344364a51806a 0x296601a8a58911b 0x3dda2e3c0350b8d)))) (q (q (q (w 0x19044364c27806a 0xd5601a83548c83 0x21b20a0c14110d9 0x14bc4364025804a) (w 0x284e30b8a128a5f 0x140260acc1510d9 0x185c56045018c2e 0x29c6538886c9583)) (q (w 0xf32274c4e910d9 0xd41fb43cd806a 0xac6158886c87ef 0x21b253bca7710d9) (w 0x25944364a6f94de 0x89e113886c92cb 0x1eba0afc03502bd 0xd421f47af806a))) (q (q (w 0x2aae01a8aaa887f 0x230a445c0351115 0x2a9c43648c3806a 0x2a2e01a8a8a954f) (w 0x21b237dc6fb10d9 0xd45654a8d951a 0x59601a81649597 0x21b2573cae710d9)) (q (w 0xd455447618ec2 0x27b64f6886c9553 0x21b2570cae110d9 0x29744364b219642) (w 0x2c9601a8b2494bb 0x2cca39bc0350e6d 0x185c0774b338c2e 0x2b7656e886c81df)))))) (q (q (q (q (q (w 0x21b2585cb0b10d9 0x185c3bb45478a8e 0x2bae01a8aea8eef 0x66257bcaf710d9) (w 0xd43054199806a 0xe4e1c9886c8c17 0x11921b7c36f10d9 0x21b2232c0350c2e)) (q (w 0x29a44364c2d9bfa 0x2d3630b8b4c94d3 0x2bf2341c0350d05 0x2dac4364afd806a) (w 0x56e01a815a96d7 0x21b243cc87910d9 0xd44e346778cee 0x100630b8400938f))) (q (q (w 0x138230bc0350dcd 0xd45b844e1806a 0xd601a8af88dcf 0x21b22e9c5d310d9) (w 0x2f5443649fb93f6 0x19e033886c95f3 0x21b2120c24110d9 0xf443647978f2e)) (q (w 0x203e407886c807b 0x33da436cb0d1da1 0x9bc6c385f100a2 0x2c3635581cb0422) (w 0x188c14184391081 0x1c9439687b90ece 0x2504543894d071a 0x158441d885f02da)))) (q (q (q (w 0x2f40598de30aba 0x8fc2c18b0d1cd2 0x17bc138827f047a 0x361c10887b504d2) (w 0xbd414581cb0d56 0x22ac415423f9962 0x17be1088f7e871b 0xb8405c80b30241)) (q (w 0x1c92157c375055e 0x158c24b42e18f66 0x55c2778a5086eb 0x24143ac88dd104a) (w 0x13be42c884112de 0x1ff23dac0831685 0x1b1c11744ef89de 0x1d92528c2df0f73))) (q (q (w 0x362442b476587aa 0x1e844918342961b 0x1f0628887c09687 0x52c5b8c7b50011) (w 0xbec2474bd5828e 0x30ce17d843e985f 0x1ab41318d471a65 0x2dc407b85630312)) (q (w 0x243a3dac7b517aa 0x1ed65ea87b50ac6 0x14441ab85d10661 0x109444e43318256) (w 0x15c62b887688ba3 0xc040821b126d 0x4dc49547698c22 0x3504495800896e3))))) (q (q (q (q (w 0x1b943e4492b8ac6 0x164c2d1872297ab 0x30f61498a50986b 0x33fa620c293091d) (w 0x2fea621c21b0b26 0x23ea155c2ab1b82 0x1b2440c4c478e0a 0x302406282829897)) (q (w 0x20bc42b88070a1a 0x43e36b810e818b 0x1212359c1a50d65 0x2acc00446d78a0a) (w 0x313e5598c86905f 0x314e41287810909 0x1fb440d82fb1881 0x222e149888a98af))) (q (q (w 0x316e31886390921 0x1d7c3b384d70b31 0x4ac454459993ca 0x317e1068a1298bb) (w 0x22a2632c0831019 0x101456f4ab19562 0x23c0344c69872e 0xe5425b847119a2)) (q (w 0x15f474a818318d2 0x157409d85271702 0x23e3a6822e80d3 0xa045ad44719852) (w 0x225adc1c10c26 0xb841c24c6d818e 0x30e2639c27118e3 0x9b41358c779462)))) (q (q (q (w 0x31ee0d48ea500fa 0x2c0263ec4d30ba5 0xa2c3184b018aba 0x321e1a48ea29907) (w 0x3722645c58d09e1 0xbd43e44c938276 0x32761a8843e9933 0x1a82650c527012d)) (q (w 0xdac4e08ca58806 0x163427949c18aba 0x329e44a84e689e7 0x201a654c9890bb9) (w 0x654412465f8cbe 0x10e42e347f78fee 0x2bf458688069957 0xd3c3784b0d913a))) (q (q (w 0x1e141d9864a995b 0xbe437486c50f3e 0x9d478543b385ee 0xd2421f46e9836a) (w 0x17e62fc88408f0b 0xa0a3cfc2710c85 0x24ea659c72d0ece 0xef44784cb58b86)) (q (w 0x260c0868470877b 0x66c712410d9cba 0x181c3dc810c91e3 0x4b45c7410d9076) (w 0x1d7c1d281690342 0x210421c89e50ea2 0x1fb425284a7093e 0x14ec28285311076)))))))) (q (q (q (q (q (q (q (w 0x129c04788f0894f 0x129e29d85310fda 0xa3c1938c670709 0x16c39287990c46) (w 0x20d42c187b3045e 0x5fc03f880d1016 0x14140048309026a 0x183c52281311082)) (q (w 0x2b1c4da884f0fde 0x66c4208439032e 0x35c08380dd0212 0x297c086881b094e) (w 0x1414298883b0fda 0x181c617405b8a76 0x1ec03b84af1036 0x65c4e6828b0272))) (q (q (w 0x273c4da8850820f 0x12cc47841099936 0x2f64611808f1e7a 0x35c05c810901f6) (w 0x2734186810702fe 0x224c21c836b0272 0x14ec29887ed00b6 0x14aa02dc83b0a0a)) (q (w 0x158c417408f89ba 0xbec149808f1682 0x153440d408f8ac6 0x65c2fd8a5f011e) (w 0x14ec02d87ed0ac6 0x18f451081a080b7 0x12443af80e101c6 0xec421c89e508e2)))) (q (q (q (w 0x15fc24d866509b6 0x3b74372865f0aba 0xb4c41d8aed0aba 0x1dc56c8ab0811f) (w 0x2540238184820f 0x23c40d810700d6 0xf2c6be855d1076 0x26dc1328aed075e)) (q (w 0x99447487e1075e 0x2bb429985250a6e 0x2cd202dc05b0a0a 0x23445b6406b8982) (w 0x23e0a58ba10dda 0xfb44638b7b0011 0xab404741078a66 0x2814083814b1922))) (q (q (w 0x23e543855d00b6 0xf0a084c943091d 0x436003810901ae 0xa3e07285150305) (w 0xc4c40d810d020e 0xcc5cb808f05ea 0x6a41f684d1118e 0x2a1c299855d00b6)) (q (w 0x183c67c8eb28067 0x240d281d503a2 0x41e17e8108811f 0x69416582d11afd) (w 0x35c083865e821b 0xf1c55180eb1036 0x14cc1f684d1118e 0x16c543855d0066))))) (q (q (q (q (w 0x2a8c074810d0d0e 0x231c1e2855d078e 0xcc29983ed09a2 0x3562083c05b150e) (w 0x394004810706ca 0x231c1e38aa301d2 0x16c01983ed09a2 0xce54385330aba)) (q (w 0x284c1e1821319b1 0x231c0d383ff140a 0x69c1478008820f 0x7460028b7a821b) (w 0x35c07581091035 0x74408680070786 0xf1c5cb82f5020e 0x69c1f684d1118e))) (q (q (w 0x14cc2ae805b0066 0x6543ff4033950e 0x6444034107909e 0x2df409041098fb2) (w 0x34c05a8636821b 0x2d623b82d11ec2 0x2ddc44080b9135d 0x18e464140d3967a)) (q (w 0x10d4231857483a3 0xc9e2b18ab2851f 0x39fa1e1c19d1ebd 0x196c167812102f2) (w 0x15742b080cb186e 0x1aac63b43c58d02 0x3b141e28c7a8797 0x1aac342807f1b76)))) (q (q (q (w 0x4821e2c55d0002 0x36140728661016a 0x168c21683951462 0x1a04342855d0002) (w 0x3ac4718b48816b 0x436086817e87db 0x11dc08882d1172d 0x322405a80988223)) (q (w 0x9ac1368239187e 0x36ec0d48ea5131e 0x3a41f686ab0d0a 0x43408881250062) (w 0x1a042ae800100fe 0x232c4d387f6816b 0x8bc44e881b0f32 0x158c41d841b10a6))) (q (q (w 0x8e62b0855d129a 0x12457485ed0445 0x96411c80990096 0x200a025c07f0d56) (w 0x9c4277882b03fa 0x32242d1804b04d6 0x1a1403f855d0d56 0x12e2b086810c72)) (q (w 0x2e2467f8c350011 0x196c16783410096 0x69c32882c5186e 0x4440928031016a) (w 0x434072817901d2 0x1aac342868107da 0x1574000807f0ac6 0x19fc5ce8ed88063)))))) (q (q (q (q (q (w 0x64c2e8404b9e7a 0x2d642087fb0f9e 0x236a086c50d18b9 0x11c424288a9091a) (w 0x64e76280088223 0x9c403f872702c2 0x58629187311072 0x68407080e31441)) (q (w 0x10e438687571cba 0x201c43481610e4a 0x127440882930ae2 0x158c08884a30942) (w 0x10e44da855d0002 0xd4436786bc8223 0x44440a88570526 0xbd42ae830f0632))) (q (q (w 0xd442d541618872 0x8fc2c9423990ae 0x72c47f8cff0352 0x1aac522831301d6) (w 0x8fe2ae80010ac6 0x4462ae81110471 0x361c2f883d1143d 0x8e635582110872)) (q (w 0x206c657895d0491 0x25fc2c182390356 0x20ec2b081a90422 0x10e44da88650ac6) (w 0x8ba11cc5631076 0x25fc2c182490f32 0x214440a81a90422 0x8fc088831b0472)))) (q (q (q (w 0x417a856102c2 0x20ec21c89b50aba 0xc3c11f41118ac6 0x207c285811082c3) (w 0x4460b0855d102a 0x9240bf81ab1675 0x1e6409380d705b2 0x8bc2dd848f0d8e)) (q (w 0xbd41a882930ac6 0x21c408885631076 0x49c3fc87148223 0x123c2dd843f01ae) (w 0x2104426829306a2 0xbd42b081111026 0x1fb40b0855d0002 0xc9462541119056))) (q (q (w 0x17dc30185c7134e 0xd2434f86a10c72 0x58621c822f0f32 0x2ce40d5858316bd) (w 0xe340b08caf0492 0x1b1c3cc88471036 0x164a0b0c83b045e 0x9b41348bfd0422)) (q (w 0x5840d442398d56 0xc5c2b185610d56 0x58618d831905ea 0xa4c6578e6f0659) (w 0x25bc36388dd1036 0x1aac0b08c73045e 0xc5c2ae800105ea 0x586088882b0fda))))) (q (q (q (q (w 0x22a419484c31035 0x141403f8c71108e 0x15841878615116a 0x9c42ae800105ea) (w 0x3a3c11e865c847f 0x7b411f831f0352 0x6a211fc55d0002 0xc4c124c1cb0472)) (q (w 0x362c2f0865c858b 0xb1418f8f93191a 0x27fc58f42cf8d56 0x16d4041817d0012) (w 0x7d40f9826d1b66 0x256418f837103ce 0x157400085630d56 0x42b182cf058a))) (q (q (w 0x17841fd41f38aba 0x114a162c6ab04d2 0x172c54242cf88ce 0x4d413588b30bc2) (w 0x158435580c302f6 0x23c072855d0ac6 0x158c6b282c5039a 0x69c0d2855d0002)) (q (w 0xafc77e82c9059e 0xc3c16386150596 0x20ec2b0823f03e6 0x1b5c345408f8ac6) (w 0x58404787ec83e7 0x164a047c1111056 0x7b47c98c8d0432 0x164c4d989268223)))) (q (q (q (w 0xc644b18d050432 0x5862ae80010d56 0x8fe47f833b127d 0x37141358f1f1279) (w 0xb1e62f81a8858b 0x5e40bd823f058a 0x408886ab0272 0x214211fc1610aba)) (q (w 0x2d421c89b5113a 0x1c943bf40b590be 0x2d440d82d90e1a 0x1fc11c8a870356) (w 0x25341628c9706f2 0xbd42b086ab1e92 0x4441a3828b0686 0x8fc2ae800102c2))) (q (q (w 0x44424985631076 0xd0c0b0855d0002 0x26ac25540b5847e 0x40888343016a) (w 0x371411f81610aba 0x1574000811102c2 0x217a047c08f0fda 0x157400081a916b6)) (q (w 0x1d8c05088711782 0x1214282850b0f66 0x44639a8870816b 0x2d5c05a820d1426) (w 0x214c423855d0002 0xc205ac55d0ac2 0x19641634031878a 0x584358887082c3))))))) (q (q (q (q (q (q (w 0x15842ae885f108e 0x1a0460f803110a6 0x45ab80b50936 0x20c44440b58aba) (w 0x14d43f589ff0b26 0x15740008563183e 0x8e60a58ba082c3 0x26cc0e6889f0b25)) (q (w 0xa2211fc6ab0106 0x9a403f823d1ad6 0x410c86ab113e 0x359c1f1423d8aba) (w 0x8f40e081a9129e 0x323c63583470166 0x864004814701ca 0x42b185610d56))) (q (q (w 0x3d2438e40b38aba 0x323c39e8afd0692 0x1fc12f886f10be 0x157441d80010ac2) (w 0x51c072817f0ac6 0x164c1fd81c10012 0x158c05a823f0166 0x15740008b570472)) (q (w 0x8e46b68008816b 0x323a11ec55d0002 0x97c67c8a870e7a 0x7040e6823d00fe) (w 0x176a11ec55d0002 0x2df4067849b12ea 0x47409181390672 0x58400c817f022e)))) (q (q (q (w 0x8c67f826d04de 0x8f45fe83fb0b6e 0x2d5c2b086ab0b26 0x2d42b1855d0002) (w 0x31d40b084928047 0x5ec0598a87116a 0x227c134808300fe 0x8c10c80b50d56)) (q (w 0x15740008b570472 0x2c6c7a48bf2816b 0x2cc647867f0d0a 0x7042d181cd0012) (w 0x8c10c8d45016a 0x45ab82390ac2 0x8e04787ed0aba 0x2ce41287af0ff9))) (q (q (w 0x37ac05ac8a51139 0x5866ab80c4819f 0x294211ec55d10a5 0x33a11fc17f01ae) (w 0x158c41d8561021a 0x1574543823d1f32 0x4741de8c04819f 0x97467c80c70242)) (q (w 0x4355808302fa 0x239c11f410d8aba 0x43413781ab039a 0x43558293019e) (w 0x33e082808f0aba 0x15740008b571035 0x33e0678105011e 0x1f2c0ce84250169))))) (q (q (q (q (w 0x1f2c0ce85d0847f 0x3e0476686a084bb 0x1414285883117ba 0x734004813704ba) (w 0x43413789911d8a 0x1aac11e80cf047e 0x23c2ae80010ac2 0x33e7cc81050046)) (q (w 0x472086cc430011 0x1a8408b81630056 0x171414441638f26 0x58c2f085b107f6) (w 0x1aac282850b1062 0x8d4001822304b2 0x5a446c828282c7 0x3a40bf812702c6))) (q (q (w 0x10940ce8ec5021a 0x1aac41287cb047e 0x3e6421c808f0ac2 0x158c08280231076) (w 0x4067825b04b2 0xac08b41638aba 0xae09081230196 0x1e746158d0b0c45)) (q (w 0xa4c19986cd0ea6 0x5a621c849b1036 0x2c40aa802b0219 0x49c02981690242) (w 0x2d5c2b086ab02fe 0x414011883b011e 0x9640fc8f990ac6 0xae2ae800104b6)))) (q (q (q (w 0xac07280e90219 0x1aac067825902c6 0xae2ae80010ac6 0x206c614829314d9) (w 0x30f440d40cf8936 0x4140478b5701ae 0x394074810d0356 0x157400086ab0ac6)) (q (w 0x287c7a1883082c7 0x11c41ea849b1042 0x24518821b1052 0x3a40868163104a) (w 0x435580d701ca 0x20ec7cc84390aba 0x4362b181050046 0xac09180171639))) (q (q (w 0x45ab80310d0a 0x5e082808f0aba 0x5820b1c6ab1c15 0x31c54380b30946) (w 0xac09081630012 0x10e4047855d0002 0x414011883b1f32 0x43400b81f90ac6)) (q (w 0xac014812282c3 0x1aac04181cd04da 0x414047855d0002 0x2a1c1e680b282d3) (w 0x58c00480c7046b 0x158401581610242 0x8c047855d0002 0x5a40fc8f99020a)))))) (q (q (q (q (q (w 0x2c40044161821a 0x1fc0bf812100a6 0x1574000816902c2 0x2c60868105011e) (w 0x13b43fb878112d9 0x14c00481350166 0x2ce0fc8439024e 0x97c08e8b1d0b69)) (q (w 0x1aac76280c700fe 0x314a090c55d0002 0x7e411a41618fee 0x126c40d80b30ff2) (w 0x158c41d8f990162 0x414011808f16ae 0x1574000810d0ac2 0x58c090800882d3))) (q (q (w 0x2cc3fc802b02d2 0x8c41d856113fe 0x126c0868f990ac6 0x45ab80b11036) (w 0x2c6082808f0aba 0x3a940148f7512bd 0x20c0e6826d0056 0x1aac2b0810d0162)) (q (w 0x8c047855d0002 0x3b1447240b1820a 0x26743bd87f48167 0x22a42828d350a1a) (w 0x32b43fe410d92de 0x434090c825102a 0x2ce0bf81270166 0x4ac3fa86ff1881)))) (q (q (q (w 0x43441580cf0062 0x158c41d85610aba 0x20942fc8120819f 0x33e2b0855d019e) (w 0x682086c49b08e1 0x5bc1e885051536 0x3734048800900b2 0x158c41d8439021a)) (q (w 0x157400086ab04d6 0x3940bc80cf0196 0xac75280b301ae 0x1584137826b0356) (w 0x20ec7cc808f16ae 0x23e42b181050046 0x1aac2ae80010162 0x19140408c6c8123))) (q (q (w 0x1574000807f02fa 0x4ac60481208167 0x126c0b080cf9006 0x33a086c83b0872) (w 0x2edc277882b0946 0x16bc06481a90b26 0xf0400480c507c6 0xdc42f83911166)) (q (w 0x43400b8123163a 0x323432280b3150e 0x20403f817d0056 0x10e405888f90122) (w 0x8c5ab883b1f32 0x15740828001011e 0x5e35585630ac2 0x2f6c6d982bf15c5))))) (q (q (q (q (w 0x20ea011c6ab0396 0xc2c183402b8ac6 0x35c0388250806f 0x23ec2b784650fa2) (w 0x65c125885f134a 0x8c124407193d2 0x12c443e40238ac6 0x9b401181f500da)) (q (w 0x203435581cb17b6 0x217c05087630e76 0x214c2ae8017032e 0x158c4f480710aba) (w 0x8e2ae80170ac2 0x65c038c85f0add 0x5c4aa855d002e 0x11c4420408f8ac6))) (q (q (w 0x1f9c41d881501be 0x5c2b0808f13d2 0x8e2b180230aba 0x23e011824b0509) (w 0x2462b1855d13d1 0xbd41c540b1802e 0x35c5bf872f1962 0x1fb405089030ed6)) (q (w 0x217c0158853108e 0x157400b81970ac2 0x23c406802304e2 0x35c62b40238162) (w 0x37c4f48470811f 0x1fb4423883b1036 0x158c00b85610aba 0x2ce5b2886e8163)))) (q (q (q (w 0x2cc062c19b10a5 0x16c24288528167 0x16e25980b30a0a 0x21c2059c70b10ad) (w 0x8bc3d4830b0c76 0x215c0598d948193 0x20ec259805b0192 0x18e4025887080b7)) (q (w 0x35c176828b0b8e 0x12940cd87351852 0x27943a888530872 0x5c02d8847034e) (w 0x15842ae80b10ac6 0x28843de40b38056 0x37406d834900ca 0x1d7c28388a50842))) (q (q (w 0x12142b78471087e 0x66c252843913ca 0x8c0158847047a 0x19605982f50ac2) (w 0x214a059ca0f0d81 0x11c442340c9894a 0x214c4a68732819f 0x3cf415c815d1106)) (q (w 0xbb45f38f7f0586 0x6a406480cf01ae 0x397c015878b1c06 0x5c011805b00ca) (w 0x158c05885610aba 0x35c21b8bae8047 0x2ca064c0c9019e 0x8c06481a9038a))))))))) (q (q (q (q (q (q (q (q (w 0x16c01580651cbe 0x2c400b85610ac6 0x5e00b87ed0aba 0x8e40686130d5a) (w 0x6da02dc2fd070d 0x37c3cd40658a22 0x2ce2ae86ca8163 0x3262ac85270289)) (q (w 0x2cca067c5611241 0xb9c5fd40db8202 0x48627589e4821b 0x32520a2c459012d) (w 0x57635388fb0e1e 0x163a0b0c0df123d 0x10c43a54163949a 0x123c3a8828b08be))) (q (q (w 0xada0b4c0df13ca 0x59c6b1840d01c6 0x1d442b5842108e6 0x105a0b7c9e50ebe) (w 0x392c50741b7882a 0x18c20fac1a70622 0x82c5dd423593c2 0x6a2105c3510a46)) (q (w 0x8645798d150dee 0x8fe2c6861309e6 0x2d22124cb090edd 0x10bc2be42599efe) (w 0x15744fb877d1382 0x1240b6425b8a76 0xd8c14f404980a6 0x11c431c8ba480a7)))) (q (q (q (w 0x194a12ec5c7091e 0x156c54a425f8dba 0xa1651281a884d3 0x22f214fc27f1aed) (w 0xae633986710c7e 0x622161c14f1891 0xb160a780fd00f6 0xb1e44f888903a9)) (q (w 0x24a2164cb411341 0xc3442942cf8d56 0x33e413642d18aba 0x2bc2ae86ab0002) (w 0x7dc0f881250246 0xc6c0d1887f0d0a 0x10145d840af85a2 0xbc03f809b0126))) (q (q (w 0xb4405784d30002 0x33e40be881c8127 0x86c155409b8002 0x3b140df89230012) (w 0x158c355826d1322 0x5b2092c1a3034a 0x6941b981710812 0xf442941718346)) (q (w 0x2fa40b882cf037f 0x26c0638b1d03d2 0x49467c808302f6 0x24c5438397079e) (w 0x134c00084d50636 0x24e16880af099a 0x220b8c0eb14d5 0x301c3b483a9004e))))) (q (q (q (q (w 0x2fa47628171037e 0x7bc0f88a870136 0x404981e50502 0xc6c05784d509a6) (w 0x2162049c56305a2 0x29642b7864306a2 0xb1c0bd8b0a8137 0x13541d480270136)) (q (w 0x1c8c42f86850936 0xa040f781f102e2 0x24c2b1827103ca 0x26e0008c070636) (w 0x20c0bd8bcd0011 0x2be4e480838432 0x5c642f856f10a5 0xbc03f81251ac1))) (q (q (w 0x5f4091402f8346 0x21fc342826d03ee 0x5ee18d81a30d56 0x24c3b4802f02e1) (w 0x26c0bd849b180e 0x6f4121402f8002 0x1a7406383708137 0x5f43008009023a)) (q (w 0xea45d880af004e 0x7dc0f881eb1b76 0x2a9c3268be909aa 0x1aac6038769005e) (w 0x26c0d181a50ac6 0x2d1a013c31b0002 0x13343b781f102c6 0x1aac553864d17d2)))) (q (q (q (w 0x262a017c31b0ac6 0xbc0bd849b0126 0x5c2013c001004e 0xa040f886850936) (w 0x418d8093004e 0x292c5f440278aba 0x11b4593402f8b82 0x374435583bd09b2)) (q (w 0x157401781e7154e 0x154a04dc563004e 0x163a057c5631612 0x26e55380af0136) (w 0x24c063c2f5087d 0x2a9c2368bf70692 0x1fb417d881a82e3 0x1e6c42e417b887e))) (q (q (w 0x5ec178883b01ae 0x2fdc1a481710e22 0x2c8424d809308da 0x9c2ae8dd10136) (w 0xb720b8caa70ac6 0x1b1c244881b16fe 0x158c41d817d845e 0x17843c2869c83cb)) (q (w 0xc540f2880d1a12 0x13641e48be905ea 0x2bc04d8b2102e2 0x1aac553864d1ba2) (w 0x157401380930ac6 0x5c62b182488137 0x21c20f2c2fb1939 0x296c41d41e98136)))))) (q (q (q (q (q (w 0x24c01387ed0ac6 0x1574429884703d2 0x9cc15986c4804f 0x1cdc247843f02ca) (w 0x24e0cd82fb0aee 0x1eb20f4ca15136d 0x19d402a41f1831a 0x221455081cf1136)) (q (w 0xc5b383a715ce 0x211a0fbc58d0ac6 0x20aa10dc4850a1a 0x21c440d886f14e6) (w 0x1ecc3928ab48487 0xa0610d88028493 0xaae03a80730d75 0x7e4192833f1055))) (q (q (w 0xacc63082ab04ae 0xb641bb828b014a 0x1224437898505ba 0x23b411786c71036) (w 0xb3e124834909ce 0x5c168cac710b9 0x1b12173c561108e 0xc343f6873702ca)) (q (w 0x25cc654416590a6 0x2fb440d8b7f17fe 0x37437a81ba8637 0x11c439b85770d4e) (w 0x4e44e6828b0636 0x21c441588031556 0x9cc1ae82290466 0x20ec0cf835f069a)))) (q (q (q (w 0xd242ca84df0fda 0x43c16d40dd92aa 0x32ac5f6881b16fe 0xaf4401882b0272) (w 0xd641a582b30576 0x255406e81650606 0xd243f6883b0aca 0xf24607860481bb)) (q (w 0x245445d87610b1e 0x193453884f117d2 0x7d4142410f8d56 0x67e1b4834282cb) (w 0x2a7412e8c191651 0x11fc40b88610902 0x1ce43ac8741073e 0x159c4b784e702b6))) (q (q (w 0x128425189b507aa 0x18e465541bb8872 0x209c49782930d02 0x1da45ba8d450422) (w 0x16443f4885b10c2 0x158c41d8561002e 0x6842b3841283eb 0x1d643a08a210423)) (q (w 0x25bc27380e101c6 0x126c0fa839d0242 0x127425284a10946 0x20ec00b81bb0872) (w 0x7720fac81b0ac6 0x1bcc3b887830b16 0x8441e983d5073a 0x139c3ac87790e82))))) (q (q (q (q (w 0x1284251896f045e 0x158c41d839d093a 0x1b40db41dd83ea 0x45c13f826f10be) (w 0x1a1416581a912e2 0x16742dc81ab0cfa 0x157435585830b2e 0x158c41d839d0b2a)) (q (w 0x18dc2f78b748453 0x16543b4822900aa 0x23aa02ac561004e 0x140ea87ab00da) (w 0x1aac106820f17de 0x18b431b8f7f073a 0x21aa0eac5950b1e 0x9fc42f815b0d62))) (q (q (w 0xf47bf81d50eb6 0x163c51c86370c5a 0x1584355802700aa 0x1de41ce85950aba) (w 0x20ec2738741045e 0x10c421d886f0ac6 0x1274251849b03ba 0x1560fa85631076)) (q (w 0x158c41d84a310dd 0xbd400782dc83ab 0x255401f8031145a 0x10742b3816710be) (w 0x157424d84130832 0x1d6423d847d0942 0x20ec11786c712de 0x1d042ab881b0ac6)))) (q (q (q (w 0x4b4418400f89ce 0x2ca40d48d1b0d76 0x2a742e9806d007e 0xe7c0938add07ea) (w 0x120428285690ace 0xf544da8a1f0422 0x9c25086ab0936 0x1d8c4b787590ac2)) (q (w 0x3c58388650f66 0x7d40ea85631076 0x203c5ef81a8801f 0x15840138bff0b1a) (w 0x754007885d0063 0xe2a007c1f500aa 0x56c20c80870112 0x1cbc273874107aa))) (q (q (w 0x158c692405591f6 0x3e007823c810f 0x106424080f10ea9 0x242044ca21096a) (w 0x3e7cc800f0e8a 0x5ca078c7070aa5 0x4dc4c7805907c2 0x83c03086ab0102)) (q (w 0x103c41b40598002 0x4b625186b480c3 0x2e82050c4a50141 0x5ce3558d4512fa) (w 0x1045f889970d91 0x1ffc35d803f025e 0x287c2868b2910c6 0x235c21c89b50a0a))))))) (q (q (q (q (q (q (w 0xf543a1800d0ebe 0x1d444218c2b0736 0xfe41b885b13ca 0x28c01f847f0421) (w 0x1d7c46b87430872 0x157442783d513ca 0xfe42d8843106e 0x159c0758a431539)) (q (w 0xfc39481bb00c2 0x235c093855d109e 0x26d43a187510ebe 0xf5441b843913ca) (w 0x35a201fc85b1086 0x2a820ddc1a91c6e 0x7560fb8021074e 0x12041b58127153d))) (q (q (w 0x27944da875f114a 0x12642188a1f10e2 0xf541d3856301fa 0x25c0ea8865108e) (w 0x16cc3158aae83bb 0x1b4c24085b9024e 0x1fb44f283010ebe 0x214c25f84c110de)) (q (w 0x1f5440d800303ba 0x12642188b670936 0x211c1ea83a701fa 0x158c69781d510ca) (w 0xb64093873e83bb 0xc043af87170902 0x21bc3f689e511f6 0xf5440d84bf0982)))) (q (q (q (w 0x30fc1a241f590ca 0x2c4409386a10c52 0x2294240836b14ee 0x21c44f289b50ebe) (w 0x71c0fa8853143e 0xc69781dd0356 0x12642188b670faa 0xf541d3856301fa)) (q (w 0x25c0ea8865108e 0x10fc64388a4838f 0x126c2b182fb1b2a 0x214c3f6830d1036) (w 0x200c1f3821a83ab 0x214c0ea882d03bb 0x54c00441d58936 0xe3421f415182a2))) (q (q (w 0x7d62ac886c82a7 0xe241c381df0b79 0x26ba0fbc72f0d9a 0x1a3a108c14901ee) (w 0x18e4326887106a2 0x11440a484ff0a0a 0x8a45c286308453 0x1c002896f120a)) (q (w 0x8a6415814908a2 0x1c5dc879b0cf5 0x1fb425484510292 0x35c437883b1662) (w 0x8a410881490306 0x208c2f586368423 0x11442818211000a 0x1c1f280070292))))) (q (q (q (q (w 0x8462b084510292 0x140038c9b1269 0x27a42f442298ac2 0x1dfc406425d90a6) (w 0xa163d982cf0e4a 0xace2b982d70749 0x219415dcc471159 0x524114834085af)) (q (w 0x5ac48980d48637 0x158406182cd08ea 0x3940bd40c392f2 0xd2400380c315b2) (w 0x200a061c1490636 0xc340c688530192 0x2d1448940c98fda 0x30e12580c30192))) (q (q (w 0x30c4068c4d1771 0x662061c149000e 0x3263f6885313d2 0x52406180bb1a01) (w 0x161443240c38452 0x524047818281ab 0x20ac5178b310ac2 0x42a047c2110186)) (q (w 0x12740f140c38dbe 0x219c3cd82dd07a6 0x1d0c42e84890a82 0x1b1c273889513ca) (w 0x21920a4c81b045e 0x1d9c34b416b953a 0x22940ca814301ce 0x21bc1c688031056)))) (q (q (q (w 0x249c09a81528287 0x2f417682f5000a 0x185c5eb820482f7 0x1f5c70c880d13ae) (w 0xbcc0d5817b0322 0x214c401882b05da 0x4d405e8b490286 0x244409380bf124e)) (q (w 0x50e0728005011e 0x5ee4f28743036d 0x130420d883b15e2 0x143c429857b0afa) (w 0x211c04f8505114a 0x4d4401808f01ca 0x18e431a41999222 0x25ec1ab868f0b06))) (q (q (w 0x38643be880d10e2 0x1bac0dc8eda8423 0x2e8c211890b1ac6 0x217410887d715e2) (w 0xf4c4328ad715c2 0x22540b3855107ae 0x10cc3d887430ebe 0x11cc3d989e509ce)) (q (w 0x27c035883b18ba 0x2f409380e5108e 0x14493882b017e 0x244409a8803011e) (w 0x50e0cc81431036 0x54c0fe80c30d05 0xe341f385a50f66 0x200c0cc814310a6)))))) (q (q (q (q (q (w 0x49c49381351056 0x23c42380051222 0x50e00785a48187 0x157442988a505a6) (w 0x77669281dc8333 0x158c0cc881b1692 0x2f409a855d10a6 0x2f606180e5011e)) (q (w 0x3b140ccc06d02f5 0x211c04f88a50a0e 0x214c2b1883b011e 0x39405e87f910be) (w 0x846061855d0e8a 0xa1c24e819902fd 0x27c3d987630422 0x158c41d808f108e))) (q (q (w 0x2f43fc885f10a6 0x30c2ae874501ca 0x30e0e58c2c817b 0x63e452818f01cd) (w 0x6662858cb30a45 0x4ac0f888990b75 0x1c941918803071a 0xbec0f842118f66)) (q (w 0x214c4f4818e8453 0x2d2c11985fe859b 0x4bc4c9878d146a 0x219410286f31442) (w 0x10cc1cd839f15ae 0x2c4c50486e71506 0x1fb442989e90292 0x1d443d987630646)))) (q (q (q (w 0x139c3c489e50ebe 0x526169883b16fe 0x393c4e586390c61 0x524788886f0602) (w 0x2ec05c806d101a 0x27c0c181851d56 0x1ecc3d381350fda 0x23c42389e50ea2)) (q (w 0x2f45a0883b16fe 0x1924437414985a6 0x6a40eb80270b7e 0x21c42828d8f14ee) (w 0x4bc3c18a3502ce 0xe7c56b86f31442 0x1e6c37384330736 0x27a45898a0905ce))) (q (q (w 0x27c0a4855d10a6 0x1e9c3b181350fda 0x27943af87510f66 0x20ec5bf808f108e) (w 0x52616980bd1682 0x242c10386eb114d 0x5ec432841f15ae 0xe6c1ad843317ae)) (q (w 0x30a415b845f0f36 0x139c3c489e50ea2 0x106c76f41d7908e 0x12a424f886f02f6) (w 0x157474a806d03ae 0x2dfc0a487d70192 0x1fb404f8b411076 0x4d40478847017a))))) (q (q (q (q (w 0x37459f40c985a6 0x37dc2ae8853061a 0x2f43f680c3101a 0x23c42387b30e4a) (w 0x32440d89ef05ea 0x24c45a783208293 0x148c3fc8b7882f7 0x16742c1817b10e2)) (q (w 0x52442e835b13b6 0x30b417a81ab03ce 0x2f400289ef054e 0x32440d80f5026a) (w 0x139c44a87b30e4a 0x27a417341499076 0x5240c1883b0aba 0x206c07a8135017a))) (q (q (w 0x842064cb410192 0x32405e87ed01ea 0x8a209ac08f108e 0x2f43f687b30e4a) (w 0x4d440d80c91006 0x324477882a8193 0x21c44e688a4826b 0x5261868735090a)) (q (w 0x20ac04788470546 0x4d44f488530192 0x208c0a441d7817a 0x27a40eb8b7f08e2) (w 0x1442981351076 0x2f40478847000e 0x5820a4c0c91056 0x225c4374161836a)))) (q (q (q (w 0x10fc40d830b01ea 0xd041a48f491866 0x20ac0a380bd0fda 0x30c440d41d78192) (w 0x1fb40eb8f631866 0x3244158147017a 0x6da0ebc1490aba 0x126c24f857f0836)) (q (w 0x145c281d6840f 0x3244158147000e 0x1fb40c681490aba 0x11c20ebc803017a) (w 0x1fb4423809f040e 0x31fc03680d7017a 0x1d0c05980f71076 0x5242ae81d713ca))) (q (q (w 0x81e04780c91056 0x20343b68bd70911 0x30cc16e8b791d56 0x81c3d0834905f6) (w 0x3d440d88fb0e2e 0x15740eb80b301ae 0x32441581470292 0x1c00280bd0fda)) (q (w 0x215429b857c8193 0x9cc37441498aba 0x58c2c18d1d101a 0x1fb426384cd0aa6) (w 0x217440d82fb05ee 0x19fc0f585c5172a 0x1cbc3ba838705ea 0x2c54073876b0ec6)))))))) (q (q (q (q (q (q (q (w 0x200c4528a0b0136 0x19941a4836b1e92 0x1b5c5fb409b8c9a 0x1cd426f88710136) (w 0x58e0a58a108137 0x158c01e80af01e1 0x1c5c16e40af8b1e 0x206c406848911f6)) (q (w 0x206c17d87b501e3 0x309c32682ce83af 0x1b2c3178803031a 0xb642ce828b0b06) (w 0xe643da880d0912 0xbec0eb80d7092e 0x1c9440d885d0ac6 0x1de447d87170f66))) (q (q (w 0x29a416141d7845e 0x112c65d41eb8ac6 0x54404780090ac6 0x1b2c401415183d6) (w 0x81e3f6818d03d7 0x10fc6be81491ec5 0x12dc3da80b3164a 0x81c3f6886f0616)) (q (w 0x81e25f85630982 0x2c3a0ebc02503ad 0x81c0a88211812e 0x8a60c88802840f) (w 0x214c1f3882d0619 0x26d436588a48467 0x211c1d68bd310ca 0x125c218885302a2)))) (q (q (q (w 0xa9e2b18495040e 0x21945b988a51369 0x16c142880d0692 0x206c4c282cf0e5e) (w 0x211c437807911f6 0x17cc312867c850b 0x219451b821d0bee 0x26d448283d107a6)) (q (w 0x1994218896f143e 0x26c56e88710a16 0xec41d183bf050a 0x214c4238009054e) (w 0x10c422780970466 0x81c2b18497092a 0x23243f6409b82a2 0x26c0e3854b03ae))) (q (q (w 0x26e0a88563092e 0x126c2b1821b03d5 0x8cc42981510136 0x744247409b840e) (w 0x126c24581c78922 0x12fc437898501ae 0x206c04d815103aa 0x24c07687ec83a3)) (q (w 0x35c0a8884710a6 0x1ed4406881b0136 0x54404b85630af6 0x26e04d80ff03a2) (w 0x151a0a8c56309f1 0x157464841d18abe 0x75e2ae8eaa83ab 0x343a0f5c55d1875))))) (q (q (q (q (w 0x183c52e4145828a 0x44e3468112840f 0x2f42018c0170061 0x1954274421b8ac6) (w 0x58e0018162850b 0x3ae2153c0070ad9 0x18ac57f42b78aba 0x3c6a161c5630b1e)) (q (w 0x1a8c63c431b84ee 0xc7e54b89330622 0x2cb2194cca71bc9 0x230c24789e50c32) (w 0x261a180c30101be 0xa740d4433381ea 0x344c5d38b3305e6 0xd5e35580030392))) (q (q (w 0xd663f9830b10ed 0x1fb446785631d41 0x27c07080d91076 0xe341a586bf0d76) (w 0x104197409f9056 0x1e641d940d9865a 0x1f242c2834d112a 0x1c7c32184e7045e)) (q (w 0x39a1aec86506ee 0x1d243b3845f1bc2 0xcb21b8c7250e5a 0x1b1c3668e5d06fa) (w 0xcb6149822f11f6 0xdce1b0860b0c85 0xe8e3f6835b1405 0x3ad21d2c9431035)))) (q (q (q (w 0x2d4465843a98d56 0x12ac1b489b8875b 0x361c45d88df0d3a 0x345c5ef43bd8396) (w 0xf064758846877f 0xafe16582bf0c61 0xf165a08563189d 0x158c1d785a103d1)) (q (w 0x12dc71a8ade83d3 0x8044ef43c98ac6 0x1b341978b4b03f6 0x62c404432f91f6) (w 0x25c2be43cf8fb6 0x201c0c587d887a7 0x318c5498ca08317 0x214415d882487af))) (q (q (w 0x21453480968577 0x158c2608514810b 0xf8e2b1866287c3 0xf963ed819d10b1) (w 0x10c438a83c308e5 0x60c0938b2f10a6 0x2a1c07e8b9b0ac6 0x31bc15d43ed80f6)) (q (w 0xaee2b1881b0d52 0x46c0d48629048d 0xaec1788a5505e6 0x158c042854b165e) (w 0x2a1c00e806d0006 0x198c40687d104ee 0x2a0c2a240858ac6 0x12041ea819d0e32)))))) (q (q (q (q (q (w 0x158c12a8b2f0862 0x27943af871500da 0x20344d188fb0e0a 0x11140a282468577) (w 0x152c08d81a90c52 0x29541798d2304a6 0xfb404282bb05e2 0xf845438b9b105a)) (q (w 0x5403d8999000a 0x3f40c18127003a 0x102c35240858ac6 0x2ce408e872102ea) (w 0xfb40658b3706da 0x131425d84c1150e 0x3f404281a51546 0x1262042c01500f6))) (q (q (w 0x46e2b18375183a 0x5d63e9819d109d 0x3f42b18085030d 0x2141938b78810b) (w 0x91e2b1857c810b 0x9b413781ed022d 0x149c034857a822f 0xf3c2d5818a80d3)) (q (w 0x148443c8d7d0802 0x158c2bd857f0a0a 0x824132418b8fda 0x2e440c584b7052a) (w 0x3b42b180ff00d2 0x3fc03489411aa2 0x158c5c88d5101da 0x23ca034c08511e6)))) (q (q (q (w 0x214004418b810a 0x263413241ed9362 0x2c02129c1ed119e 0x233c2938b8118d2) (w 0xa560768b9a84df 0x110c0c5826f04a5 0x65a034c56300d2 0x1a40f68295131a)) (q (w 0x3b42aa81808317 0x158c0c58aed150e 0x23cc03489b1010a 0x25043784069810a) (w 0x1a406481548303 0x2bb407685630306 0x62c03b81868317 0x158c57680ed150e))) (q (q (w 0x220f6c3c50317 0xe2129cb35088e 0xe604a809903de 0xe5a04ac08516dd) (w 0xa1a0f7c563135a 0x2a4404a426f8786 0x7b40cb80ed0ac6 0xf5c2bd418b8316)) (q (w 0xe5a0f6c563136e 0x3b403588b708ce 0x15ec0f682650ac6 0xf220f6c563136e) (w 0x24260813700c6 0x21429c8b410b02 0x15fc260826480c7 0x18c42a42958ac6))))) (q (q (q (q (w 0x158c36c4063852a 0x14e40f64295919e 0x4dc7038045052a 0x18e0318563012a) (w 0x1340aa80bf00d5 0x99407688c90306 0x62c034856300c6 0x2141298d7c80c7)) (q (w 0x158c260857f0982 0x2562b183d280d7 0x63440385ab1011 0x91c2828e351282) (w 0x2fd404a84bf0292 0x2522035c06b0fda 0x35f4004856301ee 0x1ac21489b7010a))) (q (q (w 0x1a6031818b00d2 0x1ae3f6818d1005 0x62c0318069056e 0x2544f18b34812b) (w 0x158c2148d7d136e 0xe204ac0630316 0x15fc25e89b700be 0x1dc042856308d6)) (q (w 0x62c0318069012a 0x17e06480088073 0x18e378837d1881 0x2b72034c0bf08b1) (w 0x158c24c4095898e 0x123c1a4833c817f 0x3fc40d80d718e2 0xbec2b180390306)))) (q (q (q (w 0x158c0c180ff1036 0x268c02780ed0fda 0x52c55e81850306 0xe43da880d0ac6) (w 0x214381803881ef 0xe601c823301ee 0x28aa042c601115d 0x58c3a240f79646)) (q (w 0x4e475c8a410d56 0x244c03f87448293 0x254c0a480091ada 0x1fe43a241498272) (w 0x343c31041558306 0x32c3df816d02c7 0x2d6c00b80590352 0x1d14007879b10b6))) (q (q (w 0x3dc0048eb900ba 0x55406b80e501d6 0x47c22a40f791ce 0x216c5638bef023f) (w 0x1eac42281cd0b1e 0x1aac3a28357001e 0x374c03d8b230052 0x3dc001800501d2)) (q (w 0xe408f40f78292 0x65407b8800823f 0x20ec2b287ef0e32 0x10c37740f78072) (w 0xaac63040418082 0x1861ce80608087 0x2b7449d85c30a51 0x86451983828293))))))) (q (w 0xb7c145861a8317 0x205a0f6c1b512f6 0x1b52119c813158e 0xfbc231842103c2) (w 0x1b4c248822d057a 0x1f2421f84850ade 0x214c048886f0616 0x247818a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(6,12619077197077225750535),(7,14966767705),(9,130868802688602808906743815),(11,15503974515),(17,15503089710),(18,896319142465953906),(19,1121518917392867442),(21,1826902),(23,5132066194593862289307869608345714),(24,9187537021628348547247),(25,9335047882586253582369),(26,549711876442984031727257051178),(27,544961395582771217),(28,1761313),(30,76171514168235261365592097),(31,70730646954152291147341926),(32,58830448975883),(33,234214121812410383),(36,846770748727132299),(37,5132066197616435137813964433817752),(41,842272646657949843),(42,481935192605786129),(44,579423646459686124598093619339),(45,1441218405239021600),(47,1130630),(48,69521499733040088539127879),(49,4243016879569996300310),(50,104576695600647841765367834),(51,5111781309412621797995152076537970),(52,981901281160552563),(53,10470228001),(55,1504258905759424519),(56,1008885487878471712),(60,9150621010532305518689),(62,53199193202678539496857735),(65,71032619992485685657419890),(66,9335174026811630264434),(67,136354476056665),(68,31608697295080418924138855075098418329493780447238),(69,968374536943911051),(71,1794195),(72,14966521945),(73,3579078208105467813910),(74,9335174018564957085810),(75,121510666362994),(77,14429937778),(78,1540279456911474758),(79,3772961483731108671101981778067462),(80,12986944724889504055321),(83,846853145309220565352855535686),(84,75264635318068610969821394),(86,34457448261756137867935784),(87,616564870211073529184200171553),(88,463919145969704985),(89,123707608768662),(90,981870487183949856),(94,1253523),(95,118211594469526),(97,1040432130981781618),(98,15032655897),(99,12415631392),(100,147),(102,16911933499),(103,120409073827982),(105,8338914727845095194738),(106,128650578813027),(108,1414163272303001611),(109,7932937721842857205875),(110,571992981289442167267673890848),(115,1585320401323098144),(119,6863013050369298194547),(120,1035927981530742806),(121,8486344547653704138899),(123,128649974784033),(131,1035951070067343393),(132,1116978479159509025),(133,47189460052425859396275059923991371802),(134,559614792110191595643278082162),(135,626472923997180124048473301106),(136,1134960438518939680),(137,8080520683831348519046),(139,8781483443984602022030),(140,124257498996850),(141,8043748798918967836787),(143,65894242384129611611045921),(144,47834259308566),(146,37056652398461499514409126510363525234),(148,8486502173640662081680),(150,12987052816778589241376),(152,86321730297995),(154,1761427),(159,1017933924591100018),(160,9187496482082192269426),(161,1004402782931525724),(162,995415378645115026),(164,9335174024612539990130),(168,1017936123883069554),(169,102265050824736),(170,84672664223889),(172,114852565094406978030247963),(173,58829979648070),(174,8486322008206633984042),(175,95667175784480),(176,93696215596118192817561625),(177,66801195277998635521032306),(178,1121499123834781831),(179,1558296054712582170),(180,626472919716927443170583044121),(181,1504330924509757454),(183,240187873930778820818529165338),(184,9003029044096224927858),(185,581900131001166700160738517107),(186,1035951069262037025),(187,29319845736440270149992480),(189,76472896852210410891444338),(190,8486322012607297814575),(192,76169189527141825707958298),(197,9187537013379595411631),(199,12987489698382399414360),(201,707149263667282054),(203,123155504037921),(204,37782510941179011878289440),(207,1139513521673158810),(208,1558296054712647754),(215,1139513522344231051),(216,13208413748962376736809),(219,100948663637102303664816142),(221,9334894775044209459368),(223,76171514168235818436411425),(227,63473070155292609173970966),(232,986407080079573106),(233,569508639874179046496250413171),(234,123707340308633),(235,123706803437713),(237,6125540257300004097690147737665578),(238,9150593986737598595169),(241,472926894779105337),(242,562982392705581081),(244,139103322169489),(245,139104932864208),(246,886458763679773548573985464342),(247,968390482211733654),(248,1441184320109912089),(249,9334597490184164933664),(250,123709756219537),(251,1072090530620873365907048841248),(254,53330273763357),(258,128655343083563),(259,71032915280008501645238386),(260,123709823811729),(261,6491148537296380845983871753633824),(264,1013429777423065202),(267,71939720181062681064784010),(269,75263971167721363864731762),(271,1396207703839670327),(275,70729097265501268822294642),(276,10469253137),(277,12618090917005437362198),(279,420),(281,69521278227975674916429878),(282,9150580471538992431218),(284,842273197621600371),(286,1826912),(287,1058472918575865970),(288,5132066197616139823258006413705330),(289,11807051250632135983136),(291,1117015867856715801),(292,136351656149024),(294,12323460922484428496913),(296,130872972157180921396854798),(300,75264671999860084890083478),(301,1139534413333504153),(302,1585390228499267676),(303,56523739202121217682391154),(304,122058341474443),(306,85772108693537),(307,792729753094529159),(308,123709487816849),(311,871585958026972422982915981345),(317,1441218403963764753),(318,1918682085339255078928),(320,981870487184015392),(321,1585320401323032608),(322,9335034403676094898290),(323,1585320401323098192),(327,517967839459205205),(331,1139539361203134578),(333,100617461899411),(334,100617462112370),(335,6457139642003507781767),(336,102816485367922),(338,102816619585650),(339,67102319775117888913080459),(340,102816350888050),(341,213858165866511),(342,819754100241612915),(343,5132066189152294008878099034480755),(344,9334894770645156020338),(345,6936868843000473018281953585455155),(348,7626485627222915987498670978637868),(351,115461137539186),(353,70730536237639808068935794),(354,8191340775255485587591),(355,71032878246906568029356166),(356,118209782194321),(358,12987516754069185331352),(359,1117019163639275552),(360,1035891142321438807),(363,1053874751619325966),(368,321),(370,96722847061618768717742112),(371,122603264737367),(375,100953940049995807583232080),(383,569519521498012310903213572211),(384,4464630028179209642009),(387,30789479956497),(388,121510666264714),(390,10201341985),(397,166029410254865),(399,9187460451086150049906),(403,14429593735),(404,517972787999858726),(406,4243016879570600337430),(407,18136064257743956060880902),(408,940939013525403961419945697309),(409,1035946124077326450),(410,9335174026812032729202),(425,11585118260682304167978),(426,14020088509751536082989),(428,1135043455740772409),(429,15435751495),(430,70726403662495960820744224),(439,8338910223695779127410),(440,6511203194343999572902320936321046),(441,563003281882980378),(443,66524144861216),(450,175925887434800),(451,175925887434784),(452,175925887369248),(453,175925618933792),(454,12483526717),(455,186372858675272),(457,1121522765482598514),(464,4243161010154053894150),(465,12618608857902633115703),(466,102266796138547),(468,8670987650766634082443),(470,1040432131384664214),(471,139103322177681),(473,61484056214735868180390658298861772844),(478,5132053814286738114255057516355757),(479,8670987650769452654765),(480,1504330933032501262),(481,9298140877039728304161),(482,14429692049),(485,37055922226764007897150365405751165062),(486,8043483056850581782560),(492,1630361895557357579),(494,123709756645515),(497,981902925864427635),(498,1135030261064368161),(499,15033663521),(500,9335052420824926757018),(501,1630361895557636173),(504,563012631691485213),(505,702645114417979425),(506,871585958027008451779867836448),(507,1116976276981907488),(508,1058460825155879027),(509,74961924229805188339589286),(511,1139534413333717165),(523,183623811121166),(531,981863889644150799),(533,4612231007314721300560),(543,4026990624),(544,15906463915),(548,120410819158130),(549,120410953375858),(550,1035948325248360595),(552,120410684416114),(555,963886882650996851),(559,1540279456911474710),(560,563003285641232413),(564,65289816381322892860866696),(567,76473598008653389695246451),(568,517963990832963606),(569,50583642456090),(576,1558295504352788506),(577,68722698223645),(578,53332488683552),(579,3579082729847909646368),(580,126456051392551),(582,563016481593032760),(583,30790016974870),(584,66528238829624),(597,8523400165387843002538),(598,1837521980254421017),(601,1117015867252736089),(604,123707340333203),(612,9335106467317513691281),(619,1585333595798208585),(621,74961702850856957110714520),(622,83016886444082),(624,871610736541923761314897461318),(627,424),(630,517946396431958042),(632,1099002568859426930),(635,481918149437308975),(637,68723436568618),(638,183624683593798),(640,67103463626397585247453299),(652,8634098644228005576842),(657,1441220604195176480),(663,75264155639667351533183090),(679,139100771664029),(680,1558304301117038618),(681,76473745587107379573063794),(682,80274080784518),(695,53332220182560),(697,517972787932479526),(698,63779392733266),(699,53330005327897),(700,1121523313090437255),(710,129208120270962),(712,15436898419),(716,36574249231379233228668934),(717,108205650081569638412247110),(722,85768417280088),(723,100953940049995807582715918),(733,32989308665882),(739,63779392602162),(743,1139544860908814445),(745,1121515066619011186),(748,9298276030114096889970),(750,11807033199947459985440),(751,12987070831177165439005),(753,2213825487468602114080),(765,139103120613533),(766,4021867631414115401768),(771,83568722632727),(772,8744810645413869043827),(778,139102986379445),(779,2176927492972508094490),(782,1121499123834839191),(784,115461405974642),(787,134705409581170),(791,134155586650226),(793,27808651491857247890653213),(795,124258908258418),(800,842273745229897842),(801,4026925088),(803,69521425950599285541626006),(804,7626493056676983223126425174900808),(805,921139219441970303187357696050),(806,139104933027954),(807,136905641074802),(808,136905640812658),(809,6936818041063652671602),(810,139104664068210),(811,1139547609620979900),(820,12550856879),(821,1058448728514551943),(822,111829881547431942942285874),(823,544988887132012576),(824,1693419988130136120),(827,9335174024612942643314),(833,53332421509149),(837,9335043359741414146080),(840,68726725247035),(841,123705595469969),(842,108205650081569638345097286),(843,129361814882669232803545114),(844,120409074057386),(849,116010826260627),(851,26391433527334),(852,463901001410535438),(855,8634076146022420242579),(856,563003285842821152),(857,1139547610358931637),(859,1058470169796796589),(860,123707676123293),(861,213856219643910),(862,13651153631026661179442),(863,213308745809960),(864,8523233532751855820915),(865,224851335921670),(866,224853617901608),(870,3547451),(872,1134973634269085752),(873,66527433523256),(874,3099395317540793450536),(875,121502545149984),(877,3186971),(880,4665404862538723675837768451358734),(881,3514653),(882,136351656902713),(883,1585320401255989325),(885,3187043),(886,129205167079563),(887,58830449360938),(888,517946946456313882),(892,122057535963271),(893,626464158805286995980201558130),(894,12987070831177367224352),(895,1116992773615460380),(896,463901001343385614),(898,3547439),(899,1139547610359202005),(900,118209782169742),(902,3383607),(905,138554371711148),(906,981863890114265121),(907,3547447),(909,118209245290641),(911,68723436552224),(915,1040428282691068039),(916,103371644061172647422779414),(917,1071959527732404363),(919,3547457),(920,1441220604195176496),(921,702645111263821912),(922,563003285842886688),(928,3481935),(929,3514703),(931,1121530461929537689),(934,3449175),(935,1035949972368244883),(936,3514711),(939,3383643),(941,71939572589096243238879400),(942,12683968544),(943,3514715),(946,9298212941230567546955),(947,3514721),(948,1058472368484507787),(950,70729060313450380912541810),(955,950359589014364275),(956,3449191),(958,139103321661585),(962,12684034080),(963,3416427),(964,3481963),(965,1121523315976364201),(968,8486326530506415587471),(969,139104060407989),(970,623997043918442713819720876147),(971,623997044066183301240246247457),(972,3449203),(973,56630755123222),(975,11878760480),(978,856725237389530740534217719834),(981,71939720181062681064751242),(982,1441184320109936669),(983,50031738830877),(985,413),(986,14429937839),(987,12765583798203610259485),(989,1139547610627408053),(992,563008783400542234),(993,16040910894),(995,702640715096104976),(996,3758489632),(1006,930978063257944152151251673116),(1007,32342123342433154566053902),(1008,981870490875019297),(1016,100616992145561),(1019,1008908581581832225),(1026,8670811987839701573747),(1031,1121525515335147634),(1041,842271545871089778),(1052,1117015862554853409),(1055,1441290429693034528),(1060,14429913271),(1071,15033565265),(1081,12618117938603604238358),(1082,1139539363686424690),(1085,16643465271),(1089,990878239617589387),(1091,8670811988389457387634),(1092,1058448728514699406),(1093,4243233054552609906714),(1094,1076463127560872050),(1095,76473192009125538680750227),(1096,6899911046515867697290),(1098,3481959),(1102,53332488618016),(1104,91277847448039477437923375),(1105,828762948495417479),(1106,119857237205085),(1108,517964540790104090),(1109,10469482555),(1111,1139547610761887858),(1112,1396182408629731366),(1113,1008927827197239452),(1114,12148154512),(1116,824258249557745814),(1117,139104596893867),(1118,3874275662226906292268),(1119,15100723342),(1120,981863889644036125),(1122,604181540218852525506794217586),(1125,981870487184031777),(1126,73752739570232999381983283),(1129,69519949891250188288655407),(1130,13872496536165609562167),(1131,12765664862997775466522),(1134,3416379),(1136,121510397894811),(1139,10537361542),(1140,139103322218696),(1145,14698111110),(1146,8486524694388450672815),(1147,2029358041783033077782),(1148,1071983716652630151),(1149,432),(1150,1837521980254511180),(1152,15705268371),(1155,842273746773524594),(1156,1117015865104793657),(1158,15503990959),(1159,122057535996043),(1162,1139547609419415666),(1163,1558330689396105298),(1164,84672462856327),(1165,968376736503914610),(1166,2892079),(1169,842269349062525062),(1170,102814740201606),(1171,12550627462),(1173,968370137488081042),(1174,999901933358727307),(1176,1139547610090455154),(1177,1121511768218574962),(1179,71939572589095693147291782),(1180,995412625906122888),(1181,1139547610493419634),(1184,138550948626493),(1185,102262299353139),(1186,8634112177563386011744),(1187,116560246309013),(1189,9335151500564874297500),(1190,1135030266030686301),(1192,94905289007702009469853725),(1193,84672664182919),(1194,117657945514073),(1195,32438814507037),(1197,8486484158686758821927),(1200,896339319089546933522122850346),(1202,5030619483347772706353516765315186),(1203,16040878255),(1204,8191183131674328252530),(1205,3416435),(1207,416),(1211,9150233609146070204432),(1213,13208332681419566800943),(1214,1071985919098314891),(1215,76170997623372407459143850),(1216,11806461172968749006865),(1217,981868287690743863),(1218,16644489273),(1220,1445686270402904086),(1222,14698029195),(1226,1040432681274458250),(1228,122057535987847),(1229,9664061455),(1231,122058072793223),(1232,118209782104209),(1233,9664077871),(1236,8154379716068944035988),(1239,986406526230118514),(1242,58830046847058),(1245,136904298930380),(1246,8634076146022420430995),(1247,136351858401432),(1249,833264349032538255),(1250,9335110970919087186035),(1251,940931153109909574209830871072),(1254,139100771729565),(1255,129205234262155),(1256,7896026202252887867535),(1257,549711571813366815253273509910),(1258,1914056233065988110),(1260,76171514150219770190430323),(1262,139103322177693),(1263,17833685210871661313736710),(1266,428),(1267,122056126636171),(1268,123159664853081),(1269,9003065053099081228402),(1270,1040451924875460722),(1271,101167351881842),(1272,129665780637790831972638742),(1273,9150598492536249622680),(1274,842273747041992818),(1275,123709958095049),(1276,139104060383445),(1277,824258247879999602),(1278,124259109585010),(1280,842273745968218226),(1281,12618117929805699014681),(1282,123707608735891),(1283,1139544861244612796),(1286,8154384215269987958920),(1287,1121499123901980838),(1289,9334894774494520754291),(1291,6936818045460558168178),(1292,76473192153242926384005267),(1293,12987052816778924843040),(1294,8633923006042299809964),(1297,824256599686324359),(1299,1441220603993653277),(1300,120409141239986),(1301,120406322323590),(1302,27506272503542194532073478),(1303,14698340499),(1308,1139547610090717298),(1309,1099002566443196530),(1310,14698127502),(1311,139103322202320),(1312,84672462856331),(1314,1040433780785995891),(1315,1585333595798052896),(1316,139103322112157),(1319,1139544860908806312),(1321,1040432130579177622),(1323,9335174018015335997554),(1327,1008908581313396769),(1328,648596970684858415),(1329,1558361475721682970),(1330,76171108344370895630467244),(1331,1121530462130856089),(1335,9335174018562608398450),(1336,1139547609687761010),(1338,139101979648157),(1339,1139531664151781490),(1340,9298275974030614200352),(1341,1540287703315832914),(1342,1017931725567844466),(1343,8781708649256550039720),(1344,1121520564311597170),(1345,15772475614),(1347,123155772473377),(1348,1135044009322422387),(1349,15054128499941815549984),(1350,69520134538887693346193522),(1351,53198934853679317580349574),(1355,1121515066753458290),(1356,8670969634721743126733),(1358,1504261105521393678),(1360,1058472919313989746),(1362,9187518983037966016687),(1363,1139547609419292786),(1364,481918149437284378),(1366,74961702850856956573450384),(1367,8633918497494601515146),(1371,6899906538517992513686),(1372,1121530463137374361),(1373,15101264077),(1374,123705394077835),(1375,1053958323832209555),(1376,111834272426527470155358258),(1377,136904298914000),(1378,76472749431392302233903218),(1379,517970588104065111),(1380,117276946601783268303298598),(1381,463903200903553035),(1382,11437373171306787553299),(1383,1139544861848600785),(1384,1139544861848600780),(1385,103366643826845),(1386,224858516987944),(1387,3210111812980367835146),(1388,12282159242),(1389,1630433372470599754),(1390,1139547609688113266),(1391,67103500510853794400239756),(1394,1053937981860438159),(1397,4612167936026800947247),(1398,123155772538913),(1399,981886983818403975),(1402,9335169523761758806131),(1403,76473745587108477003858034),(1404,4766938252561950457015919296176242),(1405,12765664863547799822410),(1406,544988887064903712),(1407,8523395679382683443335),(1409,15101264080),(1410,579423041849184339849221587059),(1413,71031291772857637833588850),(1414,614085967374930066595136536608),(1415,15101296856),(1419,27506272508045244336586758),(1420,1441184319908610073),(1424,1058472920589369458),(1425,14698127495),(1426,95667175751712),(1429,138542424932394),(1432,14698094739),(1436,139103053611165),(1441,6936818041062712983666),(1444,1121496924475826326),(1446,9335065914029274144883),(1449,8191327264457341853834),(1450,120960977551514),(1451,1040432681274695833),(1452,71939720181063231424790694),(1453,127005338443921),(1454,122058408681626),(1455,1071983720075436198),(1456,76473192009122789901680778),(1457,6863013045421294633075),(1460,1139534415481356442),(1461,8671010163816297185394),(1462,6899902032168378056819),(1464,999895335081001099),(1468,10201727009),(1471,100065759387671),(1472,15101296841),(1473,13208904638572242853935),(1475,846825948315481241548315213846),(1477,1666466566462398514),(1478,118761685926038),(1481,9298276030114432434290),(1482,842274297670320242),(1483,65289816507438526236926088),(1484,6368825186185023938097789209231366),(1485,14698127510),(1487,1121520564580032626),(1488,6899902034917157068915),(1489,1504258906229702670),(1492,139104932864145),(1493,136903762043084),(1494,8523395679932774801543),(1496,136903761952921),(1497,8458391237142673787398800298926106),(1498,103372345069028722682322966),(1500,1053962723422060682),(1502,1139547610493149365),(1503,1139539913106481325),(1505,15772377263),(1506,6936818044912748806259),(1507,1062978718233084019),(1508,569508639874179046496250486899),(1509,1058448728514576526),(1510,842266599142613106),(1511,968376736504135827),(1513,15772475607),(1514,1116992773346951200),(1520,846779546565165170),(1521,1139547610761625714),(1522,76473708729631534216478835),(1524,1139547610493157490),(1525,1121511768487010418),(1526,846779546565034098),(1531,1139547609687883890),(1532,15101263965),(1533,8338910223695174844530),(1535,9335174026812368273522),(1536,76171514150199426742018163),(1537,76473745636648624875774153),(1541,14020088505352482938909),(1542,36272091640008665385730100),(1544,6863017558368448749683),(1545,9335110950026084720754),(1546,1121520566325100658),(1547,9187537010630480781426),(1549,1044962120431878259),(1551,1121523315305160857),(1552,1121530463137489065),(1553,1103481976277581939),(1554,96723215973965194959642656),(1555,1441290429693100064),(1556,12618090910408166268950),(1557,12618090910408166268998),(1560,122058072866963),(1561,32989040082969),(1564,589328978649876424613101191302),(1570,122058072858766),(1574,1058448728716075162),(1576,37782510941179011878223904),(1578,131407344877615),(1580,131407546204387),(1581,7748434218219788238904),(1584,213308745850927),(1586,9597673518),(1588,549711876185148496196490444952),(1589,102816485294234),(1592,4026990640),(1596,981904030141407378),(1598,1121520014421336178),(1599,123707608768654),(1600,1630361895557619754),(1602,1040453572062797962),(1605,9003069580891253350514),(1607,103366643761299),(1608,122058072866969),(1609,15101288605),(1612,12415533088),(1613,98416425255046),(1615,71939720181062681064857742),(1617,8486502191235264069775),(1618,1139531666031222972),(1623,11437499272096421175334),(1624,1040432681274695830),(1626,9335174024612338540658),(1637,11806479189566281744401),(1638,120410684416142),(1639,139102919409821),(1640,963870386017198219),(1645,10268893322),(1647,1504317181419773966),(1651,1008892086827352125),(1652,15033565217),(1656,824256600088977543),(1660,11745247375),(1671,995415378779332754),(1676,96217603424395),(1678,15772401839),(1679,833262149740863630),(1680,1008891537675518010),(1682,136354475982937),(1683,118209245290631),(1687,15503966383),(1691,71939572602610340723024042),(1692,8486466127797655748697),(1694,8302034744999134077076),(1697,968374537145409671),(1698,8670987648018593210506),(1701,9799082127),(1705,14429905050),(1709,76170628670473785845645468),(1714,1139544861848338604),(1721,9298172445126194438300),(1724,788223404620783751),(1726,123709286916241),(1728,1071953480082710663),(1737,1139547610761617589),(1741,9187460452737296728210),(1742,15638143161),(1743,13355929156955920621615),(1749,891813343278465159),(1751,14295900304),(1752,8597218688323234226386),(1753,1071953480082833547),(1768,1008925627905581208),(1769,122056059527303),(1775,10201538617),(1783,119860794843274),(1786,101167351849095),(1787,122058072891539),(1788,9187577528183787217046),(1794,122058140213395),(1796,122057536020619),(1798,123706803404945),(1802,828762948495360138),(1804,122057535963281),(1807,14698274955),(1809,15101296848),(1813,1035946125889290374),(1814,1013430877135913114),(1819,842273747646120104),(1826,6899906541816393212043),(1838,11437499272096421175318),(1839,136901614297260),(1843,824254950418882710),(1855,5111721883152100232445456947511441),(1856,1121520016770400409),(1857,136904298659993),(1866,15100756110),(1868,96217603448967),(1871,1441218407722090521),(1873,122058408681629),(1874,98967926202513),(1876,6863017558368784269427),(1877,122057535996049),(1880,122056328028307),(1884,122056327962763),(1890,86321931640974),(1892,1013431976446296209),(1903,1121520017173250205),(1905,110025605586145804856688682),(1908,950361788171845811),(1914,85221950218374),(1915,11585037196439035723823),(1924,299616854461565931802300153900),(1926,103916131229862),(1928,1121520017172832401),(1936,9298001285247925452954),(1939,1071953479478657070),(1942,981904030141407387),(1948,9664471121),(1950,75264635291046463315312792),(1951,8781492448434943303822),(1956,139100906021032),(1958,101717107900569),(1969,16912711741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a129cbcb1019 0x97e12f829586ce 0x91e3f6855d048d 0xc446e886a31b35) (w 0x91c2b18a971266 0xaee2248c14856f 0x62a15ec563063d 0x2e7c2c78c4d1e5a)) (q (w 0x62e2b182a117d6 0xc46015809105cd 0x1854218850502ed 0x374437d4177857e) (w 0x2fa448a8f3d0b86 0x69c048856302ee 0x20020bbc2470ca2 0x141428683d514ee))) (q (q (w 0x203c048848502ee 0xbec0b44177848e 0xc440488177102a 0x2440884169848e) (w 0x117c466848e82ef 0x1d4440a80df05f6 0x5a40bb431f93ca 0x194415b8027063e)) (q (w 0x1574188802b048e 0x20320b4c8470122 0xe2c13884ab01ba 0xbd43b5872f070e) (w 0x22ec2828f3d01ce 0x2442b1864d14e2 0x193402542b7848e 0x21c2025c2470ac6)))) (q (q (q (w 0x214c0488735056e 0x91c01381a90aba 0x339c1458ad2856f 0x10fc24788250692) (w 0x216406f82fb03ca 0xc740258111102a 0x15740158091056e 0x91c188802702d2)) (q (w 0x1b5c538404b908e 0x12a088c2470122 0xe3c053404b8ac2 0x1d0427e85130842) (w 0x139c242856f0e9a 0x5a61ce80a7845e 0x5dc4198843109a 0x12c08880910ac6))) (q (q (w 0x91c01382bd0352 0x5de2b0823d0622 0x12142828a771149 0x2c440f423d8122) (w 0xade2b1883b10c6 0xadc39a81691085 0x20ec048823d02d3 0xc4402581770ac6)) (q (w 0x8f418f8840847b 0x158c41d80910ca2 0x5dc2ae82470622 0x2440888168847b) (w 0x6a402581771076 0x91c0138563047a 0x2c440a41118622 0x2442ae8111109e))))) (q (q (q (q (w 0x158c0bb883b0096 0x1574062404b8ac2 0x1d34394404b8096 0x246119822f01be) (w 0x14a025c04b0fd9 0xc5c5524053827a 0x5cc0758ab68163 0x1584062c04b0002)) (q (w 0x25f452082888223 0x3ac73386ab0752 0x6a414d80090096 0x3bc02580eb1cce) (w 0x400b8591077e 0x3c17340ef8096 0x158c41d80ef027b 0x1adc08841698ac2))) (q (q (w 0x1644025800102d2 0xc4c6084111802e 0xa2c33641698096 0x128c0d488691172) (w 0x40b485631076 0x96453341738096 0x20ec563849b02e6 0x25bc4b5800102d2)) (q (w 0x5a6025856301d6 0x3d341ce85850d29 0x1de441d8169108a 0x12c2b180eb045e) (w 0x3aa4157879482d3 0x126c69283171692 0x69c17385630096 0x12c075883b02d2)))) (q (q (q (w 0x5a62b18561007e 0x1aac44882f505c9 0x5ce0258ab7041a 0x158c69283171121) (w 0x5ca0bbc04b0002 0x5a455b81a70e56 0x12c00086ab01d6 0x44400b87b30e4a)) (q (w 0x4f441d411190a6 0x4462b18111027b 0x25bc4b583a51581 0x3be2b080ee82d3) (w 0x158407786b70189 0x5c2c8804b0002 0x6ac64f817e818b 0xe741e0857300da))) (q (q (w 0x20ec00085610d56 0x12c075811101ee 0x5c2b18561007e 0x3cfc38a40ef818a) (w 0xe741e08ac700da 0x2adc0d3872b02ee 0x1584075803f01de 0x5c02580010d56)) (q (w 0x3142b181111076 0x22201fc9e50e86 0x29422e86670772 0x15cc2cb85750022) (w 0x8ac56389b50cda 0x1584420839d0872 0x1d443af896b0ef2 0x27944b7822f0e86)))))) (q (q (q (q (q (w 0x158c41d804b020a 0x3144a28851109e 0x4f2008c03f002e 0x82a008c0110ac6) (w 0x25bc46e87b30e4a 0xfe0ac8064802f 0xbaa008c55d0021 0x12c0e5830f053a)) (q (w 0x45c65840658022 0x19546458296814b 0x3160088a7706da 0x29d459c8bb11969) (w 0x3be008804b14e2 0x1094516812f0f95 0x10ac26b800d020b 0xf544da85510dce))) (q (q (w 0x1c541f288390786 0x13c434f400d81ee 0x44600881190caa 0x19c53283910755) (w 0x1aac2c68af90222 0x1940d380110ac6 0x4441ea8ada80cf 0x253407b88cb0f26)) (q (w 0x3c2d282810a0a 0x466429896f0f0e 0x4be47d872f0485 0x4c464f81cd0011) (w 0x1fc76286ab02aa 0x18840b6413d8096 0x117c004843100ba 0x4f406b80e902f2)))) (q (q (q (w 0x20ec008807f1d8a 0x17602580cb0ac6 0x1ecc3b1800d025d 0x27943af87510e86) (w 0x31402e8853001b 0x19c4f287510232 0x12c0008065001e 0x45a02ec5631076)) (q (w 0x72c5ab80c319f2 0x19e008804b0d56 0x259457c81c116d5 0x19c2062c0110ac6) (w 0x1a0c31c88070dfe 0x15ac4a688cb1296 0x3c2d282810a0a 0x17403387b30f4e))) (q (q (w 0x466429804b0002 0x21bc09782fd03e5 0x174033800f1036 0x2209ec04b0002) (w 0x3b14393815580b2 0x2d6c03f8ea50352 0x6a20acc04b0002 0x16d40e081cd02aa)) (q (w 0x141c76286490b72 0x1b9c1cc839b00da 0x56c54e82870d12 0x3dc00687151072) (w 0x1d8c00786ab027a 0x27943a187b30f4e 0x56442f85631076 0x403380c50232))))) (q (q (q (q (w 0x214c02e80110096 0x12c07589fa801b 0x4140b7405d8022 0x10ac26b8a7b01c6) (w 0xf941e188730dce 0x1d443b181750e2a 0x19e41c87b313ca 0x3c42988a50b49)) (q (w 0xafc4d440c580ba 0x3b1449b845501d2 0x17843ad88b500fe 0x1a7429f853d052e) (w 0x195453b836d0222 0x69400885630d56 0x41602580cb00ba 0xa408f82bf0239))) (q (q (w 0xa6008804b01d2 0x2444181630091 0x1fc7628029126e 0x20ec355812f00ce) (w 0x314082881b0196 0x3402580010022 0x214c02e800f0ac6 0x1262b181dc8053)) (q (w 0xe74270405d90a6 0x15bc0ba871514f6 0x1d0c3d9876310be 0x30e2033c9e50ea2) (w 0x3b1409281a900fa 0x3c033807f1d4a 0x4c403e8192818b 0x21c033807f1d4a)))) (q (q (q (w 0x40758e670352 0xa42b1800d1076 0x1aac062804b00ba 0x3441d80010022) (w 0x12c02e80290ac6 0x121c429400d90a6 0x39fc0df894d1282 0x115408a86210f76)) (q (w 0x1eac64f80071482 0x2d6413888b500fe 0x133433f81710b46 0x194418c880f001e) (w 0x1aac0d380650ba6 0x158c02580010022 0xef40a14029801a 0x29c428280ef1166))) (q (q (w 0x6a402580010c9a 0x4400680270052 0x21e18b8b5680bb 0x3c062c94d0b49) (w 0x12c00080870197 0x1c2077c05d001a 0x17401e80ef02b2 0xc400780110052)) (q (w 0x340258001010e 0x17245f4402990a6 0x12c2e9831909aa 0x440068029004e) (w 0x3c13f8066807b 0x22ec08783171a6e 0x1aac326803d0352 0x158c41d804b0002))))))) (q (q (q (q (q (q (w 0xa4008800d004e 0xc642e4867e807b 0xa401384d50ca2 0x12c008800d0ba6) (w 0x228c4f7800880bb 0x1c6008804b062e 0x25fc13580af0f3d 0x37e4040820f0c4e)) (q (w 0xc5c07580711692 0x6a402580010d56 0x44006802700ba 0x50c01e89410052) (w 0x1c201ec03d129a 0x37e431383bf00b2 0x418b80eb1692 0x9c02e81a90096))) (q (q (w 0x16601e8011001a 0x9b476283cb04d5 0x19c03f8ea500fa 0x6a401e8059001e) (w 0x12c00086ab00ba 0x3401385631076 0x3642980290022 0xd9432a88c5149d)) (q (w 0x19406580110ac6 0x340258001034a 0x240a38bcc8053 0x440d4820d11f2) (w 0x294a01ec6ab0e56 0x2c3202cc04b01d6 0x2d6c0158a8710be 0x12c0008029007a)))) (q (q (q (w 0x69412f4029801a 0x189c6b2402b8022 0x17600889cd06d6 0x1ecc2b7876304dd) (w 0xfec007823f00ba 0x2d6c0e0805910be 0x4e4015803d0346 0x400885630052)) (q (w 0x902014c00d0096 0xae00880270c9a 0xa144a687970909 0x2c401885630022) (w 0xc60258001001a 0x3c018802b0189 0x3400080290162 0x31e42e9400f8096))) (q (q (w 0x12c2b18beb00a6 0x4e432940318022 0x3c01881a906ce 0x40088029004e) (w 0x27d2007c00d0096 0x12c1528cf1124a 0x20c44440298022 0x32a018c0110b1e)) (q (w 0x83439580290056 0x124013818b0352 0x12c00080110d56 0x23d2014c00f001a) (w 0x440a882a106c6 0xaa415885d88057 0x4414a81a8807b 0x14e74c804a8093))))) (q (q (q (q (w 0xc4029803d0011 0x4e43958049004e 0x1aac00780290056 0x3402580010022) (w 0x7da000c56110a6 0x1b0c3b9400d84e6 0x1574000400f8b16 0x72c1d680a48003)) (q (w 0x9e18581f08023 0x42014c0011a39 0x454140118c26 0x107428b82828057) (w 0xf62568a8a8063 0x12601883030d8a 0x1ab2025c0291019 0x286c43740538002))) (q (q (w 0x30341aa86c480b3 0x19645e86d280bb 0x14942378acf147d 0xd3c31940718002) (w 0xc94771407d8a1a 0x1b143c787a30c96 0x8bc3cc834b069a 0x7fc11885d48107)) (q (w 0x7840ec8328810f 0x161421f87c90106 0x35f45c084da8107 0x429d877d04d2) (w 0x2be1fe8ad0814b 0x350c178829d022d 0x2c608086110392 0x3163f6830b02a5)))) (q (q (q (w 0x191a065c49b0d15 0x8ac42540ef8002 0x4697410190c2 0x25604b8094820b) (w 0x2160428bab15b9 0xc540de848b05e1 0x43e56e8a6f1472 0x14ba082c1051019)) (q (w 0x2a845af83970892 0xf7c5908009039e 0x4fc5408a7f07b6 0x446307858d0f16) (w 0xa651c80290b1d 0x112c3268a570151 0x21c1d940a98002 0x21aa041c5850106))) (q (q (w 0x20c1ae4115802e 0x45e3e0881e8107 0x2a6208cc6fd108d 0x131c0e8411f8002) (w 0x4f63278746824b 0x42be89f7085d 0x3de07b88508287 0x171c2eb86390b9d)) (q (w 0x1e1c28284e309ca 0x1c6c42f415192de 0x20320aac3f7113a 0xf7c28041599786) (w 0x58e0008007029a 0x3c07181ed0241 0xe744bd8acb159a 0x23ec38b85cd036a)))))) (q (q (q (q (q (w 0x28aa0b6c22f0ef2 0x5be000885f1ba6 0x5c643883311005 0x302a053c735014d) (w 0x161c31141738a36 0x24c47748a3882eb 0x5e63ee880682ef 0x61a0bfc0010a05)) (q (w 0x40c441878002 0x60e00081828313 0x27ca0c2c0010309 0x457f418b8002) (w 0x6960008ade8327 0x30c20dec0011759 0x465141bf8002 0x7360008b528383))) (q (q (w 0x374a0ecc0011331 0x45ae41dd8002 0x7b60008db083c3 0x35ca0f8c0011ab5) (w 0x469e41f38002 0x8360008ac48417 0x37da107c0011c09 0x476f42318002)) (q (w 0x8f60008aac8467 0x25a211fc0011909 0x475c42418002 0x966000899e848f) (w 0x1d3a03cc00100f1 0x4487425f8002 0x9b600082fe84d7 0x3242137c00113cd)))) (q (q (q (w 0x41f4427f8002 0xa16000892c8503 0x3aaa143c0011d45 0x458242898002) (w 0x4a60008128852b 0x3ac214bc0010d5d 0x44de429b8002 0xac600089d2855f)) (q (w 0x386215bc0011d91 0x428042bd8002 0xb9e0008f1085cb 0x3112175c0011c11) (w 0x415342ff8002 0xc0e00085fa854f 0x31a201ac0010069 0x4130430f8002))) (q (q (w 0xc460008b7084c3 0xdc2162c0010589 0x437c43138002 0xc0625483008003) (w 0x4a18ccbb31151 0x1aa4007808d01c6 0x1f5c565897b1746 0x6d4566835b1336)) (q (w 0x27943a188fb0e2e 0x3a009c22f0ef2 0x12fc108408d81c6 0x3a401684688423) (w 0xc7e308880c805b 0x203210cc2191019 0x92c11041c98392 0x72e0e5880c8443))))) (q (q (q (q (w 0x2032040c0811019 0x98c406407f80fe 0xc964b3880c84c7 0x74a194c24b157d) (w 0x2e8440641d38496 0xcf61258b608663 0x20321aac24b1791 0x35e440641d983b2)) (q (w 0xd8e6a2880c86af 0x20321b5cdab1019 0x347c406436d9a4e 0xdd66a1880c86e3) (w 0x20321becdb31019 0x360440643839c2a 0xe466fc880c871f 0x27aa1ccce0d1019))) (q (q (w 0x92c57243a98496 0x97e125825e8757 0x3ca135c26b1019 0x22c40640f38496) (w 0xeb668c880c8117 0x2aba142c2851019 0x92c3b643b38496 0xa26144880c8773)) (q (w 0x20321dec24b0f21 0x92c09443bf989a 0xf06125888e8253 0x20321e1c24b1439) (w 0x92c15743c98cd2 0xf2e38d880c855f 0x20321e7c24b1385 0xaf4406426784ce)))) (q (q (q (w 0xf4e74c880c857b 0x1fc21ebc24b1431 0x92c11343db8496 0x57e125815e844f) (w 0x2c921efc24b1519 0x24dc40643e18496 0x85e10b880c87d3 0x20321f6cb0b1019)) (q (w 0x19ac40642eb85d6 0x75e0eb880c87ef 0x20321fdcb4d1019 0x24ac40643fd9246) (w 0x10165a1880c8803 0x2032204c7691019 0x984406440b8f6a 0x8e611c880c84c3))) (q (q (w 0x2032188c3111019 0x327c406440f99f2 0x1056486880c8827 0x203214fc29f1019) (w 0x30c40642c7858e 0x3c612580f08187 0x203204fc09f1019 0x55440640018002)) (q (w 0x43e087880c82ab 0x2032008c0111019 0x36c40640298052 0x92e70f880c81b7) (w 0x20ea058c0b11019 0x2b2c04644198072 0x764004408d92f6 0x15421f9c3f3083b)))))))) (q (q (q (q (q (q (q (w 0x27440c2441f8a1a 0x1cca210c0390306 0x126c58744238966 0x61a212c48d0a0a) (w 0x1c941c58271071e 0xf4446b8846871f 0x49c27681f90bea 0x123c3af80d70306)) (q (w 0x106417e859113ca 0x9c479344298526 0x1c5c65787c90356 0x23c004442b91f6) (w 0xc7c204842b18ca 0x23e17e82d3059e 0x4216cb310011 0x6d45cd81068867))) (q (q (w 0x106430381630866 0x123c06b808f0072 0x23ec38b88b105fa 0x319402f408f8526) (w 0xc7c204842b020f 0x10ae17e82d3059e 0x60c4ad81270631 0x10ac20c8429063e)) (q (w 0x1c5c06b88b1011e 0xa4c47d896f091e 0x21bc16982fd1056 0x31943d9838e811f) (w 0xbf406480090633 0xe3e18f82d30812 0x39459882bd00cd 0x1fb4033c1d90012)))) (q (q (q (w 0x214c20c819b0946 0x21bc1698409071e 0xe3c16982ce871f 0x3c4566808c8853) (w 0x1c5c3bc885d0912 0xb4c41588fb045e 0x10a420c808d85fa 0x23e2e6808f071e)) (q (w 0x1de4566800f12f5 0x3e47d822f0e2e 0x10fa047c08f10dd 0x23c17e882b019a) (w 0x2342048066819b 0x66c25187ed0da2 0xbf420c85cd05a6 0x21bc429808f019a))) (q (q (w 0x624036870080cf 0xcbc046c1270656 0x22c416e80d701c6 0x9d447d8717036a) (w 0x2a1a047c2fd18e2 0x14ec06540cd8536 0x3c617e80cb93ba 0x19c07882fd02a5)) (q (w 0x3c4169824281e3 0x1fb2078c7b30e4a 0x58441580130efa 0xb644a188fb0e2e) (w 0x3c420c85cd036a 0x12c17e88fb0e2e 0x17a009c85d00ce 0x3c420c83a303b2))))) (q (q (q (q (w 0x27943a882d30812 0x11f435e886280cf 0x32bc1498e5d036a 0x23ec38b86d11056) (w 0x3a0b0c22f0f32 0x20ac04686170402 0xb6416e80d701c6 0x58447d8717036a)) (q (w 0x4c03385cd05fa 0x21bc42e80f10832 0x1a045c581ec801f 0x2a404b40138d0a) (w 0x131c0094067810a 0x2b3407186ba8027 0xbec3f680131076 0xb7c5648acb05ea))) (q (q (w 0x20ac24483a5195e 0x1c5c38282d310ba 0x4e117879911f6 0x160c0338b831075) (w 0x1de41698013066a 0x4e007804b045e 0x4c2e6801710e1 0x142c09940179056)) (q (w 0x17f4051869102e6 0x9cc13a82f70db6 0xb7c0188acb0de2 0xd4438f85231592) (w 0x1c5c438885d0912 0x1c943b187b10e0a 0x20ac3d988fb0526 0x1734169801710a6)))) (q (q (q (w 0x239c14440858026 0x1fdc0ce81d90f96 0x3b12046c82514be 0xf94404800900fe) (w 0x39420740f183b2 0x49c1f481830267 0xd4427d86f103f2 0x66c3f681d901e2)) (q (w 0x3c614982d3032a 0x60c0c28133032d 0x1bc409381338512 0x234078885906a2) (w 0x4c169831f0812 0x35c0c140f1810a 0x1dcc21e817482c3 0x6cc36286bf0d76))) (q (q (w 0xb7c17c82f7036a 0x7ec0938161091e 0xd4427d86f101b2 0x1e64415829310e2) (w 0x23ec11787170d9a 0x1734042841901e2 0x2a244ec40858026 0x36625f8ac3161e)) (q (w 0xb9c02f81d916f1 0x992078c2d30812 0x49c0eb818319b6 0x5820b9c9410de2) (w 0x3c40b94175824e 0xb4c00b84091056 0x5e0428013001e 0x58416f81b510b9)))))) (q (q (q (q (q (w 0x21c41a886f1024e 0x23ec38b882b0526 0x49200bc013002e 0x1fb40b6883b01da) (w 0x4c43881e510ba 0x3c025882b002e 0x142c2fe8690810b 0x9cc13a82f70062)) (q (w 0x21c438f8523108e 0x1c943b1882b010a 0x173402588530f66 0x84441d40f18026) (w 0x496025886302da 0x1fb41f886931005 0x332c0f288470fae 0x1ecc3928085024a))) (q (q (w 0x4c078804b1056 0x20aa007c017001e 0x3c20c804b02da 0x2772007c85d002e) (w 0xcc5874013938a 0x2200bc9c50efa 0x21617581d90536 0x3c640481910fb5)) (q (w 0x5a092c8c10ff5 0xd2c03240138026 0xddc21f8d2504e6 0xedc369401785fa) (w 0x5c4298d2515fa 0x1f5a00bc2fd1076 0x3a032c153078a 0x16441d400f8056)))) (q (q (q (w 0x21c36a416182aa 0xd740d8863f148e 0x1d8c0b083eb10de 0x25bc3c387790f66) (w 0x161430f862308b6 0xa4c117879910ba 0x21720b0c86510a6 0x25bc3c387790106)) (q (w 0x2194041c22f0f32 0x3c34481610cca 0x4ec0c041619056 0xed4037416d824e) (w 0x1b5413e86bb1516 0x1afc362845b0156 0xf6437882f705f2 0x21c01886230c3e))) (q (q (w 0xd742c283510a46 0x1d8c392885d10e2 0x1e1c4f287430f66 0x454117879912de) (w 0x20ac00781610526 0x35c031406f90a6 0xa540c38063824e 0xe41258901081e)) (q (w 0x61c03181848157 0x1fc42f85a680c7 0x27943a1806300da 0x1bc04680ab0072) (w 0x3c038406f801e 0x35442e407180de 0xf4c125842c811b 0x5b443881e50fda))))) (q (q (q (q (w 0x27a038c82b00e2 0x22c41ec8e5d0372 0x21c0d882fd00b6 0x21941ae8083011a) (w 0x1ecc392868910ba 0x8bc3bc88fb0e2e 0xa4c007896f0f0e 0x36412140839056)) (q (w 0xb4c038808302d2 0x1bc00787b30e4a 0x92c083806280df 0xe40b4806f1056) (w 0x18e00782d300de 0x32ba037c00f10c9 0x13dc0da88a106f6 0x20ac037885d0526))) (q (q (w 0x18c47d87170e0a 0x222c0ba832c80c7 0x1c6082806280df 0x1fc20780cd032d) (w 0x281c31c80348107 0xf144d140358a4a 0x200c4378377002e 0x16541698249069e)) (q (w 0x195c22b8280810f 0xf540a88afa811b 0xf1441d808d108e 0x200c064831b0fae) (w 0x13dc0938349069e 0x21c43282031116 0x27943af88fb0e0a 0x266c0b540878526)))) (q (q (q (w 0x292426488470836 0xd241a78803006a 0x21c432820309ee 0x1c44f2874300c6) (w 0xd64158293001e 0xd443282031655 0x3c038882b0526 0x2194102806e806b)) (q (w 0xd400780711056 0x5dc16087ba806b 0xd400782d31262 0x18c082858e80c7) (w 0x291c13d86d480df 0x211c28485070fae 0xd40698155078a 0x54c42987630b1e))) (q (q (w 0xddc11682d3130a 0x1c94437805b0696 0x1c6415800f0f66 0x4b446a8f090921) (w 0x1c441d8d251436 0xddc02d822d0696 0x2174429886f130a 0x1d8c392882b05a6)) (q (w 0xb4c16787b30f4e 0xc34175841c80e3 0x21e42983e70192 0xdfc450408d80e2) (w 0x23442e886f011e 0x1c14038841901ee 0x1c6007882b11f6 0x24188821f06f9))))))) (q (q (q (q (q (q (w 0x54c18c871704e2 0x261443788fb06ee 0x2363e180c905a6 0x2341838065002d) (w 0x20ac169886f130a 0xaaa00bc0710b2a 0xe6c04e406581c2 0xa3462d88bd0862)) (q (w 0xdfc1398ef70516 0x23ec36686d30832 0x1afc032848e811b 0x6b41a5834d13be) (w 0x1a9c638807500e6 0x8143a8808d05ae 0x3494186808513ca 0x214c1f3886f130a))) (q (q (w 0x5c01c841901ee 0x1c42ca882b001e 0x1ba00bc03505a6 0x1692032c017001e) (w 0x52466785050936 0x17dc42383d1115e 0x8146cf8c810dde 0x25bc3c3886510a6)) (q (w 0x163c2c180351056 0x3c032801700c6 0x1be169812e80cb 0x1ac2038c06510e1) (w 0x34c1e5884710be 0x128424e805c80e7 0xe74053805d91fa 0x1fb401880731076)))) (q (q (q (w 0xbdc17c885d10ca 0x1ec403881e50a46 0x163c3d987250ec6 0x3c415803505a6) (w 0x211a039c0170cca 0x3b442f89ed0d62 0x5bc08c40758796 0x1d441d805d0ade)) (q (w 0x21943f680310192 0x1d8c3d882f705f2 0xd43d981e5087e 0x1cc00b8665001e) (w 0x214c415807106a2 0xb540218256802f 0x10fc382828d0522 0x2bac1a888fb09f6))) (q (q (w 0x20ac4388865040a 0x5e007801700ca 0x35c021c1b305b9 0x2401d81311732) (w 0xf9c09380c912a6 0xe044d1827304ea 0x1c41a88aeb1552 0x3dc101819b0fda)) (q (w 0x21c47d86cd0e2e 0x214c00b800f1056 0x2144c28152802f 0x32c0a9405d85a6) (w 0xb4c02e86e510de 0x10542c7405d802e 0x5c007805d00c6 0x1fb2032c06f00bb))))) (q (q (q (q (w 0xbd4740406f83ca 0x134c0428941087e 0x1c4037887080e3 0x19402e80171056) (w 0x268c18d897680bb 0x19647d87050efa 0x17744d180a51005 0x21941a7820300ca)) (q (w 0x21d43d987250492 0x5c415803505a6 0xb4c097800f00ba 0x1ce1a4815e80cb) (w 0x133c4748bf70412 0x18c2c780758cee 0x19400b803510ea 0xada031c00f00ba))) (q (q (w 0x134c17a8087827a 0xd44037852302be 0x5c01a882b10e2 0x17403287b30e4a) (w 0x14ec5c0405d80c6 0x18e01c8265047a 0x18dc5fd84f50411 0x6ac209832513fa)) (q (w 0x2dc24782dd0516 0xe640eb807f01ae 0x1c5c01c8017006a 0x196007805d11f6) (w 0x2de43eb80850451 0xb4c4c2806500df 0x134c043408580ba 0x19417a82fb0fda)))) (q (q (q (w 0x17400b803500de 0x32940a14065810a 0x1aa042c53b1492 0xb5a043c77d014a) (w 0x21a046c9a31336 0x21d40468d7d03d6 0x5c4158035001e 0x10a043c06500ba)) (q (w 0x162402089df01c6 0x9cc13a8c610dd6 0xd4c27d808f1552 0x814437835115d6) (w 0xb4c4c2887110ca 0x1b3438b882b006a 0x17420c808711f6 0x211a01ac065001e))) (q (q (w 0x6344a887ed03ea 0x2bac4d182e71006 0x1b3401a887110ca 0x174032808711f6) (w 0x3e007882b002e 0x1ff200bc41b0b4d 0xd60cb8009048e 0x4ac341810b01cd)) (q (w 0xd3c0fe87ad0a1a 0x1c944f287670dc6 0x7dc3b540418f66 0x1763af86968087) (w 0x2b72006c00d0ed5 0x3a0a032cc791a1e 0x3c40d4087862e 0x72407d8b62811b)))))) (q (q (q (q (q (w 0x23cc200408f800a 0xaf204ec0ff089a 0x274136409f81d6 0x36c07f8b630396) (w 0x3ac4f4879a813b 0x6ac5b180a581ae 0xd6c02588650ae6 0x32404e883b10ba)) (q (w 0x61a011c023011a 0x3fc064802306aa 0x268c12840ab811a 0x2de07f806d1a96) (w 0x4dc42380411005 0x2405b870911e6 0x20ac04680ab148a 0x2ae01188fb0192))) (q (q (w 0x1f5c052825903a5 0x1d0c064885d049a 0x1f5a065c83b13ca 0x58c102831b131a) (w 0x291400488fb0e0a 0x23401180ab0196 0x3740af40cd8192 0x200c09b824707b6)) (q (w 0x2406688470082 0x32405580cb148a 0x214c011808d1056 0xc8411183708047) (w 0xe0c14e836d137e 0xc63280b106ea 0x85a020c33300f2 0x72c06180110102)))) (q (q (q (w 0x3fc02087c30056 0x1acc2c7810e8023 0xb0c1ba40418096 0x38ac0e0821b0162) (w 0x22a055c44b01de 0x38ac0048431122e 0x13d40c1408b81fe 0x19341c8831514de)) (q (w 0xbc79e8a6e8163 0x2c407582e3005f 0x163c31780c100ca 0x12c32686b30052) (w 0x250428284868163 0x126c09d858f023e 0x26bc077821b03de 0x3fc054844b03a2))) (q (q (w 0x315402940a98726 0x23ca033c0670183 0x3fc22589af0326 0xc2c12381528187) (w 0x27c12c87ed0012 0x4441d8afd10be 0x206c064802310de 0xc0454011801e)) (q (w 0xbd43b183830eae 0x22e28581990506 0x200c093805d0f6d 0x217c03f82c90e12) (w 0xf5443883510116 0x2ac04b88470082 0x166a020c0c901fe 0x148c018831703c6))))) (q (q (q (q (w 0x1cbc3b189e9093a 0x1ecc43880a7112a 0xd6c05284e711f6 0x2174020883b0162) (w 0x8c007881b1056 0x41402588650022 0x268c4cd82508023 0x3c40d80fb04b2)) (q (w 0x206c03c88fb0083 0x1f7a02ec011001e 0xb2442f89a31336 0x8141ea807d1006) (w 0x30c5e9884710ca 0x22e415800f1036 0x91c0c4814d1149 0x217c020800900ee))) (q (q (w 0x32457e88fb090a 0x22c692883b10de 0x106011801100ba 0x2bf40a9824710bd) (w 0x3ac00487ed0616 0x22c41d804101f6 0x324011886f00ba 0x106008800f1036)) (q (w 0x268c00c8a0d023d 0x38ac0e081ef04e2 0x4422580a9017e 0xe4c007881b01fe) (w 0x314200cc0410046 0x44415885f1346 0x38ac3af8a6280bb 0x1c240958aef0d2e)))) (q (q (q (w 0x1741648d4b1006 0x3fc06488470a16 0x104033887106a2 0x8c008800f1036) (w 0x163c10d405d9056 0x174225801901de 0x3c40d802301fe 0x53452040198082)) (q (w 0x3c12c881a80bb 0x139c3a0824d0fae 0x19e00c883b0022 0x19c0048077030d) (w 0x139c3a0824d0fae 0x217400c883b014a 0x44007881b0192 0x19e12888fa8033))) (q (q (w 0x3c40d89a31336 0x96400440978022 0x206c064805d013f 0x22052c097001e) (w 0x2a612c80a7848e 0x8141ea807d1006 0x294423802b10ca 0x206c064882b012e)) (q (w 0x25e00c8011001e 0x1634088810d16d5 0x9741128042814b 0x2b445de85050352) (w 0x8346108dd10b86 0x3ac415864d0292 0x6404580a5040a 0x53401180110082))))))))) (q (q (q (q (q (q (q (q (w 0x206c04b80fb0012 0x177a021c0c9001e 0x10c4388461001a 0x27a441588ab1006) (w 0x3ec052820501d6 0x10400c808b012e 0x8c007881b0192 0x247418d400d8022)) (q (w 0x10e42f87d70142 0x3442383d500f9 0x81402182471006 0x243f680a510ca) (w 0x20ec04b80fb01d6 0x4402080190116 0x3c40d882b0192 0x1ca2006c8530046))) (q (q (w 0x2e1c1ce81011a72 0x660648b628023 0x388c0ea8395061d 0x149c09d81431702) (w 0x211c0a68e948047 0x6ac00c80d70456 0xd6c04088650ae6 0x20ec3a880090096)) (q (w 0x217404e89e5011e 0x34007881b0192 0x1062928af68033 0x22021c8750aa5) (w 0xeb203ec24b1646 0xe0c3f6814d01d6 0x1f40a982f50616 0x3c40d80c910de)))) (q (q (q (w 0x147c28e86d480fb 0x1f5c4e383b104f2 0xf740eb89bb072e 0x1fb41c18b19029a) (w 0x21c439787b103be 0x1ecc4ab807105ea 0x200c0a9804111f6 0x23409f882b1926)) (q (w 0x1f402983250576 0x2020c019001a 0x12e4175800901f6 0x1f61458bfa80e3) (w 0x12042dd81ff0159 0xf5409587af060a 0x21bc432838903be 0x200c0a9882b108e))) (q (q (w 0x1cbc0078071071a 0x12c4f2875f11f6 0x3400c8041011a 0xf1c1b5800880e3) (w 0xd2410583970776 0xbd418b843f01a2 0xbac11983831b5e 0x22e00684b905ce)) (q (w 0x2bdc0218a7d0289 0x12c2c7802910ea 0x211c0b888648053 0x50404580291056) (w 0x64006804b0b1e 0x23ec366808d0082 0x27943af87b30f62 0x263404f401980e2))))) (q (q (q (q (w 0x1060468029945e 0x1040af80230719 0x8e0068019011a 0x2c8c5aa805114c1) (w 0x106293813b147a 0x91c17f80c510dd 0x96412f800900ee 0x212038c019011a)) (q (w 0x57c438838d0692 0x2164d1882b0e3e 0x1c600c800d00e2 0x93c0238cdf0131) (w 0x1ebc137807704e2 0xe3440180090c86 0x20ec415885d108e 0xb9c12c825f1342))) (q (q (w 0x2340118019001a 0x21403884e70e82 0x105400cc019001a 0x13411f4023801a) (w 0x1fb2038c1d505fe 0x1dc40182ff004e 0xac16b4027848e 0x20ac00c89a31336)) (q (w 0x9640138008810b 0x20ac3d98725010a 0x234011886f0192 0x81c3608a8e8117) (w 0x9c41028071008e 0x1ebc17a8077157a 0x54c42380090c86 0xa412c838d1006)))) (q (q (q (w 0x20ac064808505ce 0x34011808d0116 0x4c031400d8032 0x6611880a68027) (w 0x96400482e1004d 0x206c064886f1056 0x29244384023801e 0xbd420b87310836)) (q (w 0x1ecc17887410e4a 0x200c004801d09ce 0x6740c8804d10a6 0x268c075827f05fe) (w 0x1bc5bc87d71336 0x20ac20c835b0046 0x3c006881b0192 0xbfc0c687ec8047))) (q (q (w 0x2400c80771006 0xb5a00cc0c904b2 0x29140e7801f1542 0x9fc17f804d0012) (w 0x1bc5bc899b1346 0x20ac06480230032 0x66007800d1036 0x9fc17f820f1de9)) (q (w 0x66c01a401f862e 0x1fb457681570462 0xd52011c259003e 0xbfc1c18241047e) (w 0x9fc09b831701d6 0x8c54381970462 0x1aa011c00f1036 0x206c12c82e7003e)))))) (q (q (q (q (q (w 0x3400c8023001e 0x8c0438b78803f 0x7c007881b0032 0xc401e400d801a) (w 0x1745178008801f 0x2a40cb401981d6 0x1ca41ce8d38803f 0x8ac3f44023970e)) (q (w 0x27c44f240278fca 0x660ee80188053 0x32018c0651471 0x1ddc5dc40358646) (w 0x3463583470662 0x11e14c800c807b 0x32026c2a10019 0x854006405d86ca))) (q (q (w 0x19610e800c80c7 0x32037c2190019 0x53c00640719046 0x21e0a5800c810b) (w 0x32045c33b0019 0x4e4006408d866e 0x25e0a3800c811f 0x3204cc33f0019)) (q (w 0xd14006409d8686 0x2961a0800c8143 0x32053c3470019 0xaa400640a9854a) (w 0x2b6151800c8157 0x32058c2130019 0xd9c00640c386d2 0x32e19c800c818b)))) (q (q (q (w 0x32066c9270019 0x221c00640d1940a 0x356483800c81a7 0x3206cc3290019) (w 0x31fc00640db977e 0x39e5e6800c81bb 0x32077cc8f0019 0xcc40064101973e)) (q (w 0x42e19e800c820f 0x3482086c1e10019 0xd8c0064035806a 0x4466c9800c821f) (w 0x3208ace370019 0x2f8400641199476 0x4ae5ca800c823f 0x32096cbeb0019))) (q (q (w 0x3914006412f8752 0x3ce079800c8263 0x3209bc2850019 0x3c8400641398d72) (w 0x4f6143800c8277 0x3209fc3b30019 0x2f3c00641418772 0x51e4fa800c828b)) (q (w 0x320a5cbc50019 0xefc006414d8dda 0x54614b800c829f 0x320a9c3c10019) (w 0x153c0064155835e 0x5861e1800c82af 0x320b1c3c90019 0xabc006416997da))))) (q (q (q (q (w 0x5b6402800c82d7 0x320b7c6090019 0x3d240064171939e 0x5d6507800c82e7) (w 0x320bbc61d0019 0x285c00641819402 0x6465b6800c831b 0x320c9c9cd0019)) (q (w 0x223400641959452 0x66e320800c8333 0x320d6c3d70019 0x284c0064025804a) (w 0x6c61ff800c835f 0x320d9c2270019 0xfb400641b587be 0x7061b7800c8373))) (q (q (w 0x320e4c3f70019 0x246c00641cb87f6 0x74e635800c83a3 0x320efcc130019) (w 0x1a6400641e18606 0x44e089800c83c7 0x320f2c3fd0019 0x102c00641ed880a)) (q (w 0x7d6130800c83df 0x320fbc2390019 0x96c00640b38166 0x5960b2800c83f7) (w 0x320fec2c50019 0xb1c00640cf819e 0x806129800c83ff 0x320cfc19f0019)))) (q (q (q (w 0x26c00641bb8376 0x21c41b98802801b 0x30c0dd409b90a6 0x81660081748407) (w 0x3592103c909087d 0x25f4087420b9846 0x82c04c420d863e 0x41c08740ef81de)) (q (w 0x1c1c0344107841a 0x16440834069971a 0x43e14580a4820f 0x82e666826300a5) (w 0x2145dc803d052a 0x8360f7815903ee 0x21bc25182d1108d 0xaca107c1ef1076))) (q (q (w 0x21441ce866d0872 0x83c40a884f1082 0x20ec117874d0f32 0x83e0f7820d020e) (w 0x10240dc8c650401 0x7b41e987e68373 0x81c3a683491406 0x83c0f7883b045e)) (q (w 0x103a100c857102a 0x84e0c282079202 0x85610780850372 0x137414587850149) (w 0x31941e981890dca 0x21bc1a4805a842f 0x1c94107821703da 0xe8a02dc81b0f66))))))) (q (q (q (q (q (q (w 0x1d4425183cd03ba 0x107c40341ed93ca 0x3340f6884b10d2 0x206c02d8127011e) (w 0x7bc41d89e50ebe 0x1f9a02dc04b042a 0xd43e88a0303ba 0x279410080550ea2)) (q (w 0x215c4288909073a 0x16c40a884f1082 0x12c10a81ef1076 0x16e07281e480ab) (w 0x6140f6c1d90199 0x20e0f0808315da 0x7fa100c13300a9 0x76421141ff8392))) (q (q (w 0x23c4a681ef019a 0x15404182150402 0x806135800880ab 0x1f9c05e81d9006a) (w 0x27941ce87511406 0x206c02a884f10ae 0x1560b181ef1076 0x60a00fc01f15d9)) (q (w 0x6e40a781910172 0x2ee2037c08500de 0xf40fb81e50416 0x61201ec06f010a) (w 0x7940f1420b810a 0x2045dc807108a2 0x1bc042803d0416 0x48403082b0807b)))) (q (q (q (w 0x33c21880d71076 0xc63283d31772 0x2140f7806f007a 0x41c0dc403d90a6) (w 0x206252809080c3 0x326c013805b014d 0x1d440fb818301ae 0x20ec01e808113ca)) (q (w 0x3245fd405b83de 0x2460f7813700e2 0x3945fd81f500e1 0x2ec31b40cf83de) (w 0x24406781030156 0x1842c781ef00b6 0x204013405b807a 0xfd4144885e8103))) (q (q (w 0x62406b80810062 0x1d440028c6507a6 0x1ecc4f2805b0ec6 0x20ec02a80610b1e) (w 0x20202dc03d03de 0x2d2030c0d701d2 0x184000408190be 0x2794066875100c3)) (q (w 0x7bc41d803d00b6 0x217c0ee89e88123 0x2534038889d090a 0x163c048803117f6) (w 0xf40f780550096 0x16c04b8087011e 0xed41478088807b 0x1d7c07180df01c2))))) (q (q (q (q (w 0x4840ad89b50e86 0x2b1c42889e5128a 0x210440a81070872 0x214a02dc84f073a) (w 0x1bc103403d807a 0x332037c085030a 0x27943a8813300c2 0x7bc41d866500b6)) (q (w 0x186099803c80b7 0xd5c010829f0351 0x4045fd808b00e2 0x1fc0c381ff0b1e) (w 0x1bc02d81ef07e6 0x21c0478055007a 0x3da010c061012e 0x216400081c90f82))) (q (q (w 0x8401a87fd1082 0x1bc0308127011e 0x860b1803d0106 0xd634d80af1c59) (w 0xbba01ec349021d 0x7bc58181850836 0x83408389e50e86 0x2fe445440558042)) (q (w 0x20ec0108055024e 0x1560f7820d108e 0x15424d835b1855 0x20ec4f28751108e) (w 0x84a02ac1ef041a 0x2dfc41d405b810a 0x16e0ac805a80c3 0x60c0c28c650205)))) (q (q (q (w 0x764100406f83de 0x8d45c0407f81a2 0x1bc11e80ab0176 0x75c0f7810d0306) (w 0x2941a483868107 0x18440d82db0516 0x1cbc38b807f0dca 0x18601081ef11f6)) (q (w 0x403ec07d09b9 0x240f786e51036 0x163c02d805503da 0x18404b80870096) (w 0x18603f802080ab 0x10840a880230105 0x53c4f2875100c2 0x35c4378c651936))) (q (q (w 0x841358183030a 0x8e02a81ef1076 0x15600481c90001 0x1f2041c1ed0045) (w 0x35c008858f0dca 0x1d4440d80090002 0x21c04b805513ca 0x20ec0418023010a)) (q (w 0xf426e402383de 0x35c01382fb1866 0x7944b08c650312 0x1d4441d819103f2) (w 0x16c273878913ca 0x1fc064804b03de 0xbec3f640278042 0x1ba02ac4dd007b)))))) (q (q (q (q (q (w 0x372037c02100fe 0x2ac073813b04c6 0x14c080804300de 0x16c0f78021004e) (w 0x9e011804b0b1e 0x2c3c28288a9108d 0x61c06b80290936 0x20ec0138085024e)) (q (w 0x99a037c02103de 0xe240d4800904e2 0x1cbc077834900ba 0x3194037407d91f6) (w 0x21c0e5807d03ca 0x84013804b012e 0x22a43b288d680df 0x1fec4c18a2680fb))) (q (q (w 0x27943af807d109a 0x7b403788fb0e5e 0x23c093883b0f4a 0x9c04289e50ebe) (w 0x2037c1ef0096 0x1c414581ed00aa 0x163c0f7800197f6 0x1bc04b80850096)) (q (w 0x1fd202ac027010e 0x1544098819022e 0x214047806f0086 0x7bc0108027024e) (w 0x9e025858f0046 0xa424d80171605 0x35c4f287431076 0x2e405d806d0c6e)))) (q (q (q (w 0x1840c181850842 0x16c013802103de 0x2c3a00bc04b0b1e 0xe6428280d7176a) (w 0x7b43f082651152 0x23c09381ef1076 0x5c04380970002 0x1d44013881b0042)) (q (w 0x8c2c7805b13ca 0x292000c1ef0096 0xec41d040178692 0x1414474816708e6) (w 0x2f92010c9e50ebe 0x2011c047011a 0x6a2000c10502c6 0x139a013c1af03a6))) (q (q (w 0x7140ba404393aa 0xc245e3404b862a 0x59403180db0c06 0x16e031819e80ab) (w 0x3640a285ad017d 0xe9c60d406181f2 0x1743dd406f839e 0x12456a838680bb)) (q (w 0x1d8c007827304ea 0x11c5f2400f8e4a 0x682023c1b102c2 0x2b5c58b81b707de) (w 0x6c5304049873e 0x612038c1850306 0x20e066807f8aaa 0x30ca044c135064e))))) (q (q (q (q (w 0x1fb440d82ad002e 0x3f448c40178192 0x246044883a8117 0x6b414a81fd0011) (w 0x214a055c001010a 0x3f4034849b031e 0x2be4f28767019a 0x5e015805d002d)) (q (w 0x307c530804f004d 0x5c07684c70312 0x5e41d80910002 0xc00282ad0215) (w 0x1740008017004f 0x3f408d40178056 0x21404b80cd074e 0x200bc83b002e))) (q (q (w 0x12c0aa80b580e2 0x6f46ce89948177 0x20ec030800900de 0x14c00b804b02aa) (w 0x64200bc0010056 0x131c03440618192 0x21406680af01fa 0x5740fc815700c2)) (q (w 0x61a030c9a31076 0x21c042800907c6 0x4a441d80ff1aa6 0x4048801700c2) (w 0x186064807e802f 0xb32013c001004e 0x1be066806983ba 0x11e40f08027010a)))) (q (q (q (w 0x292013c9e50ece 0x62203fc2ad00e6 0x2460008a611936 0x1fc003810b000a) (w 0x266c02140af8002 0xd240a581f9017f 0x401389a302be 0x240bb8918819f)) (q (w 0x36600081530216 0x36406685790599 0xac23c81e10156 0x2652055c04b02aa) (w 0x268c05d80971932 0x33c02581550156 0xac02e89e50ece 0x17a055c0170002))) (q (q (w 0xc4c1c340bb82da 0x1fb440d895505f6 0xab4052834910a6 0xb9406b84410222) (w 0x1448c81dd0322 0x33e00b84790176 0x1d9c23c80690011 0x5b406780c913ca)) (q (w 0x9a034c1e1002e 0x1ba013c01700ba 0x1a404289e50ece 0x5c23c81e1004e) (w 0x6440fc815c802f 0x1a60b680b4804f 0x1a4037c05d015d 0x23c0404069802e)))))))) (q (q (q (q (q (q (w 0x5c4298069010a 0x1dc0bb8188802f 0x3ec48c4069829a 0x14c62a806900be) (w 0x1a600080ab002e 0x21c04280550199 0x17c039817080ab 0x592040c00118aa)) (q (w 0x154034808100b6 0x2ac00b805318aa 0x69c11040178002 0x4fc0c882ad00ab) (w 0x9bc030800500b7 0x4fa030c0010056 0x2fa034c0010122 0x1c0c881f91346))) (q (q (w 0xac030800100d2 0x64402a807e80d3 0xac0348003000a 0x61202ac00100c2) (w 0x324004806180f6 0x304000406982da 0x242034c05500d2 0x7e40c880a7000e)) (q (w 0x1a44d1805502ba 0x268c013407f8002 0x154034807f000a 0x23c04d40278002) (w 0x5c0138055824e 0x1c2406480b6804f 0x2c408a406991f6 0xe241a4809d014a)))) (q (q (q (w 0x23ec397826f1346 0xbb417a8c2680ff 0x20605680f50462 0x6244d1806d04a1) (w 0x952048c0fb1232 0x268c0ba81ab1336 0x2403f826f062a 0x23ec39780810e0a)) (q (w 0x2440008017004e 0x154013800111f6 0xf46134017802e 0x67403b87d6804f) (w 0x61400d88530012 0x5c02ac0c90306 0x1fe0ee80cc80ef 0x2060478a8715da))) (q (q (w 0x268a00bc01700ee 0x5c4c287c90112 0x9bc79c40778002 0x214c43780090cde) (w 0x32400b80771a4a 0x22c69282b880ef 0x26041c587d704e6 0x21bc40d8595148e)) (q (w 0x1cbc3d38853130a 0x23ec3d982cf0ece 0x5c000807713ca 0x2294005859880ef) (w 0x214c4378009108e 0x21c042808f012e 0x5c03b8089824e 0x3a7c00c87ec80ef))))) (q (q (q (q (w 0x44c397834902be 0x214c437800911f6 0x1dc00b80010192 0x28c20880488033) (w 0x30ac283840d0902 0x16457e84391852 0x1d9c034883b1a4a 0xec3a187510ebe)) (q (w 0x21bc004884713ca 0x400c80c910a6 0x19a00cc077002e 0x62448c89a300da) (w 0x1dc000801901f6 0x15200bc0170112 0x7a00bc0170102 0x2200cc1bf04fe))) (q (q (w 0x13c0c8401f82da 0x2b640c1403b80b6 0x1564d1815c8093 0x12600b8abd0091) (w 0x268c004875d02e1 0x62202cc0490002 0x16400380f514c2 0x12600080bb0092)) (q (w 0x16600b81e900dd 0x7a402c89a317a9 0x16600b80010092 0x9a02dcabd0011) (w 0x19e47d881b0e5e 0xc1c21f87c70fb5 0x19a037c2f500d3 0x1b94034405980b2)))) (q (q (q (w 0xc1c13487d680ef 0x1fb402c881b05f6 0x206a02cc001002e 0xec0c44081804e) (w 0x402480590206 0x60c05c813e80b3 0x12402c8001000e 0x352c039809c80b3)) (q (w 0x1c2409a8009009e 0x14c0258c54809f 0x1cc023404b8002 0x1f3401b87e280e7) (w 0x12c0394037907a 0x5c55e800102aa 0x6240bb80a08097 0x954353806d03f2))) (q (q (w 0xd2417a81750356 0x23ec0af87c90e0a 0x4c2039c0011346 0x200c0ed82a703f2) (w 0xd24169848306be 0x35c0084089856a 0x22440185950166 0xd2408988710906)) (q (w 0x268c0af87c9006e 0x1c144f28751157a 0x1f62008c04f11f6 0x120c13b87c50616) (w 0x1ecc3d3817900d2 0x1cc008404f86b2 0x1640048abd0096 0x6fc00080170092)))))) (q (q (q (q (q (w 0xc05a401180b2 0xea001c01100c2 0x3440c180e9003e 0x400b81d5030a) (w 0xc0442540038006 0x17a008c8130fca 0x61400d8017157a 0xe540d2401f8306)) (q (w 0x4c13287130c1a 0x9fc5e38177048a 0x1940a6804500a2 0x5c0008a6102da) (w 0x7c0c181850036 0x2de2009c003021a 0xea001c003003e 0x2984003800303aa))) (q (q (w 0x61400d80170002 0xe009801f0306 0xa003c0870011 0x27645874013819a) (w 0x20ec06b80290936 0x4c03d8327030e 0x23c0158ba903e6 0x6e00b8003010a)) (q (w 0xebc24d84710021 0xc9c41d8003010a 0x1ec0c380d704b2 0x3d8c124401f802e) (w 0x4c12c801f0053 0x1ac00d8003011e 0x50a00fc003011e 0x2f1c4dd842f1806)))) (q (q (q (w 0x5c0f58def07f2 0xee0018087010a 0x7e4031816500a9 0xee01580010076) (w 0x23ec39782650101 0xc04780130076 0x1bc6fa4045803e 0xec02280fb030e)) (q (w 0xc04782650026 0xbb2022c001003e 0x9941f04049840a 0x21ba025c6e5011e) (w 0x99400083e11bbe 0x11400f8003011e 0xc9c3d2883a803f 0x1d7c39780cd004e))) (q (q (w 0x21404789e511f6 0x1f43f04045824e 0x27943af80450832 0x27c0478085024e) (w 0x21c00b8ba9008b 0x14600f8003012e 0x10c3508021084d 0x58404c81f90476)) (q (w 0x2c156815f0692 0x49c4d180cd00ba 0x1441328017012e 0x7c0018085011e) (w 0x23ec39780810002 0xc047805104ca 0x6c40b280088017 0xc04b8087002e))))) (q (q (w 0x265402440218016 0x1bc0018097010e 0xc04780cd01f6 0x99400580210002) (w 0x2e001808f00a2 0x22a4282816f15e9 0x460c5883b0022 0xebc00882590199)) (w 0xc042812703d2 0x11400b800b003e 0x7c0018097010e 0x23))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1261683),(3,10403070086),(5,16711352435),(6,1761394),(7,124523971543201337426837529),(8,10201735283),(9,1097843),(11,1835123),(12,123157584494625),(13,136904969429107),(15,15771828339),(17,626472621913119009753502277747),(18,109413688991858),(19,11807051200052318363680),(20,1135043457754300448),(21,1925351),(22,65289816583986525561307271),(23,42041886290874743343336707613716054130),(24,76473745587107379572523122),(25,9335047882586253582369),(26,76473561155699288189919386),(27,74961296707196870489137184),(28,1761313),(29,9335174026806529417331),(30,10201014327),(31,7708172341678216737237175869120541),(32,1013430323218874415),(35,626472621913308165886392033327),(37,9150404800914471911471),(38,12148170866),(39,41875712291089792362099318012395249696),(41,238),(45,1013394588352782470),(46,139104932937909),(48,10335953031),(51,1135007172125720608),(52,9297861653860079493152),(53,10470228001),(56,84672060145711),(58,626472924034082618290936864800),(59,623996739915965253502684749856),(60,1117019163707097185),(62,856730678145897723134166622234),(63,10403127441),(65,9799082118),(66,1794203),(67,1269899),(70,12685041819),(71,1286299),(73,3579078208105467813910),(74,9335174017465445458034),(75,1269907),(80,103366039781530),(84,12282388594),(89,15100780694),(94,1253523),(96,15705358383),(97,16980091053),(98,12684992669),(99,12415631392),(100,147),(101,12684976283),(102,1269894),(104,15100747923),(105,1058446528081911922),(106,100616455241842),(120,1134992877669023777),(121,1035928529676689455),(132,1116978479159509025),(140,134155586691186),(143,103366375325810),(146,981870490338148385),(149,101167352037490),(150,136903292002418),(151,1099006961804787759),(156,15101034653),(158,1540253),(159,1053940179675463727),(160,8633769856713981050927),(161,123709823746192),(163,100616723710066),(164,9335174024612539990130),(166,15772041355),(171,16979935389),(175,79168864116768),(180,103366375194738),(181,128657558495279),(184,15772123275),(185,16980091048),(189,76472896852210410891444338),(190,8486322012607297814575),(191,120410617757850),(192,100615649935474),(193,1261718),(194,1261710),(195,1228942),(198,846777345394131058),(201,16980000925),(202,14698381490),(203,123155504037921),(204,131403921645682),(205,100614911615090),(216,139103321907373),(217,8633923003842873409583),(218,8486331036853211119663),(221,1139511322582794408),(224,1017933376915955826),(227,63473070155292609173970966),(230,972895730300936330),(232,118209782046834),(238,10268844167),(239,1139539910623338610),(241,14698299562),(245,139104932864208),(248,9298172442927037055132),(253,139103321694361),(257,1139514621855875240),(260,123709823811729),(264,1121520016904872050),(272,1053936882281431087),(276,10469253137),(300,12282110087),(302,1585390228499267676),(306,85772108693537),(311,10335953035),(344,66194370657973198062354454),(351,115461137539186),(358,12987516754069185331352),(359,1117019163639275552),(371,136904298438801),(383,12282175630),(390,10201341985),(410,9335174026812032729202),(450,175925887434800),(451,175925887434784),(469,1053936882281472047),(478,8486326530504804917295),(487,833264348562579503),(496,79168595681312),(524,704545),(528,819739804778512417),(530,8301597849650891300920),(580,126456051392551),(601,1117015867252736089),(652,8634098644228005576842),(699,53330005327897),(753,2213825487468602114080),(787,134705409581170),(806,139104933027954),(880,4665404862538723675837768451358734),(882,136351656902713),(895,1116992773615460380),(902,3383607),(919,3547457),(943,3514715),(947,3514721),(958,139103321661585),(985,413),(996,3758489632),(1055,1441290429693034528),(1060,14429913271),(1071,15033565265),(1082,1139539363686424690),(1085,16643465271),(1108,517964540790104090),(1111,1139547610761887858),(1119,15100723342),(1129,69519949891250188288655407),(1136,121510397894811),(1140,139103322218696),(1147,2029358041783033077782),(1149,432),(1162,1139547609419415666),(1180,995412625906122888),(1181,1139547610493419634),(1187,116560246309013),(1218,16644489273),(1220,1445686270402904086),(1233,9664077871),(1250,9335110970919087186035),(1266,428),(1276,139104060383445),(1297,824256599686324359),(1328,648596970684858415),(1335,9335174018562608398450),(1336,1139547609687761010),(1340,9298275974030614200352),(1363,1139547609419292786),(1372,1121530463137374361),(1373,15101264077),(1374,123705394077835),(1384,1139544861848600780),(1388,12282159242),(1390,1139547609688113266),(1398,123155772538913),(1402,9335169523761758806131),(1409,15101264080),(1415,15101296856),(1460,1139534415481356442),(1471,100065759387671),(1481,9298276030114432434290),(1483,65289816507438526236926088),(1496,136903761952921),(1521,1139547610761625714),(1535,9335174026812368273522),(1547,9187537010630480781426),(1551,1121523315305160857),(1554,96723215973965194959642656),(1555,1441290429693100064),(1578,131407344877615),(1580,131407546204387),(1592,4026990640),(1598,1121520014421336178),(1609,15101288605),(1612,12415533088),(1640,963870386017198219),(1652,15033565217),(1671,995415378779332754),(1714,1139544861848338604),(1751,14295900304),(1768,1008925627905581208),(1809,15101296848),(1839,136901614297260),(1857,136904298659993),(1926,103916131229862),(1969,16912711741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x44005804b0001 0x8c17940218006 0x3ec0dd81c30362 0x840d882210026) (w 0x400f8087002e 0x1da00fc0030016 0x13c01b402184ca 0x99403482f51092)) (q (w 0x4400f808f0042 0x2e00180010016 0x4600d803b0025 0x3a445f80151271) (w 0x4400981f10037 0x23c04284d3161e 0x4600b800b0006 0x4c6d7802d085d))) (q (q (w 0x1df44e28abb1606 0x2c0018097011e 0x29e440d401f802e 0x309437f837b06c2) (w 0x8647d872f00d2 0x49417e84251151 0x106440d810901e2 0x132c4a340238042)) (q (w 0xb6091811d05d2 0x3c4092803f1005 0xbd403484190212 0x1ecc3af87b1005a) (w 0x5400e802313ca 0x4c07481dd117e 0x49c0008011003e 0x2c0018085011e)))) (q (q (q (w 0x32645cb4011802e 0xcc4d1805d078e 0x7ac587853311d2 0x44001808f09a6) (w 0x5c005877d0002 0x268c4c287c88027 0x2bd42018142803f 0x7c0198b0f1c46)) (q (w 0x1df40008003011e 0x8e0058013002e 0x32c5308a230375 0x11c0d882ff011a) (w 0x43be80130046 0x5c0058003010e 0x6c06640138022 0x23c2698b0f03e2))) (q (q (w 0x5c0058003010a 0x1f4092401b8026 0x77401080238832 0x49c4f2875f019a) (w 0x8a010c085011e 0xbd44f280690ebe 0x298400a801d005a 0x8407582ff00fe)) (q (w 0x2c00880130036 0x21c09380170002 0xe0018085011e 0x4b42f088e10141) (w 0x5cc18e869d009a 0x193448a8aa715ba 0x1c34007400b866a 0xba008c8f705ba))))) (q (q (q (q (w 0x3c2bb40138c9a 0x140a0400f8f66 0x65c047826f0842 0x16001800115da) (w 0xac72f8ad90369 0x2a40a6800103be 0x2b640c040158006 0x61a00bc003010a)) (q (w 0x3200dcad9077a 0x305c0f1401d8006 0x55c2a1808502fe 0x179c6e889f9115e) (w 0xcd400585e518b2 0x42005cbff00a6 0x1224438842105f6 0x32440d88530fda))) (q (q (w 0x60c042800101ae 0x74005802b010a 0x24c423400b8006 0x214c3f68b7f0023) (w 0x20ec00580011036 0xb3c000400b803a 0xac429830d0043 0x1d9c12e400b8016)) (q (w 0x2b441c385050e5a 0x2a9c6b28dd10692 0x4c17a831d0346 0x14001864d00ba) (w 0x21c2009c00b003a 0x206c42987ed001e 0x400580050026 0x4404282b0801f)))) (q (q (q (w 0x206c42987ed16fe 0x7441d80050966 0x16000800b001e 0x7441d803d02f9) (w 0x2e40d80010056 0x3e03081030305 0xc32685250069 0x2c0b5842100ce)) (q (w 0x1464980850002 0x44210801e8023 0x2c0b58085001e 0x46001800d0002) (w 0x462a887500e9 0x842009c00300a6 0x8e00880050006 0xb9c016ccd100e1))) (q (q (w 0x1c94013808f0166 0x1400980230f66 0x1aa009c0010016 0x8e009800505ce) (w 0x994047802d0165 0x400980390046 0x71a009c81b000a 0x3245bf886f1a1e)) (q (w 0x824254883b0006 0x206c00f87ed10de 0x443a801d1076 0x4400580050006) (w 0x3a002c0130dca 0x3400f8029011e 0xc00080050192 0x23c21040058026)))))) (q (q (q (q (q (w 0x1600280c900d6 0x612005c0c70255 0x34c007c2370756 0x21400b81e3032a) (w 0xc00280a90002 0x178468786a48023 0x6ec0b982cb057e 0xbb407981c30642)) (q (w 0x214c56c807901aa 0x54015801d0382 0x2a4000814d03be 0x4e0088003000a) (w 0x25c28c81e702f5 0x3fc09f80d505da 0x14054800103a2 0x1d8c16640158006))) (q (q (w 0x64c00980150f66 0x4400180050152 0x1cb43b382cc8027 0xbb404782f5184e) (w 0x7400180a90302 0x4e00280110026 0x14c005c5a90015 0x2b641a4814d0b1e)) (q (w 0x70400980fb031a 0xc00280a9003a 0x23c00c40118022 0x46002801115da) (w 0x4645c986790399 0x25c0048519004a 0x3fc09f80d505da 0xc054800103a2)))) (q (q (q (w 0x78c00781948027 0x70c1014019810a 0x3ec2f380d5023e 0x7400b80090382) (w 0xc0cc80a9029a 0x78c02b8b68803b 0xc0548085002e 0x8c00581c08047)) (q (w 0x5462a81b30692 0x1402981b1003a 0x2e00880010006 0x2a40a6802b0035) (w 0x3c3200ac0030002 0x268c1bc85e30356 0x7e411b83490082 0x5c0f18195157a))) (q (q (w 0x400180a9010a 0xd2455e815e802f 0xc0548169027e 0x146406a401b8002) (w 0x6c043809715b2 0x5400980170382 0x4400280030016 0x51c00781688017)) (q (w 0x992007c0030002 0x3c04780cd04b2 0x16002800b002a 0x2ec455c852d14dd) (w 0xc02e81490c9a 0x7ec002400b800a 0x101c5d8893a801f 0x30c0188be30b3e))))) (q (q (q (q (w 0x4bc0d4809514e2 0x1934029805d1572 0xc00280010016 0x461a4813c8017) (w 0x4e05e81dd0105 0x268c0af8011107d 0x2c3d987250026 0x2e00280010056)) (q (w 0x140008013003d 0x9bc0a0400b8016 0xc00081dd019a 0xac6748011800a) (w 0x4c00240158016 0x34469883a8027 0x4c4d1800310be 0x1a006c001002a))) (q (q (w 0x34445f818501d2 0xbd41f04015800a 0x340028e830026 0x2e00580210002) (w 0xa2c06b89890709 0x5c40a681830692 0x4e0008a61000e 0x1df400bc2290fad)) (q (w 0x2c006800f000a 0x189c1e785b2801f 0x40428019030a 0x31409c40198006) (w 0x19f400c81a90a92 0x10bc6d785c30776 0x2c3c60f8abb1606 0x142698c7d1d06)))) (q (q (q (w 0x3d8c63840198006 0x31c200dc10905fa 0x6c09c8349130a 0xac00889a30032) (w 0x4007800b1036 0x1c02d400f801a 0x1e00280d103ba 0x1b8407480b30451)) (q (w 0x2c0c17a841b0026 0x34400084d31d06 0x1b440d8419000a 0x21ec0094011802a) (w 0x4400b80b301d2 0x1440d80d1002a 0x2c00389a3001e 0x3c0608001001a))) (q (w 0x66c17f40018002 0x60404380970012 0x14001800101d6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h31 h32 h39 h55 h56 h59 h61 h79 h80 h95 h96 h97 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3956,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1037,(R u98 Z1942 98),Z2787⟩,⟨(R u79 Z340 79),Z1214,(R Z2191 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨Z558,Z1404,(R Z2326 u125 125),Z3540⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 Z1623 32),(R (R Z2487 u80 80) u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),(R u39 Z2016 39),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u1 Z415 1),Z1268,Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z614 u80 80),(R Z1446 u96 96),Z2356,Z3596⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1765 39),Z2623,Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4124,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R Z2089 u33 33),Z2972⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2256,Z3325⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),Z2376,Z3684⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2673 u50 50) u56 56),Z3885⟩⟩,⟨⟨⟨Z281,Z4156,Z281,Z281⟩,Z1168,(R u34 Z2132 34),(R Z3016 u114 114)⟩,⟨Z528,Z1369,Z2281,Z3452⟩,⟨Z695,(R u32 Z1516 32),(R u127 (R u79 Z2424 79) 127),Z3756⟩,⟨(R u18 Z983 18),(R (R Z1899 u97 97) u103 103),Z2733,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3960,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),(R u98 Z1949 98),(R (R Z2800 u114 114) u120 120)⟩,⟨Z363,(R (R Z1234 u96 96) u120 120),Z2197,Z3177⟩,⟨Z572,(R u32 Z1412 32),Z2331,Z3553⟩,⟨(R (R u79 Z776 79) u95 95),(R u32 (R Z1630 u31 31) 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3806⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u18 Z1081 18),Z2052,Z2948⟩,⟨(R u1 Z423 1),Z1280,Z2233,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z625,Z1455,Z2361,Z3616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1793 u97 97) u103 103),Z2633,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,Z2096,(R Z2990 u50 50)⟩,⟨Z488,(R u82 Z1328 82),Z2261,Z3335⟩,⟨(R u79 Z657 79),Z1500,Z2380,Z3716⟩,⟨Z960,(R u98 Z1839 98),(R (R Z2696 u114 114) u120 120),Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1177 u95 95),(R u98 Z2151 98),Z3087⟩,⟨(R u79 Z543 79),(R Z1388 u95 95),Z2298,Z3489⟩,⟨Z715,Z1535,Z2448,Z3763⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z2742,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u39 Z1965 39),(R u127 Z2847 127)⟩,⟨Z391,Z1247,(R Z2217 u123 123),(R Z3201 u61 61)⟩,⟨Z593,Z1424,Z2339,Z3575⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩⟩,⟨⟨⟨Z185,Z4064,Z185,Z185⟩,(R u18 Z1089 18),Z2064,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),Z2241,(R u63 Z3267 63)⟩,⟨(R Z639 u15 15),(R (R Z1471 u31 31) u61 61),Z2365,Z3620⟩,⟨Z926,Z1799,(R Z2642 u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),Z2109,Z2995⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2267,Z3349⟩,⟨Z663,(R u32 Z1504 32),(R u63 (R u39 Z2390 39) 63),Z3722⟩,⟨(R Z964 u81 81),Z1852,Z2710,Z3909⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z4164 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1182,(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨Z547,(R (R Z1392 u95 95) u123 123),Z2303,Z3496⟩,⟨(R Z720 u80 80),(R Z1547 u96 96),Z2458,Z3773⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R Z2750 u125 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,(R (R u39 Z1984 39) u55 55),Z2922⟩,⟨(R Z403 u80 80),Z1262,(R Z2222 u123 123),Z3223⟩,⟨Z606,Z1436,Z2344,Z3586⟩,⟨Z795,Z1746,(R (R Z2616 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4119,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2076,Z2965⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2252,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u79 Z647 79),Z1481,Z2370,Z3672⟩,⟨Z937,(R u34 Z1813 34),Z2647,Z3881⟩⟩,⟨⟨⟨Z244,Z4140,Z244,Z244⟩,Z1156,(R Z2115 u97 97),Z3004⟩,⟨Z515,(R (R Z1363 u31 31) u59 59),Z2271,Z3439⟩,⟨Z674,(R u32 Z1512 32),(R u127 Z2411 127),Z3735⟩,⟨(R u18 Z971 18),(R u39 Z1868 39),(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨Z329,(R u32 Z1196 32),Z2170,Z3113⟩,⟨Z554,(R u32 Z1399 32),Z2315,Z3524⟩,⟨(R u79 Z763 79),(R Z1552 u96 96),(R Z2482 u128 128),Z3787⟩,⟨Z1023,(R u98 Z1932 98),Z2762,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3957 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u98 Z1943 98),Z2788⟩,⟨(R u79 Z343 79),(R (R Z1230 u96 96) u120 120),(R Z2193 u59 59),(R Z3121 u123 123)⟩,⟨Z562,(R u32 Z1406 32),(R Z2328 u125 125),Z3542⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u32 (R Z1627 u31 31) 32),Z2488,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),(R u39 Z2018 39),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u1 Z417 1),Z1273,Z2229,(R Z3228 u125 125)⟩,⟨(R Z616 u80 80),Z1447,Z2357,Z3613⟩,⟨(R u82 Z906 82),Z1780,Z2624,Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4127,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z2091,Z2977⟩,⟨Z455,(R u82 Z1322 82),Z2257,Z3327⟩,⟨Z653,(R (R Z1497 u95 95) u125 125),Z2377,Z3686⟩,⟨Z951,(R u98 Z1836 98),Z2681,Z3886⟩⟩,⟨⟨⟨Z282,Z4157,Z282,Z282⟩,Z1171,(R u34 Z2134 34),(R Z3017 u114 114)⟩,⟨Z532,Z1370,Z2283,Z3456⟩,⟨Z703,Z1532,(R u127 (R u79 Z2427 79) 127),Z3758⟩,⟨(R u18 Z985 18),(R (R Z1900 u97 97) u103 103),Z2736,Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R Z1046 u17 17),(R u98 Z1950 98),(R (R Z2802 u114 114) u120 120)⟩,⟨Z369,Z1235,Z2200,(R Z3198 u61 61)⟩,⟨Z581,(R u32 Z1413 32),Z2332,Z3560⟩,⟨Z788,(R u32 (R Z1631 u31 31) 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩⟩,⟨⟨⟨Z175,(R (R Z4061 u56 56) u120 120),Z175,Z175⟩,(R u18 Z1083 18),Z2055,Z2958⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),Z2235,(R u127 Z3260 127)⟩,⟨Z628,Z1464,Z2362,Z3617⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),Z2636,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4131,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,Z2102,(R Z2991 u50 50)⟩,⟨Z497,(R u82 Z1329 82),Z2262,Z3337⟩,⟨(R u79 Z658 79),(R u32 Z1501 32),Z2382,Z3718⟩,⟨Z961,(R u98 Z1840 98),(R (R Z2699 u114 114) u120 120),Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4161,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1179 u95 95),(R u98 Z2152 98),Z3091⟩,⟨(R u79 Z544 79),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3491⟩,⟨Z716,Z1536,Z2450,Z3764⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z2745,Z3935⟩⟩⟩,⟨⟨⟨⟨Z113,Z4040,Z113,Z113⟩,Z1057,(R (R u39 Z1979 39) u55 55),(R u127 Z2850 127)⟩,⟨(R Z400 u80 80),Z1248,Z2218,Z3220⟩,⟨Z594,Z1428,Z2341,Z3577⟩,⟨Z792,(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R u18 Z1094 18),Z2065,(R Z2962 u123 123)⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),Z2242,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R Z640 u15 15),(R (R Z1473 u31 31) u61 61),Z2367,Z3632⟩,⟨Z934,(R u34 Z1802 34),(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4137 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z2997⟩,⟨(R Z510 u66 66),Z1341,Z2268,Z3375⟩,⟨Z664,Z1507,(R u63 Z2394 63),Z3724⟩,⟨(R Z966 u81 81),(R u39 Z1854 39),(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4165,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1184 32),(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),Z2307,Z3498⟩,⟨(R Z721 u80 80),(R Z1548 u96 96),Z2459,Z3774⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),(R Z2751 u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4046 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z2011,Z2932⟩,⟨(R Z404 u80 80),Z1264,Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨Z607,Z1440,Z2345,Z3589⟩,⟨(R u32 Z796 32),(R u39 Z1751 39),(R (R Z2619 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨Z194,(R (R Z4120 u56 56) u120 120),Z194,Z194⟩,(R u82 Z1109 82),Z2077,Z2966⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2253,Z3317⟩,⟨(R u79 Z648 79),Z1490,Z2371,Z3680⟩,⟨(R Z941 u17 17),(R u98 Z1826 98),Z2655,Z3882⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4153,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1158,(R u34 Z2125 34),Z3007⟩,⟨Z516,(R (R Z1364 u31 31) u59 59),Z2273,Z3441⟩,⟨Z675,(R u32 Z1513 32),(R u127 Z2414 127),Z3737⟩,⟨(R u18 Z972 18),Z1886,Z2727,Z3917⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1199 32),Z2172,Z3117⟩,⟨(R u79 Z555 79),(R u32 Z1400 32),Z2320,Z3536⟩,⟨(R u79 Z765 79),(R u32 Z1617 32),(R (R Z2484 u80 80) u128 128),Z3789⟩,⟨Z1025,(R u98 Z1936 98),(R (R Z2775 u50 50) u56 56),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u98 Z1944 98),Z2789⟩,⟨(R Z349 u103 103),(R (R Z1232 u96 96) u120 120),(R Z2195 u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨Z565,(R u32 Z1407 32),Z2329,Z3543⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u32 (R Z1628 u31 31) 32),Z2499,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u39 Z2020 39),Z2946⟩,⟨(R u1 Z420 1),Z1274,Z2230,(R Z3229 u128 128)⟩,⟨(R Z617 u80 80),Z1452,Z2358,Z3614⟩,⟨(R u82 Z907 82),Z1781,Z2626,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2093,Z2978⟩,⟨(R Z483 u2 2),(R u82 Z1323 82),Z2258,Z3328⟩,⟨Z654,(R Z1498 u125 125),Z2378,Z3688⟩,⟨Z952,(R u98 Z1837 98),Z2682,Z3895⟩⟩,⟨⟨⟨Z287,(R (R Z4158 u56 56) u120 120),Z287,Z287⟩,Z1174,(R u98 Z2145 98),Z3071⟩,⟨(R u79 Z539 79),Z1375,Z2285,Z3458⟩,⟨Z704,Z1533,Z2435,Z3760⟩,⟨(R u82 Z997 82),(R (R Z1901 u97 97) u103 103),Z2738,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4030 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u39 Z1959 39),(R (R Z2805 u114 114) u120 120)⟩,⟨Z372,Z1236,Z2201,(R Z3199 u61 61)⟩,⟨Z584,Z1418,Z2333,Z3572⟩,⟨(R u32 Z789 32),(R u32 Z1632 32),Z2525,Z3816⟩⟩,⟨⟨⟨Z176,Z4062,Z176,Z176⟩,(R u18 Z1087 18),(R (R Z2058 u103 103) u120 120),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R Z1285 u81 81),Z2236,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),Z2363,Z3618⟩,⟨Z922,(R (R Z1795 u97 97) u103 103),Z2639,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4132,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z2103,Z2992⟩,⟨Z498,(R u82 Z1331 82),Z2265,Z3339⟩,⟨(R u79 Z659 79),(R u32 Z1502 32),(R u63 Z2385 63),Z3719⟩,⟨Z962,(R u98 Z1841 98),Z2700,Z3907⟩⟩,⟨⟨⟨Z300,(R (R Z4162 u56 56) u120 120),Z300,Z300⟩,(R Z1180 u95 95),(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨(R u79 Z545 79),(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3493⟩,⟨(R Z718 u80 80),Z1545,Z2453,Z3765⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R Z2747 u125 125),(R (R Z3936 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,(R (R u39 Z1982 39) u55 55),(R (R Z2855 u103 103) u120 120)⟩,⟨(R Z401 u80 80),(R Z1259 u17 17),(R Z2219 u123 123),Z3221⟩,⟨Z595,Z1429,Z2342,Z3578⟩,⟨(R u32 Z793 32),(R u98 Z1739 98),Z2594,Z3833⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4115,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1103 82),Z2067,(R Z2963 u125 125)⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2249,(R u63 Z3270 63)⟩,⟨(R u79 Z645 79),Z1478,Z2368,Z3639⟩,⟨Z935,(R u34 Z1810 34),(R Z2645 u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z2998⟩,⟨(R Z511 u66 66),Z1343,Z2269,Z3417⟩,⟨Z669,Z1509,(R u63 (R u39 Z2396 39) 63),Z3725⟩,⟨(R Z967 u81 81),(R u39 Z1866 39),(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4166,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u32 Z1187 32),(R u98 Z2161 98),Z3111⟩,⟨(R u79 Z550 79),Z1394,Z2309,Z3506⟩,⟨(R Z723 u80 80),(R Z1549 u96 96),Z2460,Z3784⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R Z2752 u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u39 Z2013 39),(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z405 u80 80),Z1265,Z2224,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z612 u80 80),(R Z1441 u96 96),Z2348,Z3591⟩,⟨(R u32 Z797 32),(R u39 Z1763 39),(R (R Z2620 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4122,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1113 82),Z2080,Z2968⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2254,Z3318⟩,⟨Z650,(R Z1494 u95 95),Z2374,Z3682⟩,⟨Z948,(R u98 Z1827 98),Z2656,Z3883⟩⟩,⟨⟨⟨Z275,(R (R Z4154 u56 56) u120 120),Z275,Z275⟩,Z1161,(R u34 Z2128 34),(R Z3013 u114 114)⟩,⟨Z521,(R (R Z1366 u31 31) u59 59),Z2275,Z3445⟩,⟨Z678,(R u32 Z1514 32),(R u127 (R u79 Z2418 79) 127),Z3738⟩,⟨(R u18 Z974 18),Z1887,Z2729,Z3918⟩⟩,⟨⟨Z332,(R Z1205 u56 56),Z2174,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z556 79),(R u32 Z1401 32),(R Z2323 u125 125),Z3538⟩,⟨(R u79 Z768 79),(R u32 Z1618 32),(R (R Z2485 u80 80) u128 128),Z3791⟩,⟨Z1027,(R u98 Z1937 98),(R (R Z2776 u50 50) u56 56),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u98 Z1948 98),Z2799⟩,⟨Z362,(R (R Z1233 u96 96) u120 120),(R Z2196 u59 59),(R Z3123 u128 128)⟩,⟨Z571,(R u32 Z1411 32),Z2330,Z3546⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u32 (R Z1629 u31 31) 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R u18 Z1077 18),Z2029,Z2947⟩,⟨(R u1 Z421 1),Z1277,Z2232,(R u63 Z3235 63)⟩,⟨Z618,Z1453,Z2359,Z3615⟩,⟨(R u82 Z910 82),Z1792,Z2632,Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4129 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),Z2094,(R Z2989 u50 50)⟩,⟨Z486,(R u82 Z1325 82),Z2259,Z3333⟩,⟨(R u79 Z656 79),(R (R Z1499 u95 95) u125 125),Z2379,Z3697⟩,⟨Z953,(R u98 Z1838 98),Z2693,Z3896⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3085⟩,⟨Z541,Z1381,(R Z2297 u61 61),Z3488⟩,⟨Z707,Z1534,Z2446,Z3762⟩,⟨(R u82 Z998 82),Z1905,Z2739,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u39 Z1962 39),(R u127 Z2843 127)⟩,⟨Z383,Z1242,Z2205,(R Z3200 u61 61)⟩,⟨Z588,Z1423,Z2336,Z3574⟩,⟨Z790,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3817⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u18 Z1088 18),(R (R Z2060 u103 103) u120 120),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z434 65),(R Z1286 u81 81),Z2240,(R u63 Z3265 63)⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),Z2364,Z3619⟩,⟨Z924,(R (R Z1798 u97 97) u103 103),(R Z2641 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4135,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,Z2106,Z2994⟩,⟨Z501,(R u82 Z1332 82),Z2266,Z3341⟩,⟨(R u79 Z660 79),(R u32 Z1503 32),(R u63 Z2388 63),Z3721⟩,⟨Z963,Z1850,Z2706,Z3908⟩⟩,⟨⟨⟨(R u39 Z307 39),(R (R Z4163 u56 56) u120 120),(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1181 u95 95),(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨Z546,(R Z1391 u123 123),(R Z2302 u61 61),Z3495⟩,⟨(R Z719 u80 80),Z1546,Z2456,Z3769⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R Z2748 u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R (R u39 Z1983 39) u55 55),Z2912⟩,⟨Z402,(R Z1260 u17 17),(R Z2221 u123 123),Z3222⟩,⟨Z600,Z1430,Z2343,Z3579⟩,⟨(R u32 Z794 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4118,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2070,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),Z2250,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u79 Z646 79),Z1479,Z2369,Z3641⟩,⟨Z936,(R u34 Z1811 34),(R Z2646 u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4139,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3003⟩,⟨Z512,Z1355,Z2270,Z3432⟩,⟨Z671,Z1510,(R u63 (R u39 Z2399 39) 63),Z3733⟩,⟨Z970,(R u39 Z1867 39),(R (R Z2724 u55 55) u61 61),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4167,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1190 32),(R u98 Z2163 98),Z3112⟩,⟨(R u79 Z551 79),(R u32 Z1395 32),Z2313,Z3521⟩,⟨(R u79 Z761 79),(R Z1550 u96 96),Z2472,Z3786⟩,⟨(R u82 Z1012 82),Z1929,Z2753,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u81 81),(R u39 Z2015 39),(R (R Z2934 u59 59) u61 61)⟩,⟨Z406,Z1267,Z2227,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z613 u80 80),(R Z1442 u96 96),Z2349,Z3595⟩,⟨(R u18 Z890 18),(R u39 Z1764 39),Z2621,Z3847⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4123,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z2083,Z2969⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),Z2255,Z3321⟩,⟨Z651,(R (R Z1495 u95 95) u125 125),Z2375,Z3683⟩,⟨Z949,(R u98 Z1828 98),(R (R Z2670 u50 50) u56 56),Z3884⟩⟩,⟨⟨⟨Z277,Z4155,Z277,Z277⟩,Z1167,(R u34 Z2131 34),(R Z3015 u114 114)⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),Z2276,Z3451⟩,⟨Z694,(R u32 Z1515 32),(R u127 Z2420 127),Z3739⟩,⟨(R u18 Z981 18),Z1898,Z2730,Z3923⟩⟩,⟨⟨(R u79 Z334 79),Z1211,Z2179,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z557 79),Z1403,(R Z2325 u125 125),Z3539⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u32 Z1620 32),(R (R Z2486 u80 80) u128 128),Z3792⟩,⟨Z1032,(R u98 Z1938 98),(R (R Z2779 u50 50) u56 56),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
