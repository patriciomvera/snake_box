import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2577050 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 1433647) (lf 7852433491) (lf 7852630109)) (node (lf 10035389090457605750792) (lf 16443220149) (lf 14832853203) (lf 3195205)) (node (lf 50029725442067) (lf 680003) (lf 893029) (lf 3416479)) (node (lf 30239724216359) (lf 7315529805) (lf 62129722695761) (lf 11678277678))) (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 12617996332616565440534) (lf 3449251)) (node (lf 12013756563) (lf 100617260679318) (lf 53332555767837) (lf 3490135)) (node (lf 12550627475) (lf 1026937276964864194) (lf 127558852821158) (lf 102264245534736)) (node (lf 8486285992611741450374) (lf 1504253957957566478) (lf 64329148555315) (lf 15435874339))) (node (node (node (lf 900812294652559497) (lf 126458467762266) (lf 900812294652559497) (lf 900812294652559497)) (lf 797232803100295312) (lf 53332287348761) (lf 3424553)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 995415378645057692) (lf 3424615)) (node (lf 1286297) (lf 1035937878814244998) (lf 136904835915945) (lf 100065759117336)) (node (lf 32438747504683) (lf 62128917192721) (lf 7852679253) (lf 123156980039726))) (node (node (node (lf 95118293049483) (lf 16107044965) (lf 95118293049483) (lf 95118293049483)) (lf 133603213631667) (lf 123709622509721) (lf 3522871)) (node (lf 14429642887) (lf 499765) (lf 15101305049) (lf 3506545)) (node (lf 1400995) (lf 1663051) (lf 130307900137643) (lf 95667980976156)) (node (lf 8633913991695816810658) (lf 102157552558725185994768402) (lf 206716307144792) (lf 126456051843126)))) (node (node (node (node (lf 1138823) (lf 14631329882) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 14832804051) (lf 208914994790460)) (node (lf 7674638247921714299016) (lf 170427993702438) (lf 14698504347) (lf 3342661)) (node (lf 50031738707987) (lf 1728707) (lf 1941733) (lf 3359103)) (node (lf 56628540203047) (lf 15906480331) (lf 1657386792527921200) (lf 12483584058))) (node (node (node (lf 10134610055) (lf 119861129461846) (lf 10134610055) (lf 10134610055)) (lf 3288719377) (lf 118211661586583) (lf 3383707)) (node (lf 1220629) (lf 136901614297257) (lf 6241820701) (lf 3490139)) (node (lf 14698373275) (lf 4899528711) (lf 66528037642343) (lf 119856431841296)) (node (lf 3288670247) (lf 6510223437) (lf 1666395641519816754) (lf 16107044899))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 66526963769429) (lf 3359023)) (node (lf 47832446984211) (lf 12550824107) (lf 794719) (lf 3309929)) (node (lf 1843353) (lf 7047028807) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 58827831894059) (lf 132505178546321) (lf 112434528969722038816768052) (lf 128654538260526))) (node (node (node (lf 1140973575) (lf 16643981413) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3473723)) (node (lf 1253401) (lf 103916399665309) (lf 1859683) (lf 3424627)) (node (lf 10773348927599370633250) (lf 6107521035) (lf 7584194667) (lf 13087506460)) (node (lf 1417261) (lf 118211795902611) (lf 136904835801273) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 1597541) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 14564368533) (lf 3162371)) (node (lf 3422773267) (lf 101717107957927) (lf 53332555817037) (lf 3457359)) (node (lf 10537361547) (lf 1679555) (lf 57731273482279) (lf 3473791)) (node (lf 127005338443943) (lf 14832738445) (lf 132506789224625) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 3288670225) (lf 118761685827734) (lf 3391773)) (node (lf 99516071190675) (lf 833265998702641304) (lf 123709890977949) (lf 3440993)) (node (lf 10478164998020038606868) (lf 6912794631) (lf 66528037642313) (lf 128652524994576)) (node (lf 10920940892388331929608) (lf 5436416017) (lf 134706483716307) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 53332287234073) (lf 3522863)) (node (lf 10268893319) (lf 1548349) (lf 1843297) (lf 3457387)) (node (lf 15100747921) (lf 14564270279) (lf 59930565173323) (lf 15369175064)) (node (lf 102816082665643) (lf 1728595) (lf 136905641074869) (lf 102266795671606))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 11363716799950764785684) (lf 9150562459341049888920) (lf 3375425)) (node (lf 1261056275853246472) (lf 103915929829532) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 1417385) (lf 120410282221707) (lf 7584194605) (lf 10469810204)) (node (lf 7315365933) (lf 133605092909203) (lf 136904768684216) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 15704342595) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 1761367) (lf 3285391)) (node (lf 14161191059) (lf 828762948696850582) (lf 51133398294557) (lf 3277139)) (node (lf 120407060603027) (lf 1876169) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 127005875364007) (lf 5436432399) (lf 132506722107568) (lf 15033172003))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849709) (lf 66526426882133) (lf 3309861)) (node (lf 954862087250813074) (lf 1531963) (lf 123709890863261) (lf 3162467)) (node (lf 1269903) (lf 118210990497927) (lf 136905372803303) (lf 85772107743256)) (node (lf 12416589993) (lf 62128917192781) (lf 1099011914909499570) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 15435874405) (lf 13624500363) (lf 13624500363)) (lf 100617462112403) (lf 123709622509781) (lf 3359031)) (node (lf 12282159251) (lf 499771) (lf 1585320401457348688) (lf 3408241)) (node (lf 352291) (lf 15638077641) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 129205167038635) (lf 63228026216531) (lf 2039929) (lf 119858981978166))) (node (node (node (lf 11745239183) (lf 136355146301546) (lf 11745239183) (lf 11745239183)) (lf 12685090997) (lf 12765570287955625001034) (lf 3506497)) (node (lf 14564139161) (lf 2621488) (lf 8929278099347788546210) (lf 3187075)) (node (lf 1876141) (lf 5436448843) (lf 132507057627309) (lf 131951865233436)) (node (lf 12685025453) (lf 8929206032956583854226) (lf 1925339) (lf 126456320278586))))) (node (node (node (node (node (lf 548871) (lf 14362001475) (lf 548871) (lf 548871)) (lf 26941189349415) (lf 7852466261) (lf 7852499005)) (node (lf 11879456911) (lf 9002857885867424759956) (lf 121510733439131) (lf 3227973)) (node (lf 32437539397643) (lf 811075) (lf 958565) (lf 3441021)) (node (lf 30239321546759) (lf 7315628109) (lf 62129722499121) (lf 12214255651))) (node (node (node (lf 4764917767) (lf 16241942642) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 119311441748167) (lf 3482023)) (node (lf 14161240211) (lf 101717107974297) (lf 6510321741) (lf 3178841)) (node (lf 14698111123) (lf 1630279) (lf 127558852591782) (lf 9664225296)) (node (lf 8486322021408760414342) (lf 1504253957957533710) (lf 64329148424243) (lf 15436374118))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 1080961228892078224) (lf 66526426882121) (lf 3162411)) (node (lf 30238247673863) (lf 12685107379) (lf 1008927826794610844) (lf 3457383)) (node (lf 1286289) (lf 1035945575395639430) (lf 136905372803273) (lf 102264782405656)) (node (lf 58827026571307) (lf 132506252353741) (lf 7852679221) (lf 11677769774))) (node (node (node (lf 918828892453732493) (lf 16108003440) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945163411) (lf 136903762043081) (lf 3359035)) (node (lf 14429905047) (lf 4094009373) (lf 15101305041) (lf 3539313)) (node (lf 1466531) (lf 6107537483) (lf 15772442795) (lf 100066027552796)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 206716307046488) (lf 128655075131446)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 16443416787) (lf 208914994659388)) (node (lf 1204243) (lf 170427993702422) (lf 990912328639266970) (lf 3211591)) (node (lf 50031738707979) (lf 1859779) (lf 2007269) (lf 3383707)) (node (lf 56628540137479) (lf 14832771277) (lf 1657386792527724592) (lf 1597475))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 118761685926086) (lf 3457297)) (node (lf 15944596496403) (lf 136901614297241) (lf 6241755165) (lf 3318163)) (node (lf 8043618171440365453450) (lf 56630687899719) (lf 62129454243913) (lf 123154966773776)) (node (lf 7046766631) (lf 7583965261) (lf 1666395641519685682) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 15033213024) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 53332287332377) (lf 3408175)) (node (lf 47832446984199) (lf 12550824091) (lf 6376087639) (lf 3342697)) (node (lf 1843345) (lf 5973352521) (lf 9150634525732254580904) (lf 119856968712216)) (node (lf 58827026554891) (lf 132506252353681) (lf 136905641320661) (lf 131953073193006))) (node (node (node (lf 3154255887) (lf 16644874360) (lf 3154255887) (lf 3154255887)) (lf 1482805) (lf 136904298930377) (lf 3506491)) (node (lf 1261021641035644936) (lf 103916399599773) (lf 63229100089443) (lf 3506547)) (node (lf 1384611) (lf 7181262859) (lf 7315742797) (lf 117658213859356)) (node (lf 7315234859) (lf 120410819158163) (lf 136905574121688) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 1876163) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 16443482325) (lf 3187075)) (node (lf 5570256915) (lf 101717107957911) (lf 6510321755) (lf 3490127)) (node (lf 12550643867) (lf 1745091) (lf 1612345848116297798) (lf 3506559)) (node (lf 100616656707719) (lf 15906480269) (lf 132506990739664) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 128657222615126) (lf 13356032135) (lf 13356032135)) (lf 7583703081) (lf 118211594469526) (lf 3178789)) (node (lf 99516339626131) (lf 1116994424628740248) (lf 121510733455517) (lf 3490145)) (node (lf 10478164998020038606860) (lf 56630687883271) (lf 66528037642281) (lf 131951059927056)) (node (lf 11879653543) (lf 7584096337) (lf 16309313747) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 3277107)) (node (lf 12282175639) (lf 4094124085) (lf 53332555800657) (lf 3309933)) (node (lf 123155772539024) (lf 15638012103) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 96218878664843) (lf 50033618231379) (lf 1117027414004498644) (lf 12214362166))) (node (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 12416622771) (lf 9150593986187708924056) (lf 3408193)) (node (lf 12416393367) (lf 21475328048) (lf 133606435250403) (lf 3424633)) (node (lf 1482921) (lf 1053962173263995074) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 11879686315) (lf 8929206034056162730178) (lf 1990891) (lf 123157785346106)))) (node (node (node (node (lf 873787397950750854) (lf 15705071722) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 12617996333166656897094) (lf 3293443)) (node (lf 10403111059) (lf 101167352135846) (lf 6241869901) (lf 3359063)) (node (lf 102814874558603) (lf 1745101) (lf 128108608643239) (lf 10939924496)) (node (lf 127005338427527) (lf 6375923727) (lf 1085497268139327664) (lf 15033720928))) (node (node (node (lf 40133852274697) (lf 123159932829786) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 48934106603545) (lf 3326245)) (node (lf 954862087519273109) (lf 1414163272303001642) (lf 1008927827197329612) (lf 3309923)) (node (lf 1237135) (lf 127008023044231) (lf 132506789404873) (lf 10200834072)) (node (lf 15637815465) (lf 53331750395921) (lf 2007157) (lf 13087653934))) (node (node (node (lf 7453250302387237781643) (lf 15436914790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133602945179827) (lf 136903762043093) (lf 3408183)) (node (lf 14429642899) (lf 4094124085) (lf 1585320401457315920) (lf 3441009)) (node (lf 417827) (lf 14027399305) (lf 15906726115) (lf 136349643374616)) (node (lf 102816082649227) (lf 50033618214931) (lf 66528306077785) (lf 123157516910646))) (node (node (node (lf 11745222795) (lf 133057014022256) (lf 11745222795) (lf 11745222795)) (lf 12416622741) (lf 12765570287955625000986) (lf 3522881)) (node (lf 7969822186296669536392) (lf 1597507) (lf 1876069) (lf 3219847)) (node (lf 1876149) (lf 6241755211) (lf 1080994218402152620) (lf 133051376877596)) (node (lf 11879686285) (lf 1744981) (lf 1925307) (lf 128655343566906))))) (node (node (node (node (node (lf 548883) (lf 14362894422) (lf 548883) (lf 548883)) (lf 26941189349391) (lf 7852499029) (lf 7315628093)) (node (lf 14026940559) (lf 1499191) (lf 14698569931) (lf 3260741)) (node (lf 50029725442059) (lf 1630403) (lf 1876195) (lf 3473789)) (node (lf 56628540153895) (lf 14027432139) (lf 62129454063665) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 119311441748119) (lf 3514795)) (node (lf 14161436819) (lf 136901614297269) (lf 53332555702301) (lf 3359067)) (node (lf 12550627467) (lf 5839069255) (lf 127008761233574) (lf 13087408144)) (node (lf 8486322024707295297670) (lf 1504253957554880526) (lf 63228563054643) (lf 15704342563))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 48934106505241) (lf 3244331)) (node (lf 47830433718279) (lf 12685107371) (lf 6510338139) (lf 3506535)) (node (lf 1843357) (lf 5436416071) (lf 136905372803241) (lf 10201096216)) (node (lf 58827831877675) (lf 132505178579089) (lf 8121131093) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 136903762043033) (lf 3391803)) (node (lf 118209782145159) (lf 499757) (lf 15101272273) (lf 3359091)) (node (lf 1859747) (lf 7181279307) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 136905641238745) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 1360113478899384334) (lf 14832836821) (lf 208914457788476)) (node (lf 1812127763) (lf 170427993604118) (lf 1810525) (lf 3342663)) (node (lf 10404224881745549475850) (lf 11953940565911115726914) (lf 1892455) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1657386792259289136) (lf 1335363))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 118761685926038) (lf 3424537)) (node (lf 29139004497941) (lf 136901614280857) (lf 123709890978005) (lf 3375457)) (node (lf 1286173) (lf 6912925767) (lf 66527500755017) (lf 15369109520)) (node (lf 7046832169) (lf 5436448785) (lf 1666395090623021106) (lf 16241279011))) (node (node (node (lf 9597722763) (lf 15369764960) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 66526426865689) (lf 3440943)) (node (lf 10268893331) (lf 12550758555) (lf 778331) (lf 3359083)) (node (lf 10537345169) (lf 7047094345) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 58827831861259) (lf 1008921229187940496) (lf 136905641320629) (lf 133052584837166))) (node (node (node (lf 3154239499) (lf 128658296356966) (lf 3154239499) (lf 3154239499)) (lf 4094074931) (lf 136904298930329) (lf 3522875)) (node (lf 1261056275853262868) (lf 103916332548252) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 1417379) (lf 58829979607051) (lf 7315742765) (lf 119857237147676)) (node (lf 4094042157) (lf 133605361377491) (lf 136905574121656) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 15435874371) (lf 1597579) (lf 1597579)) (lf 97318524477583) (lf 14832803989) (lf 3227907)) (node (lf 5570453523) (lf 101717107859607) (lf 53332555816989) (lf 3539279)) (node (lf 14698127515) (lf 1679561) (lf 1612345848116297766) (lf 3539327)) (node (lf 127005875314855) (lf 5436432455) (lf 132506990739632) (lf 14630469667))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703057) (lf 1777753) (lf 3195173)) (node (lf 99516339658901) (lf 1116994424628641944) (lf 121510733389981) (lf 3514795)) (node (lf 8117414155484147122316) (lf 98531217821732469624815622) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 12416524455) (lf 6510223377) (lf 16309313715) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3326259)) (node (lf 14429659287) (lf 4094124077) (lf 12986944728738600517712) (lf 3285391)) (node (lf 1335331) (lf 13490512009) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 129204361732267) (lf 63227757764691) (lf 1103514964915290292) (lf 13087719478))) (node (node (node (lf 9731956871) (lf 131957099724906) (lf 9731956871) (lf 9731956871)) (lf 12685058227) (lf 1794139) (lf 3440961)) (node (lf 14563877015) (lf 2621500) (lf 8634112179769926238370) (lf 3449251)) (node (lf 1876137) (lf 1053954476615417994) (lf 132507057873101) (lf 126454307012636)) (node (lf 12684992683) (lf 8043744303020015894674) (lf 1990875) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 16107044931) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 12617996333166656897046) (lf 3326211)) (node (lf 12013723795) (lf 101167352135830) (lf 6241869853) (lf 3424599)) (node (lf 120407060603019) (lf 1876173) (lf 128108608413863) (lf 95667175669776)) (node (lf 127005875298439) (lf 1504253957957566534) (lf 1990771) (lf 1876003))) (node (node (node (lf 900812294115631238) (lf 14630559834) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849681) (lf 53332287348809) (lf 3260711)) (node (lf 1237015) (lf 1414163272303001626) (lf 1008927827197329564) (lf 3342691)) (node (lf 10403111055) (lf 1035945575462789314) (lf 132506789404841) (lf 10939990040)) (node (lf 15637881001) (lf 62128917192777) (lf 8121131123) (lf 117659421818926))) (node (node (node (lf 1155085) (lf 15704342629) (lf 1155085) (lf 1155085)) (lf 102816485367955) (lf 123709622509769) (lf 3424567)) (node (lf 118209782145171) (lf 4094124061) (lf 1585320401323098192) (lf 3457393)) (node (lf 811043) (lf 15638143177) (lf 130307900334251) (lf 10469269532)) (node (lf 129205167055019) (lf 63227757748243) (lf 1693419988130267224) (lf 12214640694))) (node (node (node (lf 11745222791) (lf 136355548954736) (lf 11745222791) (lf 11745222791)) (lf 16443187381) (lf 12765570287955624935450) (lf 3547567)) (node (lf 1269787) (lf 581699) (lf 827491) (lf 3375485)) (node (lf 1026919682631073954) (lf 7315497035) (lf 1067481769849749676) (lf 136349911810076)) (node (lf 15906250925) (lf 5973385299) (lf 1794235) (lf 131953878499386))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469699) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189316623) (lf 14564368595) (lf 208914994790492)) (node (lf 14027202705) (lf 30239992635415) (lf 14698569883) (lf 3293509)) (node (lf 50031738724379) (lf 1663171) (lf 1908965) (lf 3539325)) (node (lf 30239724199943) (lf 14832738507) (lf 1657386792527921232) (lf 12482723875))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (lf 3288719401) (lf 119311441649815) (lf 3547567)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 6510321693) (lf 3391835)) (node (lf 14698111115) (lf 6912811079) (lf 1908841) (lf 117657408552976)) (node (lf 1384489) (lf 1712209) (lf 1666395641519816786) (lf 15704809578))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 66526426882073) (lf 3309867)) (node (lf 47832447000599) (lf 102816351084699) (lf 6510338135) (lf 3211625)) (node (lf 1253521) (lf 5973286983) (lf 136904835670185) (lf 13087473688)) (node (lf 32438747488267) (lf 132506252353737) (lf 8121131061) (lf 126455514972206))) (node (node (node (lf 1140973579) (lf 16242221170) (lf 1140973579) (lf 1140973579)) (lf 8929043885775664726162) (lf 136904298930389) (lf 3440955)) (node (lf 7896026202252887867526) (lf 499741) (lf 123709823844560) (lf 3391859)) (node (lf 434221) (lf 7181393995) (lf 1941613) (lf 10469531676)) (node (lf 8633913991695749628042) (lf 133605092925651) (lf 136905641107641) (lf 133053121708086)))) (node (node (node (node (lf 1597575) (lf 1876035) (lf 1597575) (lf 1597575)) (lf 1360112928808026126) (lf 16443449557) (lf 3129438)) (node (lf 3422740499) (lf 1396146124410372118) (lf 53332555817045) (lf 3359055)) (node (lf 10537361555) (lf 1646787) (lf 57731273482311) (lf 3441023)) (node (lf 100617059377319) (lf 15906611405) (lf 132507057856689) (lf 1597603))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 7583703085) (lf 972895731106496662) (lf 3244315)) (node (lf 46731190542357) (lf 136901614182553) (lf 123709890977997) (lf 3408225)) (node (lf 51129237069845) (lf 5839052807) (lf 66527500754985) (lf 126453501706256)) (node (lf 7046766601) (lf 6510223433) (lf 16443662547) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 66526963769417) (lf 3457327)) (node (lf 100615582834835) (lf 846779546229620890) (lf 778327) (lf 3391851)) (node (lf 15100780689) (lf 14027399367) (lf 1925227) (lf 10201374744)) (node (lf 90067113590792198824411146) (lf 1080978823225868432) (lf 134706483601589) (lf 136351119769646))) (node (node (node (lf 3154239495) (lf 131956831289446) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 8265118743802991411352) (lf 3350935)) (node (lf 1261056275853262856) (lf 103916332482716) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 1482915) (lf 129207314784459) (lf 7584194637) (lf 123155772080156)) (node (lf 7315267629) (lf 120410953375891) (lf 136905573990584) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 16443416725) (lf 3260675)) (node (lf 10134659219) (lf 100617327796375) (lf 6241869909) (lf 3162451)) (node (lf 102814874558611) (lf 1745097) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 100617059360903) (lf 6376005707) (lf 132506990543024) (lf 14631067738))) (node (node (node (lf 13745036271623) (lf 133055269191766) (lf 13745036271623) (lf 13745036271623)) (lf 97318524526737) (lf 53332287348821) (lf 3260709)) (node (lf 954848893111279762) (lf 1116994424494424216) (lf 123709890928797) (lf 3539297)) (node (lf 1269911) (lf 127008023060679) (lf 108807751488355205353373736) (lf 136349106503696)) (node (lf 15637749927) (lf 7583965201) (lf 16309182643) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 103972048137830297449857048) (lf 3391797)) (node (lf 118209782161559) (lf 4094124061) (lf 1585320401457348696) (lf 3375473)) (node (lf 319523) (lf 14564335817) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 102815948431499) (lf 63228026200147) (lf 1117027413064843444) (lf 117659958689846))) (node (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 16443154611) (lf 52233044189267) (lf 3473729)) (node (lf 119309428007061) (lf 21475328048) (lf 8929260084949279064226) (lf 3539321)) (node (lf 1482925) (lf 1679437) (lf 132507057873069) (lf 128653330300956)) (node (lf 15906218155) (lf 8929188018558074372242) (lf 1990843) (lf 15369453626)))) (node (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 12617996333166656798742) (lf 3350935)) (node (lf 14161207443) (lf 101167352037526) (lf 6510321749) (lf 3473751)) (node (lf 120409073885339) (lf 1876181) (lf 127558852821190) (lf 100065222246416)) (node (lf 6715398561535624495238) (lf 1504246260973486094) (lf 64329148555347) (lf 1335397))) (node (node (node (lf 900812294652502150) (lf 15369715802) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030833297) (lf 66526963769431) (lf 3309863)) (node (lf 30238247673875) (lf 1414163272302936090) (lf 1008927827197264028) (lf 3359079)) (node (lf 10335993998) (lf 963880284776317062) (lf 136904835915977) (lf 95667712540696)) (node (lf 1400875) (lf 53331750363153) (lf 66528306159669) (lf 119858445107246))) (node (node (node (lf 95117487743115) (lf 15705350250) (lf 95117487743115) (lf 95117487743115)) (lf 102816619585683) (lf 136904298930391) (lf 3473719)) (node (lf 12282159239) (lf 4094074909) (lf 123709890961617) (lf 3482023)) (node (lf 1368227) (lf 15638012041) (lf 15906726059) (lf 10940022812)) (node (lf 129204361715851) (lf 63228026183699) (lf 206716307144808) (lf 15369420854))) (node (node (node (lf 783705509597364358) (lf 136355683172466) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685058197) (lf 12765570287405265141786) (lf 3178821)) (node (lf 32437539397651) (lf 614467) (lf 860261) (lf 3391869)) (node (lf 1368103) (lf 6241787981) (lf 1974385) (lf 11677319203)) (node (lf 15906349229) (lf 6241820755) (lf 133056612221114) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c72440c3ed0855 0x144a441c2350456 0x1452442c2fd0606 0xc82443c15702ba) (w 0x1c2c35f488986ae 0x193637a864c8d7f 0x14a4445c4530ea5 0x223e3858670911b)) (q (w 0x21f442984530ead 0x19ee313867a9123 0x222e439888b109d 0x19d4449c6f50de5) (w 0x1bcc37a86da912b 0x225e11a82f88db7 0x1ac244cc70b0c91 0x178426d86f30dea))) (q (q (w 0x1bce29485dc8d63 0x18a631487090c1d 0x1c2244dc70b0de1 0x183c356889d8e16) (w 0x198a450c4db113f 0xf0439746638e16 0x188c36148a390de 0x1bc2452c5190d87)) (q (w 0x1bc42ef489d913a 0x19264478648914f 0x153244dc89b0cb1 0x1c2c36b48a9836e) (w 0x882456c7091157 0x62410448af83ba 0x22ce11582f89163 0x22d642284950ef1)))) (q (q (q (w 0x1c5245bc7130c1d 0x1de245cc60f0c4e 0x72410548bb85ae 0x22fe33882f8917b) (w 0x152a460c0e3027d 0xbca461c3530a3a 0x9f42eb48c585b2 0x16641c68594918f)) (q (w 0xd3c1ab84309193 0x178c36d85889197 0xd0236dc5690a52 0x8e42ca48cd869e) (w 0x233e2b38569108a 0x1652468c6630ce1 0x66429048d38a72 0x235e23285f091ab))) (q (q (w 0x1abe37f87010d5d 0x236640287930035 0x1f543c2807b0035 0x1ad435948db8f6a) (w 0x136433cc67911bb 0x238636f869091bf 0x1972349c6b50d25 0x1c0433946218c42)) (q (w 0x239617b88e38dfe 0x46608c811d0035 0x1ab4352c70b0d49 0x1896312866a91cf) (w 0x1aa2335c7010cc9 0x4643f846258c4a 0x6a08cc7ed0f12 0x46c3cbc8090f2e))))) (q (q (q (q (w 0x46608c811f022e 0x6a08fc6a50df9 0x6a3cdc79b101a 0x1a223c4c7ed0f12) (w 0x23a631d830d0c3e 0x1982387c70f0c1d 0x133c41448b99172 0x188c32748eb899a)) (q (w 0x23be33b820d11db 0x23c626484cf1055 0x178232cc70b0cb1 0x196433848f3912a) (w 0x1a7247bc28d11eb 0x1c2c34d469d8dea 0x1f543c2801a8d37 0x193c36f87108f0b))) (q (q (w 0x23e6106864f8c1e 0x872328c6270ca1 0x66415048fb83a6 0x1f5c21f87e891fb) (w 0x1c0437f48ff8fb6 0x240e0db817c9203 0x18dc12a86190ca5 0x20bc3c9817c84ab)) (q (w 0x18de33f830c8c33 0x187e0b4861f0c75 0x17c428585cd1205 0xbda31dc15f0bde) (w 0xfbc21646798cf2 0x57c0b182a08f27 0x49409087969207 0x1ec09f49058252)))) (q (q (q (w 0x10ca484c125120f 0xbda485c3050612 0x48c00d490d91de 0x2446385868e921f) (w 0x1c0435349138d5a 0x20d429c88308d4f 0x64429e8522922b 0x1936326865c922f)) (q (w 0x88232ec1990a45 0xf6442049198332 0x223c384491b90e2 0xb9c384c60f05ee) (w 0x1fe416b8774911f 0x247e1738760923b 0x1492490c2e70eed 0x6a491c3050616))) (q (q (w 0x6a3c0c7810f76 0x2142481c90b1206 0x23342cc492589d6 0x24a61f4842c924f) (w 0x152a0d0c15f0341 0x24ae2cb859506b2 0x17b2389c6b50e25 0xa72496c5070a16)) (q (w 0xd742cc492f84be 0x188c36e493186ae 0x1ef421f87ce9267 0x1dbc24e883a926b) (w 0x1b3638586cc926f 0x5cc15949398de2 0x8a417c42b3856a 0x8a447782f8856b)))))) (q (q (q (q (q (w 0x1ba637a86e891df 0x1b9249dc4cd1075 0x6e412046e58e16 0x24f647182f48e17) (w 0x182a49fc18911dd 0x1bc42f1494191c6 0x2516284857c9287 0xbd44a3c8d10579)) (q (w 0x83c32682889293 0x1842326c24f0392 0x1c319894b8df2 0x70c0e5894d82d2) (w 0x253e26488508397 0x83a373c7010dcd 0x192417b49518392 0x8a416c89538416))) (q (q (w 0x184c308800692ab 0x184e48086d88c23 0x16aa36cc5bb0c11 0x226c2f149578b7a) (w 0x7cc0f2489b851a 0x1994380864a92b3 0x199646882be8c97 0x256e16c88d185ea)) (q (w 0x1f6a4aec4c910a9 0x132442b495f8992 0x24ee264893a92c3 0x19b24b1c189041d) (w 0x159c30646278c4e 0x259605e813e8cdb 0x13de0b2850509ed 0x16542cb83590799)))) (q (q (q (w 0x25a629485e292cf 0x19da347c8ab0d1d 0xb5c4a446238c46 0x188e31186dc9157) (w 0x16b236ec24f1155 0x23d414548ab849e 0x1b424b5c2f51293 0x25b633486d18dbe)) (q (w 0x7d60fa81f90439 0xaf24b7c1b30439 0x1c043674971849e 0x1e6a4b9c65b0d9f) (w 0x25b42aa49758992 0x189c15d496d857e 0x25e6264884e92ef 0x164a4bdc4c90fe5))) (q (q (w 0x88c2cc497d8ace 0x1a5e37c869692ff 0xc341f089818cfe 0x261629385129307) (w 0x243e4248827121d 0x261e3e582290e65 0x261a4c4c2010456 0x15a430649879106)) (q (w 0xfae1f5848a9317 0x4fa34dc69b0dad 0x15a42c5498d890e 0x1b0637a86c0931f) (w 0x139a4c8c4af0641 0xcc2194993895a 0x10341904995805e 0xe2c465842d132f))))) (q (q (q (q (w 0x266e091813e9333 0x164c2cb81bb0a95 0x116422e8320933b 0x11ae2358320933f) (w 0xada4d0c2450541 0x102419049a382e2 0x17c413e85d4934b 0x12b44c849a78bd6)) (q (w 0x26a6240842c9323 0x17c24d5c4470bc1 0x6f42a449ad8a4e 0x17c24d7c5eb0bde) (w 0x74c12181b90376 0x8824d8c21f0442 0x1b442ab41df83be 0x26d60da81a09367))) (q (q (w 0x26e615089b7853a 0x1cf63a3873d0035 0x20fa4ddc4cd0f2d 0x252c33f49bd899a) (w 0xdc4a5c30d000e 0x3bc05780ab0076 0x9344a6403781da 0x133442440ef848e)) (q (w 0x5ae0b5801a937f 0x269a4e0c3c70641 0x1f624e1c5eb0a16 0x7244b649c5899a) (w 0x271e266874a92db 0x5a24e4c2610541 0x133c40248e991d2 0x273626788329397)))) (q (q (q (w 0x20d24e7c4cf0f79 0x141427a49d1899e 0x274e26487c089eb 0x135a4eac351067d) (w 0xc6c25f46798cf2 0x1ad437044bd897a 0x1b864a382f6897f 0x151e2a384630bd5)) (q (w 0x251e2f581bd0bdd 0x23d614588f505f1 0xbd212ac25502d1 0x96414e49d78ce2) (w 0x183c44e85e093b3 0x135a4edc5bd113b 0x1a9c38649dd913e 0x2786307847913bf))) (q (q (w 0x252a4f1c4c50926 0x148a1b1c36306d2 0xbd2291c359069e 0x23cc17a49e585ce) (w 0x15f61c7857c91e7 0xfa4f3c5690aa5 0x1662013c02706aa 0xf4c4a543558a72)) (q (w 0x149c2cc43d387b6 0x178c4f4c22307b7 0x119c23549eb85f2 0x27061e189c088d7) (w 0x16642c981fd0af9 0x17e42f983f893db 0x27c6249847c93df 0x1aca4b7c96f0441))))))) (q (q (q (q (q (q (w 0xef42c344bf897e 0xecc26c43bd8a56 0x22e645c828a8d67 0x27ce26d89130739) (w 0x1b7c388c7110c1d 0x27d61d286918d22 0x27de0ca853d0a41 0x27724fcc3af09b5)) (q (w 0x1c4c35049fb891a 0x1c3430747138c1e 0x27fe25389dc93fb 0x1c32500c49313b9) (w 0x1bfe30786ff0e02 0x1a24186470d8c0e 0x238e471860c8d13 0x281616c8a0385ea))) (q (q (w 0x1c52350c6b50d41 0xb0630782c10c4e 0x1982503c3410855 0xc421646618cfa) (w 0xb7415e467d8856 0x281e33e8a069413 0x139a505c45f135d 0x5143b04a0d88be)) (q (w 0x682508c49d141f 0x284e14d829d005e 0x139a50ac32d0835 0x183a50bc38f071a) (w 0x1be433f48ad915a 0x144a33fc30d0d72 0x27c14e4a198a52 0x14840da85f09437)))) (q (q (q (w 0x6542904a1d8a82 0x1a0e341830c943f 0x28862c386130c0d 0x147c2908033067d) (w 0x147c45485249447 0x289629c85ea9153 0x281a513c6ad09b1 0x6dc2a44a2988be)) (q (w 0x182a516c5f11457 0x53c38e4a2f8b76 0x35c2394a31876e 0xc32519c42b0866) (w 0x260418646878d0e 0x1aa635a86a89303 0x11ea35ac89f09b1 0xe7244fc60f13be))) (q (q (w 0x14e42c949df865a 0x28de0bf8514946b 0xe8a51cc07f027d 0xc2c27b4a3b8646) (w 0x13d60b284f489ef 0x67a134c16304d1 0x57c0d2419f82be 0x174e28585d2834b)) (q (w 0x17521fac30907e9 0x59427c45d58a16 0xd0e182834289f3 0xcfa19ec3050679) (w 0x58c133433f860a 0xfe618483f884cf 0x7920f0c16103c1 0x5840f141e582c2))))) (q (q (q (q (w 0xfce18483f283c7 0x68a1fbc30907ed 0x141c46141a382be 0xd0618283409187) (w 0x231a132c16304c9 0x142c2eb48c78a16 0x79e0b081e68baf 0xdca1bac30706e9)) (q (w 0x141c2a44373860e 0x1536283854c8a93 0x152a2bdc5090af5 0x5844ac454b8a0e) (w 0x275618289d492b3 0x14d24f7c30913dd 0xbf419a453589fe 0x14de27f8536866b))) (q (q (w 0x94a2e4c5030b91 0x55c0c6425382b6 0x15ce2808572831b 0xf8a1f0c30107c1) (w 0x5640e743e38602 0x13be0ae84ee839f 0x13c2276c15d09d9 0x1ec0ef44f182ba)) (q (w 0x27c626289f083bf 0x243a466c3051199 0x242c4cc490f8f66 0x72e0ac81ca9333) (w 0x27ca1b1c2ff06c5 0x131450049f38992 0xf4e18083d2947b 0x26c2493c305124d)))) (q (q (q (w 0x186c00349b180f6 0x187630e80068c37 0x1a30ac615000d 0x18cc0b440078c2e) (w 0x18ce31a81688c2f 0x6c20b4c63902d1 0x195c13841b18c82 0x18d6340830c84e3)) (q (w 0x183a186c6850619 0x1c04318460f8e2a 0x9c638082708c63 0x6c2316c6f50c59) (w 0x1b7c31541b18dea 0x18e637c86b88c57 0x18ca320c6f90c85 0x1bec31a46338df6))) (q (q (w 0x185637786148c6b 0x18f2321c6ef0d05 0x1b54003463d8daa 0xc3636a830c800f) (w 0x1a1a30dc6ab0c35 0x19bc32a46578d56 0x1876337861c8cab 0x6a0afc15f0035)) (q (w 0x59400d416f82de 0x5560aa801a82cb 0x6a0b0c1610035 0x5b400d416382c6) (w 0x19be3c6801a82db 0x6a340c79f0035 0x1ebc00d46838f46 0x1a1e3d5801a8d0b)))))) (q (q (q (q (q (w 0x6a355c75f0035 0x1e9c00d46b98f66 0x6e38d801a8dab 0x5f2006c00d02f9) (w 0x5c0be40138026 0x5f63c7817c802f 0x13b2277c30309dd 0xc0c27844ed8606)) (q (w 0x13be27e84ee89e3 0x13c2276c4fd09d9 0xc2c27a44f189fa 0x13e628284f889eb) (w 0x59236fc1b71185 0x1e2c0aa41658616 0xbee17d866e82ab 0x5f2337c8110d01))) (q (q (w 0x205c341417d9026 0x1a0e41186848d03 0x1aaa342c81f0d0d 0x209c35c46878ed2) (w 0x1ae640d86d48d57 0x195a00dc7250035 0x277a21cc4430872 0x15a42c3444386ce)) (q (w 0x5c42a585988dab 0x2674377c94503fa 0x1be60838a088deb 0x58a37dc629114d) (w 0xbda380c013001a 0x1efa38ac2d9130e 0xd9c23f471b899a 0x1e3616b82f48ebf)))) (q (q (q (w 0x12e423d81070ec1 0x524238478f891a 0x5144f2876088e3 0x13343cfc60f0cf6) (w 0x1a9c4fe47a38f7e 0x1eae1b389e08f4f 0x1ebe38188930bbd 0x1ece296852f11d1)) (q (w 0x26e2409c9b50541 0x19c2411c00b013e 0x11c427348c38c52 0x1e8e2fa87a288e3) (w 0x164c2cc81fd1289 0x279c3688710936b 0x187a4efc7c90f96 0x18a44eb49e185ca))) (q (q (w 0x172c5124a0985b2 0xb6431182f6947f 0x22b645685869483 0x1d82521c9330b15) (w 0x27c1fa4a459462 0x1a4634883a0948f 0x178a524c8c305f1 0x149c525c2f9112a)) (q (w 0x29362cb85930446 0x4c00b800d0f01 0x293e1db858a8f03 0x294613180d90539) (w 0x10ca529c53913d9 0x119c51f4a558676 0x1a419883a294af 0x296e1ef836294b3))))) (q (q (q (q (w 0x11ea52ec67b05e9 0x1bfc305411f823e 0x11e435486c494bf 0x13ac1b3832d0a26) (w 0x230c4f246c58f92 0x298e2b3859694c3 0xb74083811f0c15 0x1edc16e8a5e823f)) (q (w 0x1f242fd87b694cb 0x182c30382dd0ad2 0x1f3c2de87cb0dfe 0x1c6c24687a30f9a) (w 0xc8425684b70ec2 0x181a533c7bb0f8a 0x240423c85a70aa2 0x29962de8a6494d3))) (q (q (w 0x138c4da85270df5 0x1d842468a650bf6 0x1f343e785bd096e 0x1eec3e283210f46) (w 0xc84256871b14ce 0x227a532c7bb0f8a 0xf64533c7b7020e 0x183444188e494d7)) (q (w 0x1f242b4891f0296 0x12343e58a6b0bf6 0x17ec3624a6b8ec2 0x29ac51287c714ce) (w 0x1d8424687bd07b2 0x1f3425687bf096e 0x29942f585270f46 0x1f14190840d0826)))) (q (q (q (w 0x168c23d46c58f76 0x1a9c533c60b0df2 0x18a44fe86fd0cd6 0x1edc535c10705ba) (w 0x161c347839c94db 0xedc0a5871c94df 0x1f242b4836714de 0x1f343e58a6d0bf6)) (q (w 0x17ac29387610f46 0x28a2536c42b0646 0x12343628a6d144a 0x12b43df84b70812) (w 0xc84206841314ca 0x12b438d87bb0f8a 0x1b163dd87c50642 0x127417388e50c15))) (q (q (w 0x19ec4f24a658b7a 0x29b6173860b0e0e 0x1b22537c02b02bd 0x195c3694a718cae) (w 0x7c60f885738ae6 0x18ce31986c70a69 0x247c4f2849d1281 0x1b1e2de81450ec2)) (q (w 0x13ac379893913cd 0xf9450346d38b7a 0x1f3436387ce9273 0xb6417a46c78f46) (w 0x29ce50487b69283 0x1b1c53ac7bf0bfa 0x47e24e811e8d8f 0x29de2b8856f11d1)))))))) (q (q (q (q (q (q (q (w 0x29e62de82d911e5 0x252253dc71b0d8d 0x1ed44a4c9e5049e 0x2f40a280e30ec2) (w 0x29f64e783e5085a 0x1d8453fc2e711e5 0x16f453e8435028a 0x1b1c53d85fd0f6e)) (q (w 0xc843d187cd0f9e 0x288a53dc7bb0f8a 0xf442164a7d8a72 0x15de2bb85949503) (w 0x299e24e810714cd 0x1482541c6230b19 0x14e450e80e3033e 0x281c216867d09f2))) (q (q (w 0x1efc1e783e50bf2 0x1e8c4e784cd0296 0x1f14190846709ce 0x2a0c17b4a858f76) (w 0x29ec542879e9507 0x29441146c58d8a 0x208e01684328f3f 0x29ee31a868b0669)) (q (w 0x1e02542c3d10855 0x26041f147818f8a 0x7e00f8334950f 0xcd621680d50e7d) (w 0xf44544c0d50859 0x2a2e2f987c90f56 0x7a3c0c23f0f01 0x18d41d0839d0d16)))) (q (q (q (w 0x181a31ac44f09a6 0x220c45f468b8ad2 0x114c3b0873f029a 0x22fe26c84db092a) (w 0x2a1623c83231509 0x22dc31488dd117d 0xfe245fc7cf0766 0x2a36218842b013e)) (q (w 0x13641da81470e39 0xcdc29d851e951f 0x114c547873e9523 0x2a3e3e788b711ba) (w 0x1774303852712f9 0x240438788930b7a 0x237426a83a713fa 0x1f2c3e78a8f116e))) (q (q (w 0x147a45fc493117e 0x10d4545497d866e 0x1cfc45f87cd126a 0xe7245fc7cf08a6) (w 0x277200fc3a1003e 0x741d248bf917e 0x22fa197c32f083e 0x35c21848bf8926)) (q (w 0x12400e861c9517 0x1f32024c3a3073a 0xdd2547c7bf0bea 0x276c5474a938712) (w 0x24d4547c8bf0f9e 0x2a5e1d988a0952b 0x16a42d3809507c1 0x29560728a5487c3))))) (q (q (q (q (w 0x18d42a882d90c11 0x17f43e487b709d6 0x10643dc87c30bf2 0x1efc2de84a30892) (w 0x1ba4480869307c2 0x1a5c38789fd116e 0x1f0c25185bd0c6e 0x112422784190f72)) (q (w 0x22fc54a87cf151e 0x2a5619184308c6b 0xe0e1c1837b0aa5 0x1efc2fa86350f99) (w 0x19c30e4635917e 0x2a6e30f86ca9533 0x1eda54ec6af09ad 0x240430585fd05b2))) (q (q (w 0x1f342de87bf13fa 0x26064c083e0953f 0xfb421a84530669 0x1efc49a8635153e) (w 0xcd63e78a8f117e 0x148231ac5bd0d15 0x10c245fc52506a6 0xce419049358676)) (q (w 0x2a7e11988c4951f 0x29ca550c2d90e11 0x15bc2c34a738bee 0x1b121d5c3ab1547) (w 0x2a9627383c70786 0x2a9e18b834f1519 0xcd619a86c70f81 0x14ee18a853b1369)))) (q (q (q (w 0x12ce25a84b30641 0x269a25ac0e11269 0x19ec4a046c786a6 0x147c019819e9553) (w 0x9cc1344aab8a42 0x674556c2a1053e 0x118c2184aaf81be 0x10d42f74ab1866e)) (q (w 0x10c40328a3a9567 0x1e041e64a3b827e 0x1e062ca85930372 0xc8255ac5430641) (w 0x25f222dc46308b6 0x39449a497d8a7e 0x147c1a88a22926b 0x2ae620989a6956f))) (q (q (w 0x222255dc539144a 0x269a444c40d0716 0x18fa55ec3170a86 0x269a31fc18d0c36) (w 0x73a1acc31706b2 0x169a320c6170c82 0x13ac55fc70f0dd2 0x2b0e12f82a09583)) (q (w 0xa942f74ac581ba 0x2b2614085d4958f 0x1c72565c4930d69 0x1d8456583b50286) (w 0x29d424987cd14d6 0x1c763e085fb0f6e 0x17ec3db878f1549 0x2af436288b70d52)))))) (q (q (q (q (q (w 0xf6419a871d0f8a 0x1b123c7ca750f9a 0x122362c3170636 0x195c1928421011e) (w 0x18fa024c6bb0d7a 0x6a4010828706d2 0x108428b839d011e 0x16ac02484ed065a)) (q (w 0x16342c386010b4e 0x125c24e87611462 0xf643bf87b90f86 0x29ac50740498756) (w 0x1ba402485fb0f6e 0x1a4c350870f0d82 0x149c31486d7116e 0x1f2c36287c5134e))) (q (q (w 0x153c38e83350f1e 0x27ba024c7cd14ea 0x14e451483410016 0x6a61a986c50f76) (w 0xda61c283871419 0x29ac3b0814f0e29 0x18a433885fb0f6e 0x269c50881a90f9a)) (q (w 0x1b1423a8a8d0f8a 0x1c7419a80490f7a 0x29042c6404994ea 0x15240b985d48353) (w 0x15a42cf8a208757 0xd9c3e589df0766 0x1f3453a84930f56 0x15ac4a5463f8f92)))) (q (q (q (w 0x154c19883270096 0x1f1c27585130ab2 0x1b3c4f8863f0a72 0xf5c1ef86a90d82) (w 0x1eac45b870f13fa 0xcd43bf87b90f86 0x124c3e483670f9a 0x1f2a31fc52714ea)) (q (w 0x181c2b385690f02 0xc5c18d85bb0ba2 0x1bf44d385eb0be2 0x1f2419a87c50c52) (w 0x1f0431f8a750926 0x1274522463f8092 0x1eac2cf86068e2b 0x1b5c37e85870e2a))) (q (q (w 0xd9c3e6862913be 0x1f2c2b4863f14ea 0x149c29c80490f92 0x1b1419a87c5134e) (w 0x2a343de47158c7e 0x270a38ec323065a 0x1b0438e85130a4e 0x1c543e384eb0e1e)) (q (w 0x1243e487cd08ea 0x18fc362833514ea 0x18fe1eb8a5a8093 0x16b42e0809106c5) (w 0x28f2048c63f0b4e 0x18fe53a8049086a 0x1f0238ac2d90cf1 0xf6450a463f8c7e))))) (q (q (q (q (w 0x13b42e0867e8e3b 0xa7412285ad0b56 0x2f406383250f6a 0x1ba438e841d0836) (w 0x17a445b870f0d42 0xddc21a87b90f86 0x1cfc3dd87c508d6 0x117c3de83d908da)) (q (w 0x1f3402483350c7e 0xc94048467f94ea 0x106c23c847b018a 0x1a8435486e9083a) (w 0x28441ec88b70e1e 0x1dfc3e18ab709d2 0x11b439f87bb086a 0xcd431f845f0f7a))) (q (q (w 0x19fc53a87cd0092 0x1c4c38e40918a9e 0x31404887c6818b 0x10d431f845f0f7a) (w 0xcd43e68a750092 0x41424c894a8123 0x30419281450ec2 0xcbc20e841b08fe)) (q (w 0x22dc34986a10d52 0x2443e483670f56 0xddc3de873f07b2 0x18fc235845f08da) (w 0x1f3453a8049086a 0x1ee43e187c50f76 0x2b1a024c3350efe 0x24f430540918b9a)))) (q (q (q (w 0x15e411f859a8183 0xcbe1d986d4864b 0x25f2024ca730091 0xb74533433589e6) (w 0x12662ba832088db 0x18fe2a285390341 0x19fe2e182490b51 0x187a36ac5bd0c15)) (q (w 0x1452389c22f0466 0x172238ec52f030a 0x10b22e4c6570dda 0x164a376c3f101ba) (w 0xfc4216473f8712 0x1dfe0dc85988ec3 0x26d2377c3890ddd 0x1bbc4ce47818e7e))) (q (q (w 0x1e3e1c389a48ddf 0x144a3ddc43f09b5 0x93c4b5434d869a 0x1f0e20383f88f83) (w 0x1f1628f835d1151 0x1baa4bec6f10bb9 0x16ec2d546eb8d42 0x277e0d9819e934b)) (q (w 0x106a4f7c3d90839 0x16f44794a0f87b2 0x189631282be9423 0x195612986550d11) (w 0x14e428f4a1584de 0x28c620785d49443 0x9a2520c2810bd9 0x291614d829f01b2))))))) (q (q (q (q (q (q (w 0x11ea1b5c36b0c35 0x27c0af4a5b820e 0x124c38a409f805e 0x299e23084308e2b) (w 0x1d02535c20100fd 0x237c4624a7381aa 0x114c53948df8926 0x29ce26887e911fe)) (q (w 0x136253ac36708f9 0x14cc53b4aa5876a 0x15bc2c54ac78a62 0x188e311898e9597) (w 0xbd2566c45313b9 0x89c30b4acf85c2 0x19944624ad1844a 0x12dc1904ad385b2))) (q (q (w 0x12e627384b78972 0x5a2169c2d305e9 0x1d8a56ac225044e 0xed438f4ad785ce) (w 0xac10a89de95b3 0x2b6e11e83cc93bf 0x87256ec23d0439 0x25641104adf8472)) (q (w 0x79410d4ae1843e 0x2b9611e821e95c7 0x165a573c1910a41 0x101c5234ae98abe) (w 0x2bae1b38558948f 0x239e26b88e708f1 0x292e11585291495 0x86a576c1b70345)))) (q (q (q (w 0xe3c4ce4aef8322 0x1ed403c8ad895e3 0x25b616e896c95b3 0x26ba55ccab90bd5) (w 0x10c21d5c9a70756 0x226a04fc42b013e 0x147c292852702fe 0x2bce11a898e9137)) (q (w 0xedc4c587051266 0x123403c872b0e0b 0x1fcc16e85f9129e 0x122c259876f0bfa) (w 0x10b421983510246 0x1ec4ba83ef01b6 0x213449d88f100fa 0x29344b044b3901a))) (q (q (w 0xe3c259885314a6 0x17e44cc840d0642 0x203409184350916 0x10b41a88341109a) (w 0x25d41f780db0866 0x1f4478893b00f6 0x2bd62fe87f28967 0x1bdc33d82f505b2)) (q (w 0x149c29c89610bc6 0x10cc1a88341086a 0x25d41f780db085a 0x24ec478807d00f6) (w 0xe161c283cc95ef 0x1cfa57cc5f906e9 0x2be403c838515ee 0x36c216843306a2))))) (q (q (q (q (w 0x23c403e897507de 0xe16259807b1276 0xe7c48886d715e5 0x253c1c28853076e) (w 0x12cc1b08af906de 0x36c1f784330646 0x23c44ba872b1276 0x19403d807900fa)) (q (w 0xe1606d899a86df 0x4a44ca85f915c1 0x24ec1c2812712ea 0x24ec243836f11e2) (w 0x93c05e896a8967 0x257c49d85f512ba 0x25aa39fc8f101c6 0xb6439f499b85ae))) (q (q (w 0x2bd41b784b3027e 0x23dc17c436f9276 0x1cfe3e184308967 0xbd2579c09d02c5) (w 0x2bd616b88f791ee 0x10b457bc3510681 0x2bee1f78af98866 0x2bf611a86231189)) (q (w 0xdba57fc199053d 0x57c110436f8992 0x36c3cb4b0182c2 0x6dc0cf4b0381c2) (w 0x2142582c51f0a4a 0x17f42fc87f30392 0x93c150895e960f 0x192c15d4b09848a)))) (q (q (q (w 0x6d4134829c8c97 0x2c2e55681a102e6 0x12fe4c784bf09b9 0x16aa26ec4eb0b4d) (w 0x19441044b0d8dce 0x2c461278288961f 0x2132324c6490411 0xd4c2184b138992)) (q (w 0x19641444b1586ba 0xb5c4684b178ce2 0x4a43f980fd1633 0x2c1c49d81150ede) (w 0x24ec09f836f13a6 0x9e41584b078992 0x25aa58dc5ef128e 0x1324429496b85b2))) (q (q (w 0x25ae127896a963b 0x17f44bd85f512ba 0x2f4071895f1276 0x26642cd4b07960e) (w 0x2c7421689610bd2 0xf442de829f0916 0x5fc1b085670ad2 0x15542d685a90446)) (q (w 0x1ba4105820f0ab2 0x19a433388ed0da2 0x4ec09c80650576 0x724589893b160e) (w 0x199e16c836f13a6 0x914584802b1371 0x2c1c09d836f0cce 0x192a333c97909d6)))))) (q (q (q (q (q (w 0x199c4af8963049e 0x2c1c03281c905b2 0x192e4bc836f13a6 0x10cc216802d15ed) (w 0x19a62fe897a8ccf 0x192e49d895d0c96 0xfb432585f9129d 0x24ec583813b0cce)) (q (w 0x2c2c0158aac8c97 0x258e21a8a9492bf 0x14924bcc4c90e55 0x177a4ccc02b005a) (w 0x23143344a958b7a 0x1c44bc82291276 0x19a257bc36f13a6 0x19c444c820b0392))) (q (q (w 0x1c44bc822915ee 0x24ec1b789d300ca 0x13e2334c94f160e 0xb44cc843307da) (w 0x28444b049799216 0x16644bd853905b2 0x10d42fa85fd12ba 0x20c4ba83ef085a)) (q (w 0x19a44bc807f010a 0x24ec325813b06de 0x192e49d85f9160e 0xb640e4822b12a5) (w 0x17f42fc897b129e 0x274c49d8b0700ca 0xdbe3258b1d06de 0x2552325c4350861)))) (q (q (q (w 0x1b9c2d646698392 0x253e11488c49277 0x1ccc3e5866910e9 0x36446c49558ffa) (w 0x44073495d81be 0x257409f40e78012 0xdbe1b788f092c3 0xa7c14d80df15e5)) (q (w 0x25d60c4884e91e3 0xf6a4bcc5390a41 0xb6c15d43db874e 0x16f4423497b848e) (w 0x1266498849893a7 0x16a24d0c17f1341 0xcb41d14af789d6 0x16361db858c960f))) (q (q (w 0x23e2327c64f041d 0x25d43ed48f98312 0x2c261db872a92eb 0x136a589c2e70edd) (w 0x25dc3074b1d8766 0x191a58fc2d912ef 0x86a323c1cf0c36 0x5f4009800d02c2)) (q (w 0x5f4009800d02be 0x2c8e2fe87969643 0x2c960ed807b0439 0x87410d805114dd) (w 0xb3c2fb826694df 0x2c8600b8b2084cf 0x120e241840907f1 0xb9c24e88e51315))))) (q (q (q (q (w 0x2c9e1c6894491cb 0x4fa594c5950b32 0x882595c0cd0242 0x1f40b74b2d859a) (w 0x1f40b04b2f80f6 0x8e410d821f03a6 0x2cce45f833e9663 0x2cd60dc81b50435)) (q (w 0x4fa1fac43107e9 0x6d410c4b3780fa 0x65c1104b398372 0x494090879a9677) (w 0x117c15b4b3d8fe6 0x66403f4b3f82a6 0xf325a1c6671683 0x114c39c4b458636))) (q (q (w 0x114c3a54b478efa 0x2c542f54b499092 0x2c542a54b4b9416 0x2d3e4e08598969b) (w 0x2d463f984950ec9 0x6a5a9c3670739 0x2d5603e807900f6 0x2d5e4ca80330e7d)) (q (w 0x240a5acc0e1166d 0x65c1504b5b81c6 0x2d7e1da84da96bb 0x38c03880751205) (w 0x2d8e16482a096c3 0x4fa5b2c5f707f1 0x2d925b3c0e1005a 0x2d962198431080e)))) (q (q (q (w 0x2da624984a70ed9 0x21da5b5c3b50e6d 0x16f439a4b6d8b7a 0xb3c04e826696df) (w 0x2dce27587e096e3 0x882336c9010cd9 0xc5c2604b7580fa 0x2da449b4b77862a)) (q (w 0x26640cd821e926f 0x17dc27c852096f3 0x2c5c1794b7b8bf6 0xa4017821e85e7) (w 0x15942f984f6962f 0x17bc1ae8a2a89ef 0xc5c51645658bda 0x28ae2b285d5081e))) (q (q (w 0xa6a516c3171689 0x14c0f24b458422 0x6d40b88b35043e 0x14a42c44b7d8372) (w 0xc3c4e0853a96ff 0xd9c348453b862e 0x27042734691899a 0x27f43538a749703)) (q (w 0xf261e483209707 0xfe4546800b0681 0x22b62b488ac970b 0x1c56268836f0e29) (w 0x198c1058045057d 0x15525c3c1c91132 0x15042904b898392 0xbb40bb82ee8a83))))))))) (q (q (q (q (q (q (q (q (w 0x13ac452871085db 0x27e019809e85df 0x22960bc81ff1255 0x1f406f81970069) (w 0x2e2e0af88f0806b 0x2e3621f84470e99 0x2e343ad844110ad 0x20ac2298748971f)) (q (w 0x2e4e19685169723 0x2e5618b831b079d 0x2ae44d38b9789ce 0x48c093815e9733) (w 0x2e3c5c888389737 0x2e7613b829a971f 0x122a5cfc90311b1 0x281a5d0c4af06e2))) (q (q (w 0x1d525d1c42b06a6 0x86a5d2c8510882 0xd042184ba780a6 0x10be1a0842e9753) (w 0x12625d3cba7043d 0x17c459485ed081e 0x27bc37585ac8933 0x6dc10f46eb87b2)) (q (w 0x4845cf4bab8376 0x2eb607188c1024a 0x24ba5d7c5451651 0x17c45c7492f81b2) (w 0x17ec40d4bb1886a 0x9142dd82829767 0x4c415e860b0152 0xb74318866b1202)))) (q (q (q (w 0x13e618584f88263 0x291a335c41911d5 0x104c5644a47884a 0x120e05184829593) (w 0x25722bec5090af9 0x2e345c8495d81c6 0x1e3e184878e971b 0x1c02192c3c50649)) (q (w 0x132c4f74701802e 0x2d760728b5c93df 0x2a9a221c4cd0885 0xc6455e4aa786ae) (w 0x25864608960957b 0x2aba543c301150d 0x140c2e44aaf8016 0x31626680c48b93))) (q (q (w 0x1592323c1590c8d 0x5c45d74565925a 0x29de2808a769723 0x2b1a46fc4c511bd) (w 0x13fc3d94ac789fe 0x2cfe07c8b3e8f67 0x2c725a1c02b1685 0x5f43804b1d8992)) (q (w 0x283e2658a0e8e03 0x1aca5b2c5fd16c9 0x13343d546b38992 0x239611a88e48f57) (w 0xe8a5d7c2d70e11 0x131c19683b500d6 0x208e0148822976b 0x14525dbc1971559))))) (q (q (q (q (w 0x14745764bb989d6 0xed438c4bbb8066 0x2e9c0fb81e4977b 0xc544a24bbf8436) (w 0x276606c89d89783 0x2ca22bbc5270aed 0x9d414e4bc38a4e 0x141c2848594978b)) (q (w 0x6640c7892a978f 0x2f2e014829e9793 0x262a2a5cbc10a95 0x6642b24bc19202) (w 0x158e2b184f88acb 0x153629088bf0a99 0x5a5e6c0d902c1 0x125439449d993b2))) (q (q (w 0x2f4629c85ec979f 0x2f4e071895f1181 0x2f56478819702bd 0x2f5e06c80df1601) (w 0x2f662f682770539 0x2f6e438852910fd 0x1aaa5eec0171601 0x21ac0068013002e)) (q (w 0x2cce599852497bf 0x3c46c895d1215 0x20ec4f7882a97c3 0x2f962de883697c7) (w 0xd25f3c32d10e1 0x86a01ac33d0082 0xf642d3404183aa 0xcf61db898e83ab)))) (q (q (q (w 0x2fa643585bd10cd 0x34009801702c9 0x95c3804beb8a0a 0x2fbe00b815e97db) (w 0x1cd25f8c40b0ba9 0x16f443d4bf3876e 0x1df424e884897eb 0x2fe605b828297ef)) (q (w 0x1f9c5fdc5bd0fd1 0x2ffe29485de97fb 0x263a600c3ed0cf9 0xb3a309c98b0c26) (w 0xb3a601c2e904ae 0x2fb414e4c05822e 0x1a22017c02f0326 0x17ec27c4c078e26))) (q (q (w 0x242c1a889969813 0x2f2a4cbc42d0866 0x95c2ea4bcb8056 0x15e42cb45d584c2) (w 0x302e23584671382 0xa72601c11b1805 0x303612f82cf0136 0xa722a5c54b1651)) (q (w 0x66414d4c0f81ba 0xa7c0ca8bec9823 0x1bfc36a4c13853a 0x305619685188dff) (w 0x17b4518ca310be1 0x30660718afe982f 0x13e455781991665 0x3076127828a9837)))))) (q (q (q (q (q (w 0x2a0e17382351505 0x307e3ad85bd14d9 0x149c3ab83b71505 0x1c5c60f89a7157a) (w 0x1ce41f687590296 0x267c25683210962 0xdbc3a889c7095e 0x123426787490e8e)) (q (w 0x17ac2dd8a6c983f 0x16f42fa87589843 0xd4c610875b14da 0xc844cf8c1f0856) (w 0x12b425787490e72 0xdbc4e384cf0962 0x307e24687470ea2 0x5c009800d0d71))) (q (q (w 0x340b04c2190be 0x96414d4c23802e 0x2aae29c8aaa984b 0x20ea613c4eb1081) (w 0x25cc1444c2986ce 0x93c27581891712 0xdf42008a7092e7 0x16a41a481ad0a6e)) (q (w 0x145428c85590b5a 0x13ac0e489730412 0x197c36886c311da 0x93c144865b0dce) (w 0xe2c1e642098312 0x1fcc566874286fb 0x12543cb465b86de 0x1e6a32fc6870f36)))) (q (q (q (w 0x23b60098017001a 0x27e004800f013d 0x1d7a4b9c4cd16a5 0x2134476475f899a) (w 0x5c006868091db 0x183a538c85b0026 0x6244394acd961e 0xd5c4404b0f8fd2)) (q (w 0x103c4634b53869e 0x231e06c8bd4881f 0x61457b85c302d1 0x714292861b1062) (w 0x5fc010808d0096 0x2c4460e86dd0576 0x1e4441b876b049e 0x18a42678803105a))) (q (q (w 0x19c432c86630dca 0x2ccc1a1402185ea 0x72409f89cf00fa 0xaec0bf80bd01fa) (w 0x18a45888c1d057a 0x8433886590cc6 0x20dc12782d905ea 0x142c28385ea8043)) (q (w 0xcb41b3886c857b 0x23121a1c3a30742 0x5241b7450b91c6 0x23c65d388f091c7) (w 0x268a4e7c07915b9 0x189423e49a382ee 0x30ae24f86568c4b 0x2a8a4f0c2e113c1))))) (q (q (q (q (w 0x127c34443b98772 0x113c4fc4aa38946 0x30ae2518c2a93f3 0x2912616c1810a69) (w 0xd3c5114c2f8b3a 0xe5c4c74c318a3e 0x45c46c439793ce 0x30ce0498a86822f)) (q (w 0x11de23b83ff1305 0x22fc2928999067d 0x260e3688554917f 0x15024c0c6e51301) (w 0x7dc59445418322 0x8d42c64c3591a6 0x30e61da8726986f 0xb644eb88eb0c51))) (q (q (w 0x824ebc7ef0bea 0x5142fc883309f2 0x88c550836f11d6 0xaec0bf81bf0436) (w 0x19c432c86631622 0x20dc12782d905ea 0x863f789d70fae 0x28ba52bca571381)) (q (w 0xd6c2cc4a2f891a 0xac576435b86be 0x296e24a8a5a86bf 0x1b62576c22b1541) (w 0xdbc50446d98ace 0xd2429b4c3b8fde 0x1c9a61ec5150a32 0x231261fc2290296)))) (q (q (q (w 0xe3c1904c418c92 0x2e22498c5971262 0x185c35d856d09de 0x93c12686110c36) (w 0x1b345c382bb12f6 0x19c40c381810cc6 0x72416c88c51882 0x13c41cd851892f7)) (q (w 0xa3400e861b0d76 0x93c12686590d7e 0xbcc4868671038e 0xb6455088c51882) (w 0x153c3c888030312 0x17cc41b401d987e 0xb643eb82bb049e 0xbce46286710cc6))) (q (q (w 0x5a427685c30b51 0x23430e861b0d7a 0x2c4460e81870302 0x17cc41b8971049e) (w 0x1b9417981c70382 0x231433886590cc6 0x1f5c3c8882d1006 0x30fc00e854f05b2)) (q (w 0x6244bd401d8fae 0x20cc0e48c3f1882 0x20b44018c3b003a 0x843de87d70f22) (w 0x124c305401d8fde 0x2360e489768043 0x23aa0c3c5f511d5 0x2adc51241c18bf2))))))) (q (q (q (q (q (q (w 0x13b42df85a8838f 0x24c2179c6bb02d2 0x30ac56a439b881a 0xa94154861889e3) (w 0x16642bc8ab48b7f 0xf141e4461b8b2e 0x1b642cd43c58c36 0x72415d43c98bda)) (q (w 0x59c13785730db3 0x182c1c084030b92 0xd2c33189010c1a 0x237c38a86710ce6) (w 0x59e24982d905ee 0x100e39381430ed5 0xa6c5d38b1715e5 0x1aca2b9c19915fe))) (q (q (w 0x13ac2d645c98926 0x24365d38ae28e2b 0x287a067c0cf11b1 0x1ac3934931837a) (w 0x27f4367855892e3 0x1b2c61e497789d6 0x28243f746cb8c3e 0x16d62da82a092f7)) (q (w 0x177250fc1c112f5 0x11dc55ac513068e 0x92c1c1856d0f66 0x1b5430483ff012a) (w 0x240444984dd15ee 0x19d435f86cd0dca 0xbd427586710ce6 0x61c41b8be5012b)))) (q (q (q (w 0xb643c8882d1006 0x20c44bd88390fde 0x306a0c3ca1f1066 0x70447584dd8bea) (w 0x743de897b030e 0x20b44018094830f 0x310204ac2d90f22 0x2abc599817f187e)) (q (w 0x25441881c909f2 0x20dc5f28a1f1066 0x20e40c3897b13ae 0x25600e87ef1876) (w 0xf245df8527146d 0x23ac4bd41878b2e 0x17bc51784e68383 0x119c1fb8ba08793))) (q (q (w 0x11ae402882f08d6 0x11ac2f885910791 0x8ec2df89d917aa 0xf26402882f0472) (w 0x24cc33886cd072d 0x264c30d43978cee 0xdd41f5446b9816 0x1ec47d43eb91b2)) (q (w 0xf0c256803507d6 0x2af423589c10796 0x20bc15585bf1816 0xd65c885f5100a) (w 0x270428a84671359 0xd4478818702fe 0xe5c41a83c9006b 0x19c435f8805105e))))) (q (q (q (q (w 0x20c427586731202 0x742fa88371066 0x25745db88d8830f 0xe5e00e8123024e) (w 0xe5c402882f0069 0x19cc48086710d7e 0x20dc419883109d6 0x87201ac01d0bea)) (q (w 0x155439381bf00f2 0xd441a8569046a 0x20c40c384eb0446 0x20cc3f782d91876) (w 0x1b342fa8397106e 0x137400e40358ce2 0x61c01a82f4830f 0x2543f782d90382))) (q (q (w 0x25c201ac97b143e 0x72461f89530296 0x287c41980350f7a 0xd661d87ef05b2) (w 0x165204ac18f1489 0x16f43bd41878932 0xe5e035820a8383 0x21221e4ca3d0fb1)) (q (w 0x298c43e43eb8926 0x1266359887c88d7 0x137617e83010841 0x5fc103821f0091) (w 0xbe22dfc22300ca 0x13c09a482f8462 0x23ee1ec889e91e3 0x25c60ff81f911a5)))) (q (q (q (w 0x2a9426b843f0e6d 0x1df45de87ba92f7 0x1cca3ddc97b094e 0x1cba4bdc3b50766) (w 0x104c2ea4993876a 0x26b656485ee8827 0x275e31486710569 0x17b4206835d08dd)) (q (w 0x124c52f45ed8bde 0x74411b821c943f 0x28be1da8728846f 0x28de0be80131845) (w 0x297e0c4832d05dd 0x254a531c06b0e69 0x2a4a552c22900d6 0x1ca22b0c0590ac2))) (q (q (w 0xb9c3bc4a938926 0x129425086889593 0x201c3d5881895c7 0xb9c37f4b878602) (w 0x306e0ca8a449817 0x307628184ff0bb9 0x7c2611c5390be1 0x7c6303860b0702)) (q (w 0x30ee18583050a3d 0x2b2208bc11b022d 0x2a8a08dc2f51166 0xc1458248b393c2) (w 0x1c6261ec30b001e 0x17542f74c3f85ae 0x1854317810c9883 0x1dda30ac093021b)))))) (q (q (q (q (q (w 0x2ed4439462f86ce 0x21fc24a88fa976b 0x286247dc8390efa 0x26142f84a19865a) (w 0x10f41d788a0930b 0x3400b86849887 0x201c4744c458026 0x23a2623c83d0f2a)) (q (w 0x23a63d48861103a 0x2f42624c4931085 0xf544a54c4b8b9a 0xdb61b6847e989b) (w 0x2ee2627c1f3146d 0x8244004bb98312 0x2094434887910fe 0x21d45ff88788413))) (q (q (w 0x2ffc4004c5190da 0x21e2629c7f90ffa 0x21d262ac8010392 0xa7a62bc7fd0392) (w 0x19b42cb4c5981a6 0x4c00687968cdb 0x218c6224c5b802e 0x316e41f8c5a988b)) (q (w 0x1c5a62ec4531001 0x13641da873708a6 0x2f3c5de4c5f89ae 0x31743a14bcf876a) (w 0x3186253877c98bb 0x1d4a631c49318bd 0x1ac3944c658882 0x1cdc5da883898cf)))) (q (q (q (w 0x20e45f2860a976b 0x2a4c5a48b5e98d3 0x12ea631cc5f18c6 0xecc43d4c6b8716) (w 0x31be013808898db 0x1cd208ec11d0915 0x276c43d4c71876a 0x2ab40198b0a98e7)) (q (w 0x5cc60d4c758f3e 0x31de283851e9837 0x1bca639cc7310f9 0x1cdc451873316de) (w 0x1c0400689b88de7 0x5f40068bee9147 0x18a44a14bef8026 0x10cc1a884729287))) (q (q (w 0x14a44a14351885a 0x2d465a887f098f3 0x275263dc53d1651 0x2db24eac031084e) (w 0x15a43864b6d8ad2 0x31fe2538bbc98fb 0x32063ab84411069 0x20ca641c98b1089)) (q (w 0x31e43424c85974a 0x1cda63cc6810d56 0xc6429d4c8780d6 0x2f8600a8be08a77) (w 0x2c1a5d6c4191759 0x131452d4b07899e 0x2f661528bd894b7 0x24aa264c4c913f1))))) (q (q (q (q (w 0xc641ac492b978e 0x27e613c8bc486b3 0x11da320c1590c81 0x132c1a144778602) (w 0x3be0ad80ee8687 0xf120adc1790c35 0x133c52f43c582f2 0x28ae4968a2a8c37)) (q (w 0x1eea4fac4cd13e9 0x2f1c0c344c7898e 0x1eee00c8be0830f 0xd6252fc4cd14e9) (w 0xb64285435786ae 0x132e26586ea86b3 0xf121cdcbc70735 0x131450f423f847e))) (q (q (w 0x13161da83a0878b 0x2f32285c3b5160d 0xf0437946eb81be 0x208450788028783) (w 0x2d5c5d646f385fa 0x287e07181390252 0x1cfe411802d0e7d 0x2142411c1f7146d)) (q (w 0x1b9c5344a758ad2 0x13ac26546a78d4e 0x1fc424e876494d3 0x215449b86fe96af) (w 0xcb44204bc590ae 0x2c1a5e6c41f13de 0x13744014be1876e 0x322612f816289bb)))) (q (q (q (w 0x1fca645c1990a99 0x2f6a3f7c7ef087e 0x1d4a646c94313b6 0x15ca647c831088e) (w 0x24aa648c1991246 0xd6c01e454b8a96 0x182424e81c0807b 0x70630489d30c1a)) (q (w 0x152a1adcc8d18e5 0x6dc48648a5914a 0x28ca495cb290a96 0x1dba639c3050626) (w 0x6fc15f4b47968e 0x5cc04a4c8d843a 0x2a0621a8a80812b 0x12b4257853b0641))) (q (q (w 0x724160453b8bf2 0x28662758a189927 0x23b264ac1bf0575 0x23b630c8bdf087e) (w 0x21f441a843f10a5 0x1fbe3f78800992f 0x146264cc4951091 0xf4419185ad1342)) (q (w 0x303a4d0c42d0862 0x74451b4c9b84be 0xc3c1848c72993b 0x224c1e088a098e7) (w 0x63c5d343c18e1e 0x32861318c0e993f 0x1bc43ac85291529 0x18a4229888b1122)))))))) (q (q (q (q (q (q (q (w 0x3743c9488b86b6 0x9844db89c88f27 0x2a5c4a087fc9947 0x26e2652c6290ce2) (w 0x222a653c25f01ba 0x3294445c5f709a2 0x2a845678712994b 0x24cc33883b90d12)) (q (w 0x1cec3a287110c52 0x3174448888d0e9e 0x32942298449089e 0x1a12445c4d11116) (w 0xf02446c92f1212 0x21121e0c88b028e 0xf061e08a3d0bfa 0x3ea448c2d1059d))) (q (q (w 0x206453b40b18162 0x35c5cf40fb8f4a 0x21c46038b7e94ef 0x2db41dc87ad1042) (w 0x112428185db0b7a 0x14a437d4b7f889e 0x2f6c37d4c079062 0x1c4c55186348df7)) (q (w 0xc0c27e82f918a2 0xf4437d85a702ba 0x2dfc60380d7085a 0x113c21f8435159e) (w 0x1bf437886d70ce2 0x5764fe86e70c52 0xf4456046358bf6 0x17ec06b842d10ea)))) (q (q (q (w 0x21bc5fa887b192e 0x13441e084350c6a 0x821e0c5f71116 0x1ffa31ac493153a) (w 0x16f437dc2f505b2 0x182c2518c46953b 0x2a7c16c822f078a 0x17e454e8c531542)) (q (w 0x113c224815d159e 0x18a437e86f10ce2 0xa840528aac82bb 0xd6c0ae888a845f) (w 0xf14422415d8782 0xb6417788750bf2 0x21bc3fe8bf510f6 0xc8c117817f02ba))) (q (q (w 0xd406b842d0862 0x222c1ad8435087e 0x17d4422415d8782 0xd6e0ae8a97147a) (w 0x13f4344871305f1 0x221444385130772 0x262a1dccacf0a52 0x210443682d90926)) (q (w 0x1bf436083b90ff2 0x18a438786710dae 0x10c4191844f0892 0x10fc01a80d7086a) (w 0x35c21683ed0be6 0xd6c21a843f006a 0xee644583c102ba 0x176c30685510a25))))) (q (q (q (q (w 0x1c3c1e286fd0d82 0x17cc43a89e30c52 0x1ff442282d90926 0xfb419183b910de) (w 0x35c216843107a2 0xd6c21a843f006a 0x57644583c102ba 0xd6e12f89b71585)) (q (w 0x33a1dcc07902a5 0x44c34340cf81ae 0xbda1e0c1250242 0x48434243c58c92) (w 0x1bb44814551824a 0x10d421f803512ba 0x10fc21680348c93 0x2574481488b886a))) (q (q (w 0x33c39e49038246 0x29dc39e49b78136 0x5bc07482b694ef 0x31cc53b8b8b02d6) (w 0x189c64640e98832 0x250c16a87b2953b 0x18a433882f505a6 0x2a7e0a1873685ab)) (q (w 0x21f431486ad0b91 0x17f44244ac182ba 0x2a7a560c15d1582 0x1acc6308aa1046a) (w 0x200443e86290d5a 0x23020aec15d1582 0x2a0423d4a9f80f6 0x2a0645b86a913ba)))) (q (q (q (w 0x63c13d80f7056d 0x328437682a1014e 0x3de06e826307e2 0x16e2560c0e31501) (w 0x494355440f881e 0x51c61c4b7f8242 0x1ad44ee843f171e 0x34c0a94bdb89a2)) (q (w 0x2f6e5b48bda980f 0x280220bc4170269 0x13445ed8141171e 0x300c11c8c5a9403) (w 0x76c03d8b2512de 0x300c4eb87be9807 0x2f6c0a18a010e52 0x101c5d44a0182ba))) (q (q (w 0x199c5d4c3f9062e 0x230454f80e31946 0x28065008bdb8022 0x16a41ef83810ca9) (w 0x2f9417086a70e1a 0x1c3c37489fd18d2 0x20b440186290dfa 0x24dc60546a7906e)) (q (w 0x3641ad4c038eda 0x30e665380e89817 0x124c27586a70d69 0x113c41888371066) (w 0x1a9e51e843f0892 0xf6438a4c53850a 0x30e415c8c528e2b 0x30e62fd8a0109a2)))))) (q (q (q (q (q (w 0xa1415c85fb0d4d 0xbe4111892698a7 0x10d421888c39186 0x63c5a680dd147a) (w 0x314c07480dd1586 0x28040ae84d11872 0x14b432a49278bee 0x2b3c24f85dd0b52)) (q (w 0xa144ee83830b7a 0x22c41e88070572 0x1c3c374889309d6 0x27f436786290ce2) (w 0x33c4d046559082 0x10d421f8b491052 0x1c3c36086e90caa 0x211c2fd884309d6))) (q (q (w 0x249c50087971082 0x2f9c20f40cf8bee 0x2c2c05e865593de 0x22dc3508011124f) (w 0x28060678035087e 0x280400880e31615 0xd141e94a01819e 0x107c20e87ad0666)) (q (w 0x2d264f7887113de 0x38c5d4cba915f1 0x30e605e890697cf 0x224c2488c1d1692) (w 0x1c3c4ee88a10d42 0xd421f8043116e 0x280650080cf153e 0xd45a4c43f1479)))) (q (q (q (w 0x222c2db89b898a7 0x33c5008c5301c6 0x2a7c01a4a01947a 0x28060678a011692) (w 0x2852630c23b193d 0x283c2d68abf068a 0x1ba445b86a107b2 0x1e7c57c4a158e1e)) (q (w 0xd4639c0dd18d3 0x136c2478491142a 0x18a4356828509ae 0x13ac04587eb0fea) (w 0x268250ac7f90ff6 0x285421a87ef01c6 0x1c3c37486c109a2 0x1fe43fd84eb0f12))) (q (q (w 0x1d7416a47ef8ffe 0x36409f807f0286 0x124424a848f124e 0xd431486ad09ae) (w 0x1fbc45b86a10de6 0xdb216ac0cf1402 0xd1431b86110216 0x22c4f78a0f0046)) (q (w 0x1a04438891b10da 0xd437982d50f42 0x1fbc45b86a90d42 0x1bc460e84db1402) (w 0x1ab426b8491091e 0x3a2011c0cf0c52 0x2804268802318e6 0x10c463a888a8047))))) (q (q (q (q (w 0x10fc16ac03501c6 0x8e0678023086a 0x98c3cf840f0dd9 0x28f21b6c0e91942) (w 0x8c0678a010c92 0x16f416c86348047 0x10d45a482d48c6b 0x8c2f980cf147a)) (q (w 0x1bc41d389ea8047 0x18a445082d58ce2 0x33c01a843f02ba 0x1e2431a86828c93) (w 0x2d344bf82f88c6b 0x37457c822f031e 0x18a44508671074e 0x19240ae84d101d2))) (q (q (w 0x1bce0678a010046 0x10c411786df1185 0x37437984351116 0x33c268864901d2) (w 0x3a2324c15d1402 0x8c3248c5301ee 0x8e06784d11402 0x177430481ef0f65)) (q (w 0x16f416c8aa1159e 0x1bf43788671093e 0x22844ee837f0c52 0x1fc44208795100e) (w 0xd421f80f7908e 0x8ec0c7821a83df 0x1bfc22784f08c93 0xb644ed8aa1159e)))) (q (q (q (w 0x1fc2278c6290ce2 0x33c01186df9412 0x33e09d8bd68047 0x1bce20e89db106d) (w 0x1bfe3c98a9f01d1 0x13c23f7c5fd0045 0x13c63ac87450e76 0x2c2c05e80e30de5)) (q (w 0x1a8424583d10f3e 0x1bce4ee848d116e 0x1bcc3c085271285 0x17e40ae88a1074e) (w 0x13c2379c7ef0046 0x2c2c06b8c5d0e9e 0x10fc22980350f26 0x8c02486f3086a))) (q (q (w 0x276c37d44f18fde 0x286a379c6290ce2 0x1fbc37946fb814a 0x10fc37f80348de7) (w 0x134437984350fde 0x8c2fa802309e2 0x5e41208bc68047 0x1bce092802289e3)) (q (w 0x1a9c42381191805 0x3a208cc2b909a2 0xa1437981190242 0x7ba08cc02309a2) (w 0x445f38119147a 0x10fc5f380348d4f 0x1a9e08c80110d4e 0x3da31ac6350f2d))))))) (q (q (q (q (q (q (w 0x222a07bc119147a 0xd453b89b70146 0x1a9c07b843f08a6 0x1a1a07bc0230232) (w 0x49c091811513fe 0x1a9e09389028233 0x4a408c843f006a 0x17ec07bc02301ee)) (q (w 0xd45a481ee8233 0x7be0088be70232 0x13444ee810f126d 0x8c08c81ef0c6a) (w 0x222c05180e88c6b 0x10fc2298035136e 0x8c26881ef0c6a 0x3de07b85f90232))) (q (q (w 0x3da08cc4190d4d 0x324c3bb41ef8bee 0x18d6122811116a2 0xd421f8a3d0dbd) (w 0x18d44dc46a783de 0x13d407e80e306da 0x38c54084950092 0x1344353802301fa)) (q (w 0xdb60f780f70dbe 0x1fc231ac4931501 0x88c07186351542 0x3a40288057043a) (w 0x1344353802301fa 0x303a074c1ef06da 0x28405186ed081e 0x3dc01186a701d2)))) (q (q (q (w 0x17cc07b85f509ea 0x1034503402381ee 0x3a62758aea8143 0x23845da8bdb17a5) (w 0x8c3e786ab0e22 0x17dc0b3880081ef 0x1cdc11480f70b3a 0x21a4412815d0afe)) (q (w 0x3de01187cf1092 0x1df45c7849513b9 0x1c40a181471182 0x1aac42484d101ee) (w 0x2e3c51e40f78046 0x3dc54f890701a6 0x8c42484d10d56 0x20044a787ce81ef))) (q (q (w 0x41c56088fa82bb 0x1cdc0a1877d092a 0x19c41ad880102ba 0x3dc06c88490c52) (w 0x204c52841678046 0x3dc06c816704c6 0xe8c1a3836282cf 0x1a4c24784c514b2)) (q (w 0x1ec445b86b51142 0x8c439808b10d2 0x59c03c8737076a 0x3dc06c813f00ca) (w 0x1cda07bc0231092 0xf74308416782ba 0x107c20e8ad10666 0x2f441c8baf05a6))))) (q (q (q (q (w 0x4fc460877d171e 0x59c0388143028e 0x18a445b86710d42 0x134443f85fd1002) (w 0x3dc43488250f62 0x21cc3e786ab0086 0x59e07b85f50046 0xccc19583dd1899)) (q (w 0x1a841bf841f083a 0x21fc45b88a113ba 0x21cc43488250f62 0x2e3c05e88390086) (w 0x2a7c268890701a6 0x8c35581670bea 0x2b8c4ee416781ee 0x134441c8b8f1886))) (q (q (w 0x199a0f7c869104a 0x89c30f81ef07de 0x1df45d782d3044a 0x57439b8143028e) (w 0x302c40086290ce2 0x4fc07b88690f62 0x8c3e7816701b2 0x2c1c3c9803482bb)) (q (w 0x22dc4508693086a 0x21cc03280f70bfa 0x4fc03c8737076a 0x8c0b3815d01b2) (w 0x57621a842c81ef 0x59e1b7845f1269 0xd20f7c1c915a5 0x52c1b74263899e)))) (q (q (q (w 0xcce09482628657 0x39422f84870859 0x23ac199c36f0666 0xdbc0a2812a868f) (w 0xa821adc00b0012 0xcc1ad836d8596 0xd1c072845f0862 0x1b62199c36f0666)) (q (w 0x19c41508663048a 0x7241e282f702fe 0x98e2fe8262868f 0xc842578b810755) (w 0x10c415e83e50672 0x117c0b3842d1802 0xdbc007826301ca 0x258219cc8eb02cf))) (q (q (w 0x39422f8431005a 0xccc0b3866b0672 0xd1a0b3c00906de 0x6e464e433385ae) (w 0x230219cc21f0442 0x65c03e8aad0252 0x23021bfc0e50016 0x2ab44af8995090e)) (q (w 0x98c1bf80e50016 0x1cd21bfc5f50bfa 0x1ffc43b8a630cd2 0xb641738764878b) (w 0x103e1e28a1107bb 0x13463e6891f1421 0xcec1f684f90a49 0x98c1bf819d14aa)))))) (q (q (q (q (q (w 0x8340358b6e86ff 0x19c444c84d10bc2 0x261c17c86751126 0xdfe2fc837e8c6b) (w 0xf9c54746a791d6 0xdbc4cf867d0862 0xd6c46046df801e 0x1bb6353837f06b7)) (q (w 0x133442286db1085 0x1bce26688408db7 0xb421884350db5 0x1b6c2fb835a8db7) (w 0x3941b787a31312 0x59c4df832b0d4e 0xd6a36dc37f0de6 0x1b6c0cb807d1392))) (q (q (w 0xd6e35380e506fe 0x394005895f0dd9 0x14a461b46db8d4e 0xdb650f836c8dff) (w 0x1a9c072800b1182 0x2c39f46db8db6 0xb1c59c800c8e7f 0x2f545ae89a304ae)) (q (w 0x23040a486ed0db6 0x241b7835b0e7e 0xdfc0b3800f0016 0xdfc4de86a701ca) (w 0x1b6e266884486b7 0x272452580330c95 0x26fc35380e50dda 0x292a325c37f02ce)))) (q (q (q (w 0x192c0168431086a 0x59c4df836f0f46 0xdfc35380e50db6 0x1f44e486ec8c97) (w 0xdfc379864b032e 0x1bb2325c6a701ca 0xd6c325873f0bf6 0xd6e35380e506fe)) (q (w 0x1fc2325c5f70dd9 0x133428888431712 0x1b34449820d0bc6 0xbe433886751132) (w 0x1d3e26687288a23 0x166c2b385110452 0x1e8c451870b037a 0x19419586f3137e))) (q (q (w 0x299c4d1825b1392 0xb421884351796 0xf0c325802b0542 0x59c1b780e50dbe) (w 0x1f41ad86a706fe 0x13344e941678c96 0x23041b686ec837b 0x2c4de81670e7e)) (q (w 0x59e35380e506fe 0x1cfc376432b8be6 0xdfc0b385fb0656 0x14920b3c6a701ca) (w 0xcec22c83f90b66 0x59c0ce8a55126a 0xdbc005837f0d4e 0x67616c86d882cf))))) (q (q (q (q (w 0x302195ca6d0ec9 0x23aa195c32b05b2 0x4d21adc5f501c6 0xccc3be40b98172) (w 0x1c82199c80110f2 0xdb617a8897187e 0x5dc4d18b3f1695 0x44402b821d0486)) (q (w 0x52c4838b7d0292 0x16bc4dc829d00f6 0x2e7c2fb85f30b6e 0xd6c4de8af907e2) (w 0xdbc2fa866b11d6 0x37457d435b82ce 0xc24182842a86ff 0x88c10e89868a23))) (q (q (w 0xa8406982b68b67 0x5ac0af81631716 0x17f4585464b82de 0x2be41f7864b153e) (w 0x106407181190f76 0x1a9e1ad816704c6 0x10c41f286c70681 0x38c22f8af9057a)) (q (w 0x59c1b786a704c6 0xccc3e746a786b6 0x21c448e8a108667 0x145c4b189688d8f) (w 0x224c33886bf0a52 0x2c541d546d98cea 0x1b7e1b7845f1732 0x1b6413c82cf06d9)))) (q (q (q (w 0x51436f89bf056e 0x5fc0c782170292 0x28c150814b1182 0xfa4052879f0df6) (w 0x1b6c0718af91752 0x1a9c4de88eb0de6 0xd6e0b3836f06b6 0x1a9e37785070f01)) (q (w 0x1b664da85070de9 0x1b7e28385090b25 0x165a376c26311d5 0x13941b746ef8afa) (w 0x12045d189ec8deb 0xd4c1a0473f8bf2 0x1ec2fe895e86a7 0xdfc1f688c1173e))) (q (q (w 0x38c57c84190232 0x1fc23cfc6ed02ce 0x71456947ef899a 0x133442187f1188e) (w 0x178c297852d0b8a 0xbe433a88930bc2 0x3f4009822304d6 0x26e44838c611256)) (q (w 0x17fc1f885b71376 0x1bcc0b380e315f2 0x15d44df8377086a 0x26f44cf899d0af2) (w 0x117420c87bb141a 0xdbc376835b09ce 0x85c448452f8f3e 0x329c561825f11e6)))))))))) (q (q (q (q (q (w 0x17dc5b28139037a 0x10d4211852f175a 0xdbc50684e7137e 0x1bb40b380e315f2) (w 0x2ddc1a0452f8f3e 0x204e1b78431028a 0x117c22e8af1133d 0x1e7c4de852f1026)) (q (w 0xd6c0b380e30f76 0x14be376841906de 0xd0407184e50861 0xd6c376852f078e) (w 0x1f121adc16706de 0x13e4454452f98ee 0x16221f6c3ed0846 0x2df4645422b8456))) (q (q (w 0x122c02a807f1832 0x17e427c852f0846 0x52c27385f50bfa 0x1bb408c88c106de) (w 0x26a202ac16706b6 0xdbc071805509c2 0x220455c40558dda 0x12b419083370a7e)) (q (w 0xaf45068511095e 0xd6c1b7805508be 0xedc39440558dda 0x17822c4c58b099a) (w 0x1e7e33a8893037a 0xedc4218afd0fe1 0x17cc2fb87c5899a 0x52c3a788970f3e)))) (q (q (q (w 0x26fc36d84e7086a 0x154376836f141a 0x22065a082a08f3f 0x1f1436d488b9182) (w 0x4405288808f8b 0x120c20483f91182 0xdbc0a584e1085a 0x154071835b02ce)) (q (w 0x1f12241c79f0dda 0xdbc0a5874f0bee 0x15602a84830be6 0x2352241c4cd0ed9) (w 0xd1c3d181990b6a 0x149c42185990446 0x18342f184cd16ae 0x6f448088930bee))) (q (q (w 0x279447986730cea 0x159c2ba848305ce 0x283407189bf149a 0x139c4cf8435028a) (w 0x1b7c37684190f76 0xd1e1b7805506b6 0x23bc33d89e50e31 0x15d62f184d10dee)) (q (w 0x1cdc3e782290665 0x5fc28f85270aea 0x2e8403d8aad0846 0x52c50680e30022) (w 0x139c4cf8435028a 0x17f436f84190f76 0xd6c2fc85f509f2 0x2304032805506de))))) (w 0x1bb40b383470232 0x667 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,117660227911766),(15,827042477460491792596444201032),(16,1711431636585504828),(17,74961887142613322434355294),(19,109412682498185),(23,68915671629080378624761991),(26,14362820694),(27,381132868086438622483239765877504878977034),(30,8892123369431062618246),(32,1058442681200779430),(36,11677712430),(42,131955355476063),(70,3948026603128125538351),(72,1121529912375042229),(74,8929061902373466005673),(79,118761685573767),(80,69521389057112789134934210),(88,65288783476244755810246792),(92,4462655056206179551408873255616652),(96,7785381948),(98,517970588104065111),(103,873798944769106058),(115,963870386017198219),(116,13355960682153648021546),(119,2028404386284037923462673126735878),(123,74961887142624318423048286),(125,579390094561829717740479741992),(134,163425615864559321056148537350),(139,7896048723000072126550),(140,986406528176316550),(141,175937967849519),(142,8117553796212875042955),(143,4280068013498871275549),(152,1032498819066746058076244385818),(170,80273610948643),(173,75264524556531677361733805),(174,118211594076249),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,12282028127),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(195,75264524646595972656660652),(198,10846928735012546469894),(206,1414189110826254383),(207,819750800968704134),(208,1035923583082487942),(209,1035927981128999046),(210,1035927981531652230),(212,508963937866702896),(216,15532626910815719833608),(222,1089990964712218719),(224,114856882069391935814860860),(227,616567892931491474929736138946),(229,2170465435547780508135207559380998),(231,10994520702001000833034),(234,13651113095330339184727),(239,129204361674891),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(243,1053944579064422538),(247,481917598943272986),(248,63140682836628136580608174587552268354),(250,103915594293390),(260,5030636815413651565936731016847407),(277,1657386792527921199),(279,8929174493463661822102),(283,842269349196734606),(287,9187564032778806075537),(297,11289668611578937106450),(298,2312442300355490579888528234397714),(305,14698594399),(306,837769598330101906),(307,56826413423925238221193362),(308,1089973376486105234),(312,15385107008019447037972),(345,136351858475160),(346,21475221521),(350,16711983320),(352,423370803921633306),(361,21475319861),(362,1855615545748684881),(374,12685099164),(375,4243233078744483151910),(377,549957784193497929607120731413282958934050),(381,80273610948675),(390,14794739153262386675778),(402,1085495067303846033),(405,102265051316316),(407,1657386792460812385),(409,990906279512858719),(410,9187573052624927908041),(412,68915671633582329186009230),(414,1657386792460353553),(415,117661167575174),(416,126457260597382),(417,100953940049925980071526414),(419,990911778749079647),(422,13208332681419164295238),(424,74961665925842512922214550),(425,128108541304966),(426,1121528813870252208),(427,136905439715529),(428,59379802398768),(429,15436537951),(431,1049465169229701263),(433,247615514018863101733507317766),(436,1121520016703463627),(437,122407687177019236001398790),(438,1441254145810104433),(439,1835103),(441,128657491853515),(442,128656552321162),(446,1008927826593251472),(447,8486488680434569994374),(449,1630361895557636173),(450,120410952851598),(459,1360113478899417105),(461,8892326058356624605360),(469,616567288431679170618536394952),(476,1008902534268649615),(478,13577312604388663763017),(480,102814740168732),(482,8929278076252473671727),(484,981884780835176502),(489,2028466291749516060052333485178886),(493,132502963167313),(494,12483526717),(496,916177787583101432530488442964),(497,12470512451469814947858),(501,1117012562409168989),(502,41210936227063030725262184938020167880),(505,1089990970954121427),(506,65894427117316265315844242),(507,1089988771796639890),(508,1089990970819895442),(513,117653515763728),(519,599233708037462944992677527599),(521,1103503417291497651),(523,74054823978158554413744268),(535,69521204589670402100478086),(540,122408203798455938494070850),(545,12322906983029065572432),(557,9187505488733838868674),(565,9150521906047507890285),(566,940939013525358918276846411805),(568,74961702841849758124474568),(571,247616723276773655335487995922),(577,119857237188636),(588,12987624852548561412188),(601,30239791300630),(602,127008090284167),(603,8412728729037172129949),(604,68917073725758914401157277),(606,123160135155868),(607,34156102444244795325546544),(610,12322861942083848118286),(611,12987624806370683658327),(612,193522167455817),(613,34760233285634986286137366),(616,8929007843780613308462),(622,1540348726613663766),(630,194620672491619),(631,194621209362531),(632,1085493415955988624),(634,15705358563),(635,1062978720112394410),(636,16242262243),(645,12322888965331752198158),(648,14497276099),(657,127007620407462),(663,9150666051479267909830),(666,13282160193960348811304),(667,13282196226605859799080),(669,72846304054487886520344770),(672,1121523315976298665),(675,1121530462063894697),(676,1080992019110232232),(677,74962293200719305290121384),(678,9150666051479267508390),(680,1080966725309087856),(688,15906463915),(689,16242204843),(690,75264635363083714307678375),(697,8523269561548874842287),(699,1085496714625130601),(701,131957302050988),(702,130307833176236),(708,111229218833542497434329136),(710,1657386792259026961),(729,1080957378722119729),(735,51680335159311),(740,193521630584923),(745,136355885498580),(746,1103498469489172659),(747,136355885252788),(758,75264635291046463315312792),(775,3539038),(776,14351864145614343323654),(777,4169446096401391386672),(778,205517995937372217347250667526),(779,14315123789751604543522),(780,963869287847886934),(781,4243233078744013266991),(782,15089733908562725388294),(783,15089887040847405711394),(784,3449143),(785,1445717609974202416),(786,232760536037143348928926007322),(787,3547451),(788,3383390),(789,3481873),(790,3449113),(791,1053928080819183644),(792,3416349),(793,2271889873848535090615370251567138),(794,599235520983470509167410348070),(795,14315123807345938333762),(796,3187043),(797,9187573042176412975271),(798,3285287),(799,9187564044322335940742),(800,247605539200129040543652315146),(801,14647165200672710262850),(803,163425616307353245215308726278),(804,1085468127255675049),(805,9150458859502760444038),(806,34760565182894980355899406),(807,423364206314962958),(808,3547439),(810,846824135369212455401122619414),(811,14942313105852063088706),(812,3383607),(813,8264979098123574673466),(814,1044962120432017583),(815,67707889381477186628796509),(816,3547447),(817,3383611),(818,1445688469694529562),(819,1035946125889290383),(820,481917598875918350),(821,14630510679),(822,15385670039344983539772),(823,80273610948709),(828,3579091739248066789424),(829,3547457),(830,118761685926023),(831,1666395090622799925),(832,1035908187906162790),(833,1089951383434608754),(834,1080944184179867760),(835,702641815480746012),(836,15052993570294320398402),(837,1711431637659377756),(839,3023183),(840,58829979648014),(841,3514703),(843,3187027),(845,3023191),(846,3449175),(848,3514711),(850,3383643),(851,74962293200719307437859016),(852,3514715),(853,1116972981198831736),(855,3121505),(856,4464634536727109369936),(857,193521630584924),(858,53332622934096),(860,1053922586415644778),(863,3383655),(864,3449191),(865,3481959),(866,123709353738286),(867,73148498426714272182354008),(869,487304290122605574901487157182466651111458),(870,3383659),(871,3416427),(872,3481963),(873,36574249303445074409619530),(874,1711434386572542012),(876,74962293200719307437867208),(877,131956025983071),(878,517946396431851546),(879,16175112400),(880,270248416591085594),(882,3383667),(883,3416435),(884,3449203),(885,873798944500670602),(886,1753183),(887,8892384607350803529900),(889,126458467762271),(890,14564335711),(892,1414180314733232157),(893,116010826260627),(895,1657391190909968401),(896,1026919683100868776),(898,508965587939459089),(900,6308724784),(901,833263249520951440),(902,63778922938460),(903,3440734),(904,3473502),(905,15089945614031377539106),(906,111829881547431942942285874),(909,119858445148206),(910,13208413748962376736809),(926,684627416971264024),(927,4888630235815050012419263817187522),(935,119856431882256),(943,1558304301049856026),(944,1094493471136465043),(959,1085495067505270953),(960,1085496168627699915),(962,819735405792378934),(964,837749804301860922),(966,21475319837),(967,1026942225236975816),(969,986407080079843475),(971,981864992377716826),(973,1008886590141939808),(977,133605763694638),(979,2842718),(981,58830046847058),(983,209465086214248),(985,2454431560583041301546289728946210),(989,13087727702),(992,517946946456313878),(993,1089990971155439762),(994,8855491117552639926289),(1015,119859250454586),(1033,569519219266561946579943604319),(1041,1067478468093370536),(1047,21475172369),(1089,95667176218673),(1090,196819561537603),(1091,196819561537571),(1092,1026942225639678146),(1093,4685768987975352563346362665615494),(1094,594267742928275589939755794544),(1095,6308626461),(1097,3449209),(1098,3088705),(1099,21475762193),(1100,3383599),(1101,69823804902845404135481366),(1102,66528238878808),(1103,423388948615282714),(1104,53332622901328),(1106,74962293200719306162569384),(1107,226507516444776),(1108,74962256293719262832951494),(1109,13651108582383788974135),(1110,508965588745044048),(1111,1058448728514674830),(1112,11142297321521979711530),(1113,247617327739620402908436430882),(1114,8855419025868775497821),(1115,3506270),(1116,51680737902614),(1117,1080949679992578107),(1118,11142315338119512449038),(1119,1040455773099180175),(1120,118209782169742),(1122,21475319856),(1123,7158165463547801428106),(1124,132506722082992),(1125,118211527385238),(1126,126457864577158),(1127,70125741106289679358845018),(1128,32989308600346),(1129,1121528814205984944),(1130,1044962122311065775),(1131,1121523864993988761),(1132,963850593868234838),(1133,6715272446999947296814),(1134,3514721),(1135,436899197003194416),(1136,3481935),(1137,1253471),(1138,508965587872096273),(1139,29319919527921814285729866),(1140,594245071879327059109264850984),(1141,14631485535),(1142,74961665921321318558793817),(1143,25841073528846),(1144,66497856824778177679360139),(1145,66528238829628),(1146,30239925600278),(1147,32989040132118),(1148,3800452647788931833870),(1150,1040432131183337622),(1151,9150593984536427307062),(1152,3416445),(1154,102814740168794),(1155,96217603424395),(1156,102816082477195),(1157,14430003350),(1158,8633913992795529773222),(1159,9150283194377475915866),(1160,3383631),(1161,2892111),(1162,9187528005075795230806),(1163,1085494517078286505),(1164,1040432130981970062),(1165,8929260079443331440723),(1166,1035930179346415677),(1168,128653330300989),(1169,15503745190),(1170,8634085096041432768608),(1172,972895731307430035),(1173,614091105900292554434501009580),(1174,16711983288),(1175,102816686727315),(1176,1040455771153162409),(1177,3481969),(1179,123159933321309),(1180,69521315274641193637052610),(1181,1878064273109434418),(1182,3121212),(1183,463901001343180814),(1184,2621499),(1185,66527433572440),(1186,130307833036972),(1187,136905573990569),(1188,517946396431851542),(1189,2028448957264014187361744988487686),(1190,2028404384168011861222355525255174),(1192,11142315338119445266446),(1193,270242369075757070),(1194,72544183090869444419649550),(1195,1666398390298755122),(1196,1053944579265749130),(1197,3959767066),(1198,100615448510550),(1199,599232499111764944048062873743),(1200,824243403734728790),(1202,10335928343),(1203,8892393616199057277072),(1205,63225878470678),(1206,32644945174211963790794778),(1207,96218677321870),(1208,1121528813870096557),(1209,1504261105521393734),(1210,8486511180284925698087),(1211,4243233078744483184682),(1212,1121528813870399654),(1213,131951059804241),(1214,1855549574715605080),(1216,562165746292053944971454513336003915743298),(1217,1914089222441812010),(1218,108208048306936699987705926),(1219,131953073455153),(1220,131951059410991),(1221,1711429987989159996),(1222,120410684440718),(1223,1657386792460615728),(1224,8412728729038447247554),(1225,1035907085978312785),(1226,118211594215559),(1227,8412710711340798935190),(1228,127008760782983),(1229,265742617940303894),(1230,74962293209726508034818248),(1231,8412728726839155589314),(1233,136351858401432),(1234,1666466560019677234),(1235,9187568547375831777492),(1237,1693419988130127897),(1238,9187568541327712297144),(1239,75264635363109006095352008),(1240,75264487681039784630943883),(1241,1914089222441615402),(1242,1085496168627699916),(1244,8486326530506415587462),(1245,981864992377716831),(1246,15369715807),(1247,136354072559711),(1248,8892357587952331268290),(1249,1121529363693240532),(1250,119858982019126),(1251,119856968753176),(1253,14362894431),(1254,128657222615135),(1255,132502896590993),(1256,131955757547615),(1258,14564253847),(1259,6308618257),(1260,8412544060559849750675),(1261,66528171769944),(1262,53332622934104),(1263,100067437764751),(1264,1842027227269890082),(1265,53332421525578),(1266,2621469),(1267,1630365194696540234),(1268,132505110650929),(1270,8892384613399460028624),(1271,12618090910408166268950),(1272,1558298803491651610),(1273,436897547735875654),(1274,50032745693198),(1275,1085494518957400233),(1276,103916131229846),(1277,121502545199192),(1278,3407966),(1279,53332622901277),(1281,7248511036),(1282,7248511035),(1283,8486475169637500256450),(1284,770107),(1285,616567892894588977933727752392),(1286,1121520017039089872),(1289,8486331036855090659496),(1291,130307229155533),(1292,108203325485551235583762519),(1294,1121523315976634537),(1296,1121528813870399686),(1297,8560329705974331408578),(1298,1121530463808970968),(1299,1855536379099578448),(1300,75264118786712700272050370),(1301,75264561576132708304060583),(1302,123159598211216),(1303,981863890114265169),(1304,9187582063672540201140),(1305,614085967264501865862003212471),(1306,1121528814205984976),(1307,1026919682631098536),(1308,6420160574466575908998),(1309,100953275899619970961358928),(1310,6510305368),(1311,9187573055923462799573),(1312,1121523863249158325),(1313,1914091971287842864),(1314,8929061902373466046630),(1315,119861331779735),(1316,770096),(1318,1085497266528002136),(1319,1657386792527462417),(1320,133603012305043),(1321,75264524655623515829674192),(1323,616567590700032066023480500418),(1324,12322888963682014994439),(1325,12765583798204147130397),(1326,3547196),(1327,1558304301117038618),(1328,770077),(1329,1089950282311655439),(1330,544998782937727005),(1332,284758551601751309691830812694),(1333,648596970684858415),(1334,7785381917),(1335,7158129430352400441490),(1336,1035926881885814886),(1337,9150404798711757217846),(1338,1053965465691201632),(1340,66528171720763),(1341,2069053393575331976329668780900358),(1342,75264524642109967228797122),(1343,66528238829597),(1345,508963937866457105),(1346,856719797112265680849350508615),(1347,282280555275775397087943393298),(1348,118761685926041),(1349,972895730301067417),(1350,8929206035155875692742),(1352,1085494518957662409),(1353,981863890114289680),(1354,206716307136616),(1355,62128917299288),(1356,123615100178945846850740230),(1357,13318999609771288756258),(1358,130872714015405558066536474),(1359,968374536943911051),(1360,6308716592),(1361,15052993577442286829634),(1362,32988503293969),(1363,1089990971021205705),(1364,3547195),(1365,75264524642109965081100456),(1366,8929061901822569136274),(1367,1089998115900416135),(1368,1121523315238314134),(1369,136905573728345),(1370,931039112868096016611281748041),(1371,8560329705974532849858),(1372,9187568547375831818456),(1373,75264561580636860640370904),(1374,1121529364297220297),(1375,522480785271013458),(1377,842273746773524627),(1378,968376736504135827),(1379,299615645683329272013247643682),(1380,131951865233469),(1381,1657386790648651824),(1382,423364756406353958),(1383,2621493),(1386,14905419600110645796898),(1387,100066027610166),(1388,6715258910908740976686),(1389,72846045714490915384860847),(1390,1085463728873414798),(1391,1085463729074946190),(1392,8633913992245169733770),(1394,1085463728604979342),(1395,1044962122311000233),(1396,1085496716772638891),(1397,1630361895557619754),(1398,62128715685935),(1399,1040428282691272873),(1401,873796744135131270),(1402,265742617134997526),(1403,13651113095330943262770),(1404,1035946125889290374),(1406,508965587134144529),(1407,1040432681274695830),(1408,7158124910807975280774),(1409,981902926401323098),(1410,8523413684433464967302),(1411,1504258906229702670),(1412,1008885488952279121),(1413,599232499111764944048062873734),(1414,1878064824006098994),(1415,9150620988537844391975),(1416,1396179110363324454),(1417,123155772080189),(1419,96768768532615),(1420,32438411829274),(1421,9187577545776375971992),(1422,193521630584920),(1423,51681006338090),(1424,8412526042313250930856),(1425,842253403929231450),(1426,102816149790859),(1427,130307833077932),(1428,1085496168627437740),(1429,102814606057614),(1430,842269348727054478),(1431,873797845257437327),(1432,8892204438074592379026),(1433,1040455773099180166),(1434,101716571013289),(1435,96217603424391),(1437,824254950485901447),(1438,1008891537675518010),(1439,65592158647310226220613776),(1441,532377692250503800826799186058),(1442,6789226075725338370219),(1443,9150593952648576835612),(1447,72846340947976033335263408),(1448,8265123232005697019962),(1449,1094495120404390089),(1450,96217066496016),(1451,981886983817895994),(1452,118209245298823),(1453,968374534997622918),(1454,968374537145409671),(1455,1585320401457315857),(1456,968374534997680271),(1457,842273747109200022),(1458,968382784086392978),(1459,118210855911559),(1460,119857237205085),(1461,1116971880478941265),(1462,8929278040516533821549),(1463,1089950282781990928),(1464,56826413423925238221193367),(1465,8486321992267675230262),(1466,96218677297287),(1467,121510666248348),(1468,1040455770549117063),(1469,1044962120163614886),(1470,1053944579802652841),(1471,1116995522328051832),(1472,72846193360509896266252482),(1473,481936843349909530),(1474,599232500292505206097327055048),(1475,128657490935875),(1477,7158165463545855164550),(1478,1008923974476701785),(1479,1117015867252736089),(1480,1121528814071316649),(1481,1612345848116207654),(1482,131955691233424),(1483,8855450586257519452304),(1485,986394982230483078),(1486,1103483076057931942),(1487,6752183951195412414550),(1488,8302021236950171861131),(1489,8597218685024632193218),(1490,8634085116382599127127),(1491,96768768655499),(1492,73148498570861897797746822),(1493,128104850071694),(1494,968376736503939206),(1495,51681006321693),(1496,8560298174177856389209),(1497,13087760490),(1499,73146875099735434166681735),(1500,108203104088588605979025455),(1501,128106460790951),(1502,702640713217220636),(1503,8744810635517526139046),(1504,1878063174201868348),(1505,1085496164869308521),(1506,614091407762758516924031418428),(1507,16175112368),(1508,614091105974070521880817033383),(1510,846820508149126330986011484182),(1511,8043483056850581823569),(1512,1121530463808970936),(1516,1121523862846480534),(1518,4624869764775942602002249773301894),(1519,1116991675178483832),(1520,12322934004626560786446),(1521,846818694760842776950768074774),(1522,1089988765688963158),(1524,136355684065397),(1525,124806650757288),(1526,8412557571359201657000),(1527,1026919682631073959),(1528,134706416476340),(1529,1089950282312196177),(1530,1090003059340124272),(1531,1117012564825276509),(1532,4949432886693967323635782427803794),(1533,1116992770998689846),(1534,1117025760709615670),(1535,1693419988130340967),(1538,6936818042713054355603),(1539,1008906932315152528),(1540,16242204859),(1542,6936818046012461760659),(1543,968375087236792467),(1544,1040432681274720431),(1545,69823878640316744065187990),(1546,1612345298024849446),(1547,1121529363692978356),(1548,1040449723772100783),(1549,8929264565456276480169),(1551,121506236194840),(1552,1053941280395296874),(1553,1121528813870317752),(1554,828762948898177171),(1555,8486484121854260568154),(1556,1008926170479853643),(1557,14942313113000029519938),(1558,891350682082698669771368816679),(1559,6863017558368784269427),(1560,8560329705974331482306),(1561,282280555275775397087943393307),(1562,75264524655624065786445995),(1563,202317723664401),(1564,96217603334167),(1565,15571148995),(1566,127006680727726),(1568,75263602219316446341030067),(1570,1080962878159519856),(1571,539769061058762446553242501160),(1572,1053962166686457949),(1573,9187573055923462537397),(1575,1026919682966642856),(1576,113648177709828271225340010),(1578,9150639005135377129515),(1579,8855491099955487432747),(1580,101167352037529),(1581,981883686357368922),(1582,9150422813660022513722),(1583,106394622395774242019590236),(1584,1085468127255666827),(1585,106394622693016218626695262),(1586,8486186877131357364311),(1587,981863889644150799),(1588,69521167552047272040751238),(1589,1008927827197329617),(1590,1090003058870198353),(1591,515043206896254624415253381260),(1592,1089950282312065105),(1596,614090803520885369427733495896),(1597,8892384612846214152361),(1598,522479686363365468),(1599,702640713217318993),(1600,8855401009271242760281),(1601,114856808282388700995469372),(1602,8634085150470546735193),(1603,1116971880478531599),(1604,7158178974346951868550),(1605,74962256293718160435437736),(1607,8486466127797655748697),(1608,1040432681274704047),(1610,1414224295265525810),(1612,9150566911255912357917),(1613,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577050,get4 s2577050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30641508273167d 0x27dc199807f0332 0x4642fc84f91182 0x139c0a283470bea) (w 0x1bb407181670296 0xcce02a836f06b6 0x26fc1a3c1bd0181 0x13842418abb05ce)) (q (w 0x14ec246836f028a 0x1541b786df0666 0xd6c37684190f76 0x16dc28e82a08a3f) (w 0x138429dc42d0862 0xccc28f85f313da 0xdbc36f86ed01c6 0x2e0202ac05506b6))) (q (q (w 0x1eda199c36f09e2 0x19ec32888c5041a 0x1cc447787c889e3 0x261c27886e3131e) (w 0x5fc0ca833312aa 0x2a7c2fe85f9155a 0x1e4c2168b9f07ca 0x19404284e509c6)) (q (w 0x59c1b781191182 0x1eec0718055074e 0x1c2a199c35b0832 0xa742ca88d51346) (w 0x91427485670a4e 0x255c2d386090bbe 0x211c37289011126 0x127433886730cea)))) (q (q (q (w 0x26fc0de80c113ca 0xf4420582e7144a 0x5140a4842d0906 0xf0c1e589c1133e) (w 0x1eec071805506de 0xccc4de835b0832 0x147e37a805489e3 0x4405180a51115)) (q (w 0x13c40a58b9507f2 0x10b402a816706de 0xd6c07183330a3e 0x24c460d41678dda) (w 0xd6e14a813e8667 0x1f12278c5f502cd 0x52c1f3874f1382 0x23ac28f80e3085a))) (q (q (w 0x1eec02a836f137a 0x17dc2f984f10cd6 0x24f4304405582ce 0x21ac413832082cf) (w 0x1a0a278c45f08ba 0x243c3c4851f94f2 0x122c2fe8123024e 0xe140b6457588ea)) (q (w 0x165c03f853d0482 0x15d41c483710f02 0x10d402a8b050846 0xdbc4cf84f90296) (w 0x15452687e88847 0xf14643864c8b6b 0x200443c836f0296 0x3844c684328b6f))))) (q (q (q (q (w 0x13e4211833b1332 0x193633487d08847 0x15446d87e30e3e 0x19a6032836f0296) (w 0x822363c6c710e5 0xdbc0a58145081e 0x82426887ce8413 0x17f433482098d8e)) (q (w 0xfbc2128487027e 0xdbc0a284350aea 0x1f44275896c881f 0x1d8c3f087e30f6a) (w 0x4a410480550fce 0x19a61b7814501fa 0x1f8c38f864d0f69 0x19361b7814b00aa))) (q (q (w 0x4fc03285fd0412 0x159c20780e10cd2 0x10d421186a7133a 0x8261b7857f028a) (w 0x121c580899515c1 0xe1609f8385024e 0x10d407084250ae9 0x1e2428f86aa881f)) (q (w 0x1f403d857507de 0xe1621a840f070a 0xec407880af0d11 0xc8c30b839f0072) (w 0x184430e81c500ca 0x40c15d813f0866 0x93c05e80c3017e 0xb744a486dd04d6)))) (q (q (q (w 0x200433189110c5a 0x2f7c3ad88790e6e 0x1ec441288690efa 0x2934338867510fe) (w 0x14f4111823905f2 0x121424485970b6a 0xd8435383890f02 0x10d410485fd070a)) (q (w 0xddc0a5814508c2 0x1932057c36f133e 0x15438f87b500d6 0x122a104c36f0296) (w 0xc24183890b026e 0xe2436f80ae8713 0x1fc244813e815f 0xfb419d857506e2))) (q (q (w 0x13e40a584351152 0xcee1b78389133e 0x1ae434186d30d01 0xd841b886850d56) (w 0x18d40c484d086e3 0xfb61b7814b028a 0xfb43e78b0f0b6d 0x51402a82090d8e)) (q (w 0x10d419d85fd06de 0xfb61db8afc8677 0x1f943f1871f0fa2 0x2fd456488f2881f) (w 0xe7a211c36f028a 0x224c2f08b6f076e 0xdb433886751222 0xdbc0a581450846)))))) (q (q (q (q (q (w 0x20041f6887c86db 0x1941b688790e6e 0x1224219813f0646 0x17f41c28361090a) (w 0xdbc0a584350676 0x14bc1b8433b8712 0x109409b84270916 0x10d419d80db01c2)) (q (w 0xdbc1c4899f09f2 0x224c5f485e08677 0x21ac39688970cea 0x10d4057833b10c6) (w 0x2be2fa836f0296 0x26ea19dc1bd14fd 0xdb600780150032 0x10d40a2833b0905))) (q (q (w 0xdc61b780af137e 0x319c45e85f716ad 0x12744f286711132 0xe407743858906) (w 0xdc05480c301e2 0x9140e681c50506 0x252a077c6e1057e 0xdc07880c30076)) (q (w 0x3bc07f8103025e 0x316c2fb82ed16ae 0x210c1c287a30476 0x183424e88070f2a) (w 0x16642b385790446 0x1544e2836f149a 0x16ec28183770e9e 0x198c17388f30b8a)))) (q (q (q (w 0x18b433989010ce2 0x19d444985e30a4e 0x52c0a2848313ca 0x15a407d403786de) (w 0x8d42e285c70b12 0x178429985310e9e 0x19dc44989330bc6 0xdc36d88970cea)) (q (w 0x1d3c1b6899f06e2 0x2bc4de89bf138e 0x10d402a814b0566 0x290a01bc36f08c2) (w 0x2dbc33b83b7046a 0xda01dc8f305ea 0x17cc19d40af8bf2 0x51424189bf086a))) (q (q (w 0xde057836f006e 0x1dca057c4e106dd 0x210a077cbe914fe 0x1b6c2b480f1899a) (w 0xde057803681f7 0xb9c4798b6d0075 0x108c057c36f0296 0x13b41f08876825f)) (q (w 0x59c31c86970ad2 0x13fc2ed85290c6e 0x16f45f98586839b 0x73215fc5df16da) (w 0xedc31141cd9032 0x1ddc1b8c235112e 0xdba1c2c7790e32 0x3021f6c03709ce))))) (q (q (q (q (w 0x1dcc2fa82e717d2 0x12bc25684b10642 0x14441b783ed091a 0x30dc5b74423806e) (w 0x52c01d81670bb6 0x40c308403b86de 0x8e462d813101fe 0x6c40c081830f46)) (q (w 0x1fc42b681690072 0x195c26687951086 0x1544e2836f0c6e 0x3042818675170e) (w 0x19cc480860d01f6 0x88c24182e713ca 0xbb4293853d08aa 0x164c526899d0b2e))) (q (q (w 0x52460f82b30bee 0x17140de814b0e9e 0x3ec2b380c10b8e 0x240430680f10ad6) (w 0x26fc02a89e50ce6 0x120c17383ed091a 0xdc1b6836f0972 0xd1c2f98423137a)) (q (w 0x123425b848305ce 0x26f44df836d07da 0xde376836f0846 0x70207fc0db0ec1) (w 0x29b438c413185ce 0x1334423418196de 0x139c0a28b768363 0x23ac1b7803708ba)))) (q (q (q (w 0xb5c0e48aa48383 0xcdc240842a868f 0x1c121f6c36f08ba 0x1cbc437886d123a) (w 0x2b245fa860a8847 0x240449986ff084b 0x121617c86730cee 0x122643d89490ff9)) (q (w 0x21e41db82e70c25 0x5141c28235090a 0x1cda242c36f0296 0x122424281818302) (w 0x265c1c280bd0846 0x17f4240873f081e 0xc6418a830f0bea 0x123402a814b028a))) (q (q (w 0xdbc22e84e707da 0x30201bc0370382 0x17e401b43ed8b7a 0xde0e082630382) (w 0x19ca0e0c4cf0ed5 0x29b2211c9d11782 0x51402a876317fa 0x8d4527448586de)) (q (w 0x12be173898a895b 0x3ea25bc2e702cd 0x23ac22f8a250be6 0x62c4a644b986de) (w 0x23d4259824d030a 0x204c58080bd0086 0x2214443826b0a06 0x17ac29386710d7e))))))) (q (q (q (q (q (q (w 0x1c2c59786f30446 0x2ddc4de89af0b2e 0x19cc480860d0ace 0xdb40a5817705ea) (w 0x16ec2f789470562 0x524506848d0182 0x51424182e7138a 0xdc1b788eb08be)) (q (w 0x27c570424d80aa 0x1fbc2b6824d0012 0x17cc2fb8b2f01e2 0xdb40a585970e16) (w 0xac40bb856701fe 0x117c4d785ef128e 0x183425c8b77137a 0x16ec17a86731202))) (q (q (w 0x1540a4848d0182 0x28340a2848305ce 0x27e01b836f11d6 0x9362f585bb0181) (w 0x27a19ec2350679 0xac4496409f8bea 0x2a3225cc17b02ea 0x13ac28984090646)) (q (w 0x3ec55d86f31452 0x149c0d8836d01e2 0x26f4475836f1572 0x1e3c55d84f681f7) (w 0x6fc61b842d0db6 0x93c4a482bb017a 0x149c0d885fb0fde 0x198c4de88eb1572)))) (q (q (q (w 0x3ec2b386771266 0xb9c33989010c1a 0x279433886bf091a 0x2ddc02a89c50906) (w 0x52c3a7814509c2 0x12045d140fb86de 0x2ae428889910a7e 0x52427080fb0972)) (q (w 0xbd2240c05506de 0x26441738abd0846 0x12044e581c1139a 0x3ec270848d028a) (w 0x1541b781490972 0x1c7c61b87e48383 0x3ec2fc81c08847 0x2ada04fc09f006e))) (q (q (w 0x283437640fb8a72 0xde1b78037013e 0x148404fc1b31721 0x311a0e0caab0a72) (w 0x15ac2b684550072 0x2a42aa80ed01d6 0x173c14184e9020e 0x6fc009852112b6)) (q (w 0x884598823b0b22 0x5fc1228247043e 0x2f409d8af51336 0x10b43f782ed1376) (w 0xf9c2fb8a070cfa 0x267c02a89c501fe 0xf2c3a788eb0786 0x26f41b689c107f6))))) (q (q (q (q (w 0x271c0a28483006e 0x184201cc36f0292 0x20404780c300ce 0x6ac0d782890966) (w 0x8ec62d826b02d2 0x165431b86570446 0x149c4038795119e 0x15ac2b68455093a)) (q (w 0x1b542ef85670a02 0x6c40de81310676 0x1544e283a70072 0x27041fd83cb0e9e) (w 0x271c01b89bd06da 0x51424182e70292 0x1b24616403986de 0x319c32b88ef127e))) (q (q (w 0x14042b58455100e 0x4c419d8a650bbe 0x1fbc2fb81b1037a 0xe438d8229068e) (w 0x2404449862d0c56 0x19d433b86590d9a 0x26fc4f286710ce6 0xfec1e5874f0afe)) (q (w 0xdc4de836d1382 0xacc4e381450906 0x1544e2836f0292 0x2a631188968073) (w 0xdbc0a5874f046a 0x3b636d8037074e 0x26ea01cc0f10072 0x3fe47580db01c2)))) (q (q (q (w 0x117c51f83e71451 0x174415885f08263 0xd1e5128a1d0a72 0x10c438d8ba701fd) (w 0x1454191817f0312 0x17ac29385910a26 0x1bcc51484eb0816 0x4c427c81b1068e)) (q (w 0x19c436d86bf1382 0x3c401b89e506e2 0x514241836d137a 0x238c22f814b0e9e) (w 0x2714475836f0072 0xf1c076403980aa 0xe4078836f006e 0xdc1d380a88073))) (q (q (w 0x2a5440040a9846a 0x149c36283c50f82 0x5fc44985210442 0xb9c4f288f70cea) (w 0xdbc2fa84f90296 0x25ac3bd40ed8072 0x17d40a280ed0eca 0x3aa076c03906de)) (q (w 0x1a40d786110156 0xe7c2ef826b02d2 0x18b400986570c6e 0x15b422a89111126) (w 0x12ac33886750472 0x8744b784b711e6 0x2ff424282e713ca 0x1fa43a087630412)))))) (q (q (q (q (q (w 0x3b43e987830fba 0xd841ba80590086 0x2f409b813b0916 0x10ac21685fd0646) (w 0x27041fd83e50bea 0x13940a283a70786 0xe401b84e30712 0x10e02a836f0292)) (q (w 0x2a62055c5f50071 0x23dc04080bf0186 0x14d40d58231035e 0x12ac32b86890d92) (w 0x109422a844d0bbe 0x224c315812f17ea 0x19cc33a86771202 0x1de4564875713ca))) (q (q (w 0x21f43d4881d10c2 0x5141d380430fca 0x2ac28680550292 0x1c82021c36f006e) (w 0x10b42fe80bd0f82 0x270425b860507ca 0x1ccc5b781810e32 0x10c38f87370e6a)) (q (w 0x13940a581450156 0xe401b84e30712 0x2702021c05506de 0xe2427283c71272) (w 0x20601b836f09c6 0x29b433884ab1301 0x27942758455089a 0x21ec437812f17ea)))) (q (q (q (w 0x207443087790eae 0x11d4021808110fa 0x5240a284190072 0x1fea021c0ab06de) (w 0x10b42fe80bd0f82 0x1ddc4e082e707ca 0x10c3f1887710ea 0x138c1c484e5028a)) (q (w 0x1541b78039006e 0x259447b40438156 0x6ac2ca8b9b13be 0x216c29a84b50a42) (w 0x1a642ef83e109d6 0xc3437288930d92 0x19c433a84550cae 0x279407784a90956))) (q (q (w 0x1dcc3a88a6d05ce 0x217c431886717d2 0x1424407886b0fbe 0x13e402184fb0a0e) (w 0x52427283890156 0x1541b784e3028a 0x106401c8475006e 0x21dc57e87fe8087)) (q (w 0x12a40e640818e6a 0x1b54298856f0ad2 0x11d415f80af0076 0x5141c282e70072) (w 0xee2bf836f0296 0xec43c80a90e6d 0x1b9401b83a70102 0x224c33989010ce2))))) (q (q (q (q (w 0x279433b89330cea 0xdbc0a58145070a 0x106401c85fd0afe 0x8d4390403b8086) (w 0xee055803a8087 0xdc4c88b5306ad 0xdbc22f8511057a 0xf3c1a383208157)) (q (w 0x10b409b848b06d2 0x144401b80551452 0x2ac0a588e3057a 0x1f2a055c36f08be) (w 0x93c05e819d120e 0x17f433187fd0912 0x1a144f281270ce2 0x1f9443a877910f6))) (q (q (w 0x12d41f7814500aa 0xaf428889c10756 0xdc1ab80ab07ca 0x117c01c85f509f2) (w 0x1c82057c36f0076 0x8d425940eb92d6 0x204207817f01d6 0x2f421485fd0a4a)) (q (w 0xeac0a583a700aa 0x2ac1f285111382 0xaf427c803706ae 0xe42fa836f08be) (w 0x6a2040c0af0076 0xe9c3908b551106 0x2a43bb40eb806e 0x4fc2fe80eb1506)))) (q (q (q (w 0x5141d38081090e 0x269c29383ef0296 0xd5c05583e5057a 0xe42fa84f9006e) (w 0x2bc1b7803b08be 0x17cc01cc03904c6 0x1b9423b89568077 0x2fc22a85010956)) (q (w 0xcec25b832b0ce2 0x19ac24189e51292 0x27140d8824f037a 0xdbc0a287ef00aa) (w 0xee4e3803b137e 0x206056824704e1 0x14ac37984f31439 0xac40d38081188e))) (q (q (w 0x127430084a90b9a 0x15c412685f10bd6 0x8d42c485271596 0xe401b83a71506) (w 0x51424188eb08be 0x19cc1b7814b0e9e 0xb6417a86771266 0x20602a89c5138e)) (q (w 0x1b6c1e381311381 0x23ac01b836f0102 0xd02040c36d137a 0x16b4276850d16ce) (w 0x10c430e83d10d7a 0x40c0ab8807085a 0x2f405f80c301fa 0x1f0436e8b110df2)))))))) (q (q (q (q (q (q (q (w 0x2040d88aa7049e 0x19c432c86630dca 0x51416c82f50906 0x27143f7803b08be) (w 0x1541b789c711d6 0xde01c854f006e 0x17ec01b85f90071 0x292201bc8e30072)) (q (w 0xe601b85970446 0xdc01c85b31491 0x4ac2608057142e 0x4dc21683f10812) (w 0x17dc0a2814b0272 0x72416c86248073 0x1cc4394872106ce 0x88c10e80490452))) (q (q (w 0xdc314403b806e 0xe6271803880ab 0x41c024803b03dd 0x5843438b010d72) (w 0x36c0708b030f12 0x1ae201dc0370276 0xfc401687970f56 0x10b4218813f07a2)) (q (w 0x52c2fb85f30076 0xee0a28039091a 0xa0c02d82451929 0x2dc1c883870103) (w 0x202054c0110982 0xc6c20a837300c6 0x2eac11c80130152 0x2061c3837280c7)))) (q (q (q (w 0x9040fd81f300b5 0x159c2cb81bb00c6 0x19cc33189010c1a 0x30417a85bb0ce2) (w 0x27b4040848d05b2 0x29843b240638dbe 0xbb427185f300c6 0x18e01b82b30bee)) (q (w 0x1ff2054c0371411 0x1fec390876511ca 0x18c05480ab8fe2 0x17dc2f980e30276) (w 0x2922031c1490296 0x165c4c440ad806e 0x285c05680af8446 0x241c20487a30982))) (q (q (w 0x138c0a58063085a 0x2fe01b8aa080c7 0x88c05f888f0ec9 0x4c42608a170b2e) (w 0xec03184e316ee 0x30e01b85f70072 0x8744b781fb0485 0x320c42140eb80b6)) (q (w 0x11e4083862e81db 0x19cc352890101da 0x10ac1e882f50ce2 0x17342f588d10a3a) (w 0x18ec0da82b10346 0x26c407581bf03a6 0x3ae01b82d90012 0x16c3bb805d0265))))) (q (q (q (q (w 0xb6446881bf0392 0x1ddc4c5877880bb 0x240402e80ed020e 0x261c46286730c62) (w 0x52c16c80eb0f46 0x1234061814b0156 0x5242f980810bee 0x17601c803b00c6)) (q (w 0x72462b858d0e61 0x231433b89531266 0x149c4c480ab05b2 0x16bc1a085eb144a) (w 0x1ec21684310f46 0x17cc02e80650276 0x2ddc0a580090bee 0x17601c803b00c6))) (q (q (w 0x16bc1a0853b0bd5 0x174071842d0862 0xec004803900c6 0x10c201cc14516ee) (w 0x19ca01dc02d0052 0x2b417a82230cda 0xed446f405d85b2 0x172031c8510e62)) (q (w 0x28b4635405d891a 0xe425e814300ba 0x1a94542897280bb 0x20601b83671222) (w 0x214c3958b0915f9 0x2060408a268157 0x30e01b80ab12f6 0x21d4398823500c5)))) (q (q (q (w 0x25ec57e40638186 0x20ec4218729108a 0x17cc246814300c6 0x17601c805d097a) (w 0x18e1da80370101 0x18c040c1430e41 0x1fec3f884bd091a 0x17401c87f30be6)) (q (w 0x17627080398bee 0x25cc1d881430e55 0x2a1c34c80070652 0x42c084840107c6) (w 0x240452f84790c16 0x19c433989110d4a 0xb641cd8223118a 0x202c3cc83770716))) (q (q (w 0x17425e84bb1096 0x1674246841906ce 0x1e01b8039081a 0xe400384e11075) (w 0x21e41c78a4c800f 0x217c26f845f133e 0x1c21a85f310a2 0x50c05540078072)) (q (w 0x17cc02e84bd10a2 0xdc3d34007800e 0x27ea031ca5f00bb 0x1c01c8037086a) (w 0x2ae0a08472800f 0x131452c80670219 0x1fe40408037076a 0x11f404980ab14a6)))))) (q (q (q (q (q (w 0x239c35689110d4a 0x103421a848d09ae 0x1fcc1b387eb0f0e 0x17cc09687fb09c2) (w 0xdc2fb87f71112 0x10e0a180428157 0x2ac3fe83b3097e 0x12f425d87f3062a)) (q (w 0x103421a848d09c2 0x17cc3fd87f10072 0x31e2003c5f7000e 0x38c3c2889b0db2) (w 0x10d405e84df08be 0x144448584bb09e2 0xc4c00a80190622 0xc2c007830f060a))) (q (q (w 0x1e01b85f3000e 0xe601b81890c9d 0x2ae01b8b8310a1 0x276005809d085d) (w 0x214a061c0370d69 0x1ac00d40eb94ea 0x3be1d9884481db 0x2772078c36713cd)) (q (w 0xdc26b40ff806e 0x42e01b87088207 0x1852086c17118f5 0x11e452f804500d2) (w 0x1ab448886a50742 0xdc1b383b509b2 0x4ae0ed8160824f 0x1c3a050c4090141)))) (q (q (q (w 0xdc44f412d806e 0x4c61dc813e825f 0x2e12099ca470539 0x1e0038a070142) (w 0xa845ae80dd02c1 0x4de01b841a8143 0x11f209cc03709b5 0xdc23d4181806e)) (q (w 0x69e01b8478833b 0x13520d4c03709b1 0xdc20f41af806e 0x6d601b84208363) (w 0x11fa0dec0370839 0xdc1d041cd806e 0x7ee01b83a283df 0xe92104c0370739))) (q (q (w 0xdc4474247806e 0x98e01b8678849b 0x22e2138c03713b5 0xdc08f42bd806e) (w 0xafe01b889c823f 0x27f2176c0370c1d 0xdc45b430b806e 0xcae01b8710861b)) (q (w 0xb0200fc037003d 0xdc23642c1806e 0xd0601b8a3a8677 0x2282024c0370091) (w 0xdc58f4361806e 0xdb601b88ac86d3 0x2afa177c03705dd 0xdc358436f806e))))) (q (q (q (q (w 0xe1601b8bae86eb 0x2321c3c0370e19 0xdc576408d806e 0xe2e01b89768713) (w 0x23e21c7c0371599 0xdc5af4391806e 0xe7601b85be8737 0x31f21cfc03718bd)) (q (w 0xdc5e243a1806e 0xe9601b8bcc8747 0x318a1d5c0370989 0xdc4a143b9806e) (w 0xf1601b89fe8787 0x8a1e3c03709b9 0xdc4eb4023806e 0xf8e01b8654879f))) (q (q (w 0x3da1f3c037152d 0x14e45184037806e 0xa459d40f797a2 0x19c03483d287e3) (w 0xd9c2218247075a 0x264400343ad865a 0xfee10e8048800f 0x6c2200c06500d6)) (q (w 0x7fc2cb44098d42 0x4ce09985b883ff 0x3ee510830501f5 0x872206c02b0345) (w 0x20ca1afc21b06be 0x20a21a1c3670686 0x139a207c841160e 0x11443444415935a)))) (q (q (q (w 0x27c5bd441b8896 0x17ba04fc5390bf6 0x2cca20ec2a5173a 0x29140f983f11812) (w 0x7ce0cc8aff0ae6 0x24a212cc259181d 0x12440d4441f81ba 0x97c60244218752)) (q (w 0xa945ce8bd0884b 0x28d40fe8354885f 0x11b60058c6883fb 0xbe2239c493024d) (w 0x17ec3ff44758cf6 0x11e603d8ade88ef 0x1dea23dc0550df9 0xbac212447d8286))) (q (q (w 0x11fe0a58242884b 0xeaa240c2a90539 0x120e1da81a91226 0x1492242c2171665) (w 0x2cb409f44898332 0xfcc05d80a68923 0x12a62de89aa8177 0x732255c3d9025d)) (q (w 0x345ee44b387b2 0xab451b400d8026 0x14e461d42af855e 0x2bfc2f488d4896b) (w 0xfca25bc86f0fca 0x11430844bb970a 0x12fe116861e897b 0x14e4260cc3b1445))))))) (q (q (q (q (q (q (w 0x5400c801a898b 0x6761ec819c899b 0x1dba267c3d90369 0x2b2268c7f30f1a) (w 0x1a840da44d5846a 0xd0e1a181ee89af 0xcaa26ccb0d0615 0x8a408544db91c2)) (q (w 0x137e52e82ec89bb 0xcaa270c5fb1065 0x124c08144e39366 0x13ce11180ac89cb) (w 0xcaa27bc2791481 0x15a40b345018da2 0x874206821a8a3f 0x1454361832a881b))) (q (q (w 0x23e04782548a53 0x100a12ac5fb0039 0x19c405689e5046a 0x1e410f440380aa) (w 0x149c61885988a57 0x14d60d686328a5f 0x20e429c8805038d 0x179c55e8a7c838f)) (q (w 0x308a29dc839100a 0x20140e3853b156e 0x100c41a88390a72 0x91408b82ce838f) (w 0xbd4144876b05a2 0x1bdc33d866113ca 0xac3eb801d0bbe 0x14bc10d817f043a)))) (q (q (q (w 0x13cc2018835100a 0x14be02a88a6822f 0x13cc29dcb290a4e 0x2f9412a811703a2) (w 0x100c41a801d038e 0x5c42fd8b28822f 0x14ea0e3c40d06be 0x20d400e81dd03a2)) (q (w 0x20d400e81c70806 0x71e08b84f30806 0x7420685fb1721 0x5a229dc403106a) (w 0x6142b6825106d6 0x14542aa85a9004a 0x1b44374851304d6 0x4b429386190d86))) (q (q (w 0x2e44275838b0656 0x7740e888331652 0x20b4279853b037e 0x20dc3eb88030f22) (w 0x20c42018835003a 0x960e38839022e 0x15ac30f83270d11 0x14542aa81850ada)) (q (w 0x149c36186d10a26 0x20cc59484eb0656 0x14ec0df81dd03a2 0x200c3c8882d003a) (w 0x20c420188350fae 0x16f441c85c10b86 0x20dc08b802509e6 0xbd2012c01d1812))))) (q (q (q (q (w 0x1d2420d811793c2 0x128c253876b0282 0x89c4018791105a 0x20d41e5882b0f7a) (w 0x15433880ad0806 0xf2c41583610186 0x941d38403106a 0x20a41b384e0838f)) (q (w 0x1c9c03581ef0bfa 0x71c1d3830d0d26 0x71e01287bd003a 0x20e2193cbe50a5d) (w 0x149c1938bb9122a 0x1ef441b84030fae 0x96012832b0d86 0x20cc01284f30b31))) (q (q (w 0x71c201883504aa 0x138a00ec01d0bee 0x124c061402586ce 0xbac1748b20838f) (w 0xc9e26d844284ab 0x68a1b5c4a70185 0x42a1c5c22112de 0x16f408f43cb846a)) (q (w 0xcb4204830c823f 0x102657587d88807 0x4da270c5bd070d 0x117c00344e387a6) (w 0xb4426f4007941a 0xb3c148888c8a2b 0x14be28a819703a2 0x2fb41678217027d)))) (q (q (q (w 0x14540c788630a5e 0xa7c297c1970aa2 0x2cd40fc8c448a77 0xce229fc2790436) (w 0x14ec12b852f00fa 0x242412f868510c6 0x1a12297c52f0542 0x14bc06c80df164a)) (q (w 0x6e662281b90a77 0x2e9c11080730485 0x364297407383b6 0x76c02882ce8ae7) (w 0x207c014857302de 0xa613c852f0526 0x882028c17300e5 0x6e401480510dd6))) (q (q (w 0xa62978295103e 0xce429f813d059d 0x14bc149829510c6 0xa601481d102ee) (w 0x88414b8551059d 0x1a1403d852f07e2 0x14bc1f88029181a 0x14ec0fc847e80a3)) (q (w 0x6640c7802310a6 0xfc402882c30536 0x14643e80290a5e 0x207c02881db0dd5) (w 0x10d44c240518a5e 0x13ac09684030d82 0x207c4634073865a 0x159209ec0290a5e)))))) (q (q (q (q (q (w 0xa5c1678a2b0502 0x17dc02880290a5e 0x1ec48c80090aa2 0x1ec110813d03b6) (w 0x1dda014c13d03b6 0x14042ac4051893a 0x134416b8664827b 0x7e612782c08373)) (q (w 0x152418b835d1881 0xa5612b8261182e 0x86c160c2390e01 0x17521aec2570c92) (w 0x117c2f78413172e 0x984380829503e6 0x24b41ae801504ae 0x7ce14b81db0526))) (q (q (w 0x1e5c2ea8ab30995 0xa4c05e82450bfa 0x58c18982610d06 0x248c34084eb04be) (w 0x97c3418163052e 0x1ae20b1c95d04c2 0x97c0b182958bf6 0xfc6492884e82c7)) (q (w 0x20ea23fc4130bd9 0x132e42a882b0996 0x2fc41fb84070bdd 0x14ee22087168a5f) (w 0x58a267c32d099d 0x76c1ae416381be 0x211c57b88428a7f 0x104c20b85d48a93)))) (q (q (q (w 0x11fc2088134882f 0xbac030814508de 0x58c09280d301c6 0x305c2a287010a86) (w 0x95c149892d04c2 0x4ec1b9805a8823 0x17ec18d81250bfa 0x1514380816303ae)) (q (w 0xa4c12b892d182e 0x29a43df413b84c2 0x1f343de87c90f8e 0x1cbc201872688ff) (w 0x100c48d81bc8aa3 0x1dac114824c8acb 0x4b434e85510aca 0x11bc0a58ba108fe))) (q (q (w 0x11fe21a80150642 0x119c09d805f02a5 0x2f4122841108fe 0x97c297812501a6) (w 0x38c14b853f0a86 0x151438081630bf6 0x95c07b892d182e 0x16aa09dc2610526)) (q (w 0x18420b44119236 0x17f41b9406185d6 0x494038805f00b6 0x16e12b870103ae) (w 0x2c1c0da83d914c5 0x21c202fc32d0a92 0x20ca02fc05f0822 0x17c48a883715ee))))) (q (q (q (q (w 0xc3434e86e90d26 0x1b141d385fd025a 0x18402d8c0709ce 0x16ec20985d50636) (w 0x1c042fd813b0bde 0x91460b80f70a8a 0x15fc05e825704c2 0xa5c149892d0a7e)) (q (w 0x16e0b1812501c6 0x17e42a83f10995 0x18642980eb0455 0x20d209dcc8110a5) (w 0xc34350856507ce 0xcbc030405f80be 0x2ec4293813b190a 0x17c02480550dae))) (q (q (w 0x2405e84f91666 0x58c02d80d301c6 0x9141308293052e 0x76c03d822080bf) (w 0x17e0b1829700be 0x27bc030c69b186d 0x8ae43888410e5e 0x30dc28984eb0e61)) (q (w 0xcb434f89330d86 0x1841f1432f874a 0x8ac19788470e6a 0x16ac1ec854880c3) (w 0xdce35083a4865f 0x1b5c2f786e51349 0x246c1158c37086a 0x8ae43788710e5e)))) (q (q (q (w 0x76c10c81bb03e5 0x7ce0b1814b052e 0xcbc10cc6e70615 0xcbe13082450b76) (w 0xcbc2f7843500c1 0x95c60b85270456 0xa4c02d805f0296 0x1861228261017a)) (q (w 0x8ac030807310e9 0x52c12b8c170a4e 0x2f4149805b00be 0x110a030c24504c2) (w 0x1cd45f98c370d1e 0x18443b884710f6 0x305c293814b0456 0x2f4149805b00be))) (q (q (w 0x2ccc122826104ae 0x58c07184f90012 0x1ef2030c261052e 0x7bc032806b03e6) (w 0x30dc1db86d71222 0x20d4414872706ce 0x305c29380611066 0x95c130805f0296)) (q (w 0x17ec071805b0526 0x102c1fc405b8bfa 0x1863e185ef00bf 0x1ce4bd8b0910a5) (w 0x4ea0b1c2e70e31 0x11a415841f38766 0x8fc2e58a3f17a2 0x7f2115c17102ee))))))))) (q (q (q (q (q (q (q (q (w 0x7ea11fc17914ae 0xa946254293876e 0x17340998090865f 0x207a048c2a504b6) (w 0x16c14f4133896a 0x102e21f810287c7 0x16621f1c3e30535 0xaa41f144118a8a)) (q (w 0x142441141938326 0x105e22c84f08827 0x11e21bfc00b06fd 0x12d411f41d383a6) (w 0x110e36f899c847f 0x30c222cc511140d 0x5f400644699876 0x276052809c801b))) (q (q (w 0x8aa0bec4ff0a69 0x1764011422b896a 0x27e25a809e8047 0x11b207bc17701ed) (w 0x8ac59340dd81ba 0x2cda115c8d306aa 0x8940be446d81a2 0xdd61da837482fb)) (q (w 0x103a215c5b10855 0x2f8442043438686 0x103e4148729108a 0x2f8223cc5630a49) (w 0x8a4395447f89b6 0x21541f885288997 0x31fc07f44f1909e 0x124c3a544ff86c2)))) (q (q (q (w 0x14a609c81a90882 0x4360cf81b30219 0x67e57381bb15dd 0x20ec42880eb0049) (w 0x24c1fe8a868367 0x6ee11d82c08127 0x9e044814d004d 0x536221845d09cd)) (q (w 0x1042160c065048d 0xebc55143fd8476 0x7ea208c1030272 0xd9c0f741fb8d2a) (w 0x110e114838483df 0x1a0222ec1c911a1 0x26ac3a5452f9432 0x2c6229ac8291092))) (q (q (w 0x2f3c1b0453f820e 0x167455e454381fe 0xde41c085528a93 0x234c1c6835486f3) (w 0x1fec27587f88703 0x15ce5b987e28acb 0x252a2bac43f06c1 0xf5c575804b0662)) (q (w 0x91c1bc834507be 0x7bc3d584eb14be 0xcac36888e106ce 0x87a1bcc30d0d52) (w 0xed41b045799792 0x162617387748b0f 0x20f443281d51059 0x2b20eac50309fa))))) (q (q (q (q (w 0xa8c14c44fd930e 0x6f214ccc4f17da 0x2c5db45038d42 0x16561e7872a8b23) (w 0x86a2d5cb8d11e5 0x16b60cb81d10472 0x2fc06185831409 0x16be1ee84de8b07)) (q (w 0x1ab40d7858109c1 0x9c43be41af80aa 0x13b44f0851e8b03 0x14cc09686e907c2) (w 0x15437885df17fe 0x30ac31b86bb0d2e 0x160421f844f1546 0x1dc4249849f0946))) (q (q (w 0x1df42de87670eba 0x9b417943e18ede 0x177c5ff8533158e 0x15bc32b85710b7a) (w 0x4b41f684e10dd2 0xe843b3875d0ee2 0x15437882f38b7a 0x1dbc3be8449089e)) (q (w 0x6bc4be43a187c2 0x1dbc1f083a100aa 0x177a0d7c77d0b7a 0x52439c43a18a62) (w 0x1bc41d082f3089a 0x1df42de858100aa 0x181425642f3835e 0x54438c82350216)))) (q (q (q (w 0x6bc17980550dae 0x1a241bd801e82a3 0xbe456787130d1a 0x19c43b3875d0ee2) (w 0x1154226830d0d26 0x16f402a86f117fe 0x1ce422384e7074e 0x9c421a82f3091a)) (q (w 0x7e0d7877d02a2 0x1ca0a8c4a90e71 0x1cc20d7c3a7141a 0x10ac54842f3846a) (w 0xcd44da8321069e 0x116c51f8a250642 0x14e425a8bc70702 0x2fbc5f58978866b))) (q (q (w 0x15143bf85f0869f 0xc45b18aac86f7 0x158c23c8b330016 0xf86632884e8743) (w 0xb40188491155d 0x10ae0cc84891666 0x2002226c1450f35 0x5fc14444558152)) (q (w 0x12a6111810a88f3 0x19ec0a289e50ef5 0xb9c26f44ad85da 0x14c60cd8b7489db) (w 0x1ffa299c6eb0541 0x9a22a2c0a90bfa 0x68404e827707c6 0x2766118a130bde)))))) (q (q (q (q (q (w 0xd8424783af0d11 0x2374210841b01fe 0x1eb408b4269861a 0x219413480550ce2) (w 0x1d642a288471042 0x9de11380ac822f 0x1cd208bc7cd022e 0xbb433d82b50296)) (q (w 0x45c42a841b8f9a 0xb6423b4117828e 0x45c26e873488ef 0x11cc423448f8f9a) (w 0x21dc08b85fd0e6a 0xb6417384770ffe 0x106c42a88210f5a 0x8445944117891e))) (q (q (w 0x11ce28a82ce8837 0xa7223bc2ad0505 0x14e4234429d8556 0x9cc47e448f83fa) (w 0x158e4f084de89bb 0x211a2b7c5391869 0x151606184930a8a 0x21da2b8c079022d)) (q (w 0x8740df8ae90aae 0xcac36883950ae2 0x88c08b85970ace 0x151463883a7015a) (w 0x145c0bf852a872b 0x21c42938c71072a 0x4b436083550b32 0x2b41118545074e)))) (q (q (q (w 0x112407f4117822e 0xeec0b48c2b0cae 0x2b3c417822d077e 0x11f20b4c0550ce2) (w 0x1cd402a867113ca 0x2b408b887f02d2 0x1eb441088650a8a 0x215208bc54518da)) (q (w 0x25ca08bc117095a 0x11a41aa416989b6 0x96c0dd43958a72 0x45a1ddcc111922) (w 0xb741f643bf8bea 0x12b62fb811688fb 0x1a5226ac4d50e2d 0x14ae071834108ea))) (q (q (w 0xaea2a2c4eb01e1 0x80e1278b110406 0xda215dc5f3022d 0x31c3f24571849e) (w 0x111c42445818eae 0x6c40da83d90e96 0x16c6333813e8363 0x10222d9c59d0bfd)) (q (w 0x1162204c7e30ae6 0x15ce184830f08be 0x16d643c86911091 0x154c3d5860106dd) (w 0x16de1b3832b0da2 0xcc4321834d02d1 0x4f40e786470c8a 0xd3609686c106ce))))) (q (q (q (q (w 0x123442b83a70299 0x11c52f89f10b6a 0xf5c41c834d0096 0x15b42db83df07b2) (w 0x154c43e85670ad6 0x4f435486d10a8a 0x21241b3830d0656 0x17ec43c85fd09d6)) (q (w 0x209443985f7022e 0x12e10082b910d2 0x16d4123834514f5 0x21a44128001008e) (w 0x642483670a9e 0xec40328add0e6d 0x190c1948169048e 0x40e786470c8a))) (q (q (w 0x2094078856b10fa 0xc34349820110d2 0x2bac1b3855303d6 0x11e424832b0da2) (w 0x2fdc17582e917bd 0x16d2078c2d10c16 0x165c200814d874e 0x182443e85670376)) (q (w 0x15437e886b0a3e 0xca412341eb8a9e 0x191c32280690c86 0x18140128001039e) (w 0x215c0a7873703d6 0x20945fb84930936 0xc34349820110d2 0x2f7c0f4884906ce)))) (q (q (q (w 0x532000c50d033e 0x6ec56f859700ca 0x1a2c1c3887d0ace 0x1bf44358bdf0002) (w 0x60cf854f00aa 0x165c0a6c22305f1 0x8820a7c5b5074e 0x21f40a7806508f2)) (q (w 0x1fa42a785670ad2 0x124c0a28856829f 0x95c0a7838717ee 0x169407882cf0002) (w 0x13e40cf80470b3e 0x19ec2ce82b90a9e 0x15437e82ed0cc2 0x21241ec83d707be))) (q (q (w 0x4fa000c04b0a1a 0x1f45bf404780f2 0xe9c1db846a8097 0x17f442485b5004a) (w 0x19410981bf10f2 0x3c603c87370bf6 0xed442b814517ed 0x212400085b50f56)) (q (w 0x3c42fb81170bfa 0x17ec025887900ca 0xd0a000c0790e6e 0x8e4020404b80ca) (w 0x3c612d81168083 0x174a0a7c5b9022d 0x167427c419f8b3a 0x7a62ce83f8839f))))))) (q (q (q (q (q (q (w 0xfda0f5c59d07e5 0x98408b425b8b3a 0xbe62ce89c284c3 0x45a194c59d1519) (w 0x1674557434594a2 0xd5e2ce8356869b 0x2ab21d8c59d1615 0x16744af43d78b3a)) (q (w 0xe8e2ce83a287bf 0x8ba04ac59d0129 0x16745d4422f8b3a 0xcce2ce833287e7) (w 0x105207bc59d01ed 0x167425d43f78b3a 0x2ee2ce80ba87f3 0x45a20ac59d17e1))) (q (q (w 0x8ac08b432f865e 0x11ae2ce8c168457 0x45a030c59d00c1 0x16743e1423f847e) (w 0x126e2ce84f088f3 0x45a02fc59d00bd 0x16740ea40918122 0x12ee2ce859083ab)) (q (w 0x272215c59d0855 0xcd408b409d8b3a 0xe862ce83a0866b 0x1ff208bc3bb022d) (w 0x15dc42843bb9176 0x1b0c42982ef0a2e 0xd4195847f065a 0x5fc10a89d91686)))) (q (q (q (w 0xa7c04a86fb109e 0x213457f892f068a 0x1e6c06c80650e56 0x1dba14fc07d00f6) (w 0x2cf408781bf0372 0x4fc10e80fd0242 0x36400580ad0446 0x74421281308373)) (q (w 0x36400587f3167a 0xaa415280170152 0x6e403c829f0556 0x18840964131909a) (w 0x2d9214fc28f0373 0x38400584910066 0x10961b38050868b 0x215a1a2c07d0689))) (q (q (w 0x127403144919932 0x24141e080fd00c7 0xd1409285fb0d72 0x113434344f18242) (w 0x18e1b3806313e2 0x1945aa83ab0899 0x10d41cd444d868a 0x50c288879b0036)) (q (w 0xd142268b01028a 0x191c0c182888737 0x167c2d1813d0c82 0x1eac305856d0b86) (w 0x127408281010c1a 0x18c1cd868705ce 0x19bc17d82b90402 0x1a4c02a86fd0d5a))))) (q (q (q (q (w 0x4b4310830d0d52 0xd14591834506ce 0x18e1a28295095a 0x21d421a8b1d10a1) (w 0x2e442a389471416 0x2f0c2ef410590be 0x60e00085bd18a2 0x4160b984150209)) (q (w 0xbcc2c6850f0525 0x179419442938e62 0xa4c43a8b2906a6 0x1b5c43685bb06de) (w 0xa4e186869300aa 0x27840a2826910a1 0x11dc3aa84df1242 0x60c0828a370526))) (q (q (w 0xb3c41781d10426 0x29433886ad0de2 0x1541e883e90132 0x210c03283450b62) (w 0x217c09f80790e62 0x36c3d2881910ba 0x2a5400040a589e2 0x149c61b887512f2)) (q (w 0x73c03c873116f6 0x1bc436b85fb095a 0xb3c1228288820b 0x1884082817f042e) (w 0x4fc00c8055025a 0x17ec05284f101b6 0x18c28a85fd095a 0xdb40f78844814b)))) (q (q (q (w 0x12bc3b6410580e6 0x6bc1b3848d108a 0x4fc0328341048e 0x51422f84310646) (w 0x17f409f8065020a 0xc3434980550dfa 0x20ec1f885b6820b 0xed454941838a9e)) (q (w 0x117c0c180ff06c2 0xf441f48329086a 0x41429c85b106a6 0x149c25685fd01b6) (w 0x1543788a94820b 0x149c08280010307 0x12b409f8079068a 0x2112082c4f101b6))) (q (q (w 0x1614123859906ce 0x10c41a08323074e 0x6be111813f00ca 0x1a4c0d7843504e1) (w 0x17f40c1830d015a 0x41427880db095a 0x7bc1b0883a835f 0x12e422d88c900e6)) (q (w 0xa1421a846508be 0xbe2149c30d0d26 0xa4a14ac42d07d2 0x414a80ad0446) (w 0x1e40328019035e 0x36c25685fd027e 0x18c052810509e2 0x2965ad878480c7)))))) (q (q (q (q (q (w 0x8040328ad90d21 0x13b43b141058fb2 0x1f6c149c145035f 0x17f4278813f020a) (w 0x41606d85fb0fc6 0x97c561821708e5 0x29406d813f020a 0x18e278834500c6)) (q (w 0x41603184a91649 0x2f40a282bd15ad 0xb3c54f82451212 0x18c0ed810505a2) (w 0x49c38f429589e2 0xb9c24987630286 0x1e0c3f187d90fb6 0x17ec2fe82b90fa6))) (q (q (w 0x18c2788a9f020a 0xb3c122829f052a 0x8840bf810505a2 0x76c03d8909017a) (w 0x6a2082c4f100c6 0x4444834127874e 0x88c54e86b6852b 0x57a131c2630206)) (q (w 0xa7e5ac890b120e 0x23c20dcc1b90519 0x6641d042f380ae 0xcac27589828653) (w 0x946138554868b 0x21221a9c32b0da2 0xd4a1b6c83b087e 0x18221cdc1bf0ace)))) (q (q (q (w 0x15941b482d90b42 0xcac37e86d10aaa 0x159c1cd85fd00aa 0x11621cdc55f037e) (w 0x28f421a83a187f2 0x210c40d800710a2 0xb843d985de800f 0x1384304849705ca)) (q (w 0x142400388790b7a 0x21b43d288190ace 0x1bf409688931086 0xafa003c5fd00aa) (w 0x124c42884e7086a 0x17f442185bd09c2 0xc541cd800685cb 0x25141c683770636))) (q (q (w 0x17ba003c55f03ee 0xe1c43c85bb055e 0x32144288c49087e 0x20cc0628435142e) (w 0x17f44a28843000e 0x21b42b381f70a12 0x133a003c55f0736 0x96a1c3c8431872)) (q (w 0x15f44a2848b0636 0x15c00881f70abe 0x78401a838704b7 0x1a840fb81e500ae) (w 0x1f8a1c3c55f061a 0x7841b4824f153e 0x1fec0fb81e500ae 0x6fc4368007070e))))) (q (q (q (q (w 0x1e2af839b0ac2 0x104c2c7841d1915 0xccc10f83d7084e 0x73c0cc88d50912) (w 0x7dc0f080530022 0xb9443c43878abe 0x2cca172c1cf0382 0xbb21cdc1cf175a)) (q (w 0x10e42ee43f98ca2 0xe3c2de889315aa 0x130443c8527025a 0x5fc5d68833098a) (w 0x27dc209826b0736 0xddc1c6804905ca 0x25142bd81db062a 0x2402985b30afa))) (q (q (w 0x73c0fb81bf0ace 0x1e9440c885d000e 0x284194426b8abe 0x2cc09a40a18332) (w 0x2de40318b328167 0x15ec0e785210b1e 0x9ac0fb81e303ca 0x181a031c55f000e)) (q (w 0x16f405980510f5e 0x2ca420988790a4e 0x6440cd815f0ade 0x15ec1c980630422) (w 0xb34162857d128a 0x210c13581e503c6 0x206c00381f70ace 0x15c43f140638abe)))) (q (q (q (w 0x7943fd825b070e 0x157c0df80630bfa 0x18e003856103ee 0x2ce4bc82110add) (w 0x84640085710fd1 0x842135c41b0a41 0x2cc13585270306 0x16cc2bd825b070e)) (q (w 0x1c0e78561037e 0x60e2af81f703c2 0x8465df858f0a41 0x30a212dc0250fe1) (w 0x9c172c3b9028a 0x139a013c135016a 0x275409f432988c2 0x2a246378152870f))) (q (q (w 0xacc5fc4387870e 0x67c0f483870652 0xc3446e85fd004e 0x104c19586d10aae) (w 0x1484599853d0b1e 0x159c0e0810d160a 0x18c00381cf037e 0x13c02b80110012)) (q (w 0x76c16482c500a6 0x25141c6831b0afa 0x7dc2af81830af6 0xa8c0698c12804f) (w 0x9c4fb84130a12 0x60c2bd8007039e 0x2cca0f4c1f70abe 0xa0c5d681cf06b6)))))))) (q (q (q (q (q (q (w 0x27545ec42a3833e 0x288426282a5013a 0xa8a04ec9f70a72 0x14c02b81e9016e) (w 0x4418d82c9058a 0x9c4fb8413013a 0x7dc2bd8945062a 0x1c004818303b6)) (q (w 0x155a05bc55f039e 0x88c368808905ca 0xc3446e838f0656 0xa6c2fe804902fe) (w 0x4d405a827b007e 0x27dc209809d016e 0x15ec18a838d004e 0xb240ed857d128a))) (q (q (w 0x13c0298183058a 0x6fc2b3800900ae 0x1c2af81cf03ee 0x5742f1402780c6) (w 0x4fc10b80011666 0xacc1418099012e 0xb341628b790592 0x4142428b2a807f)) (q (w 0x67c0968893007e 0xb2405080b30636 0x163c5bc81610a4e 0x9ac29e84130622) (w 0x15ec00381cf03c6 0x157c01381e5128a 0x94424400783ee 0xfe12d87fa804f)))) (q (q (q (w 0x197449b89d509cd 0x2efc111858f06b2 0x13e2b3819911fa 0xf74501802500a1) (w 0x9e42be827b05e6 0x7940f08b7d0826 0x157c00384ad03ee 0x152a028c567037e)) (q (w 0xe342bd804f09e6 0x1443f88273128a 0x7942be827b05e6 0x7845be841304f2) (w 0xefc256855f03ee 0x524159404f800e 0x15437e860d126e 0x1fc43b682dd009e))) (q (q (w 0x9e413d82f300a2 0x7842b38b7d0826 0x7dc2af81e50afa 0x13e00384ad077e) (w 0x104c2a580f11689 0x7942848c61022e 0x157c2bd84ad03c2 0x88c495405183ee)) (q (w 0x18e3f888c500af 0x10d405e84310069 0x1aec2f1828d0872 0x13bc293817f1776) (w 0x18c286826b0422 0x1984368855509d2 0xbb419586710de2 0x20f442187d900aa))))) (q (q (q (q (w 0x7840df8567100e 0x7dc4a283770af6 0x14425683bf0abe 0x1f8a031c007009e) (w 0xfd40a74089804a 0xa241468245017a 0x19842dd84350112 0xefc17685df0bc6)) (q (w 0x5fc5dd851b0022 0x159c293858f174e 0x7942bd81e1037e 0x7dc4a2831b095a) (w 0x1c02780510abe 0xfa027c6f100c6 0x146111803f918a 0x159c338804f1652))) (q (q (w 0x15ec25683bf037e 0x15400381f70abe 0x19ec02b803e809f 0x6fc2b3804f05da) (w 0x7dc2af857b03c2 0x13e00384ad077e 0x159c027802710f1 0x1c1df855f037e)) (q (w 0xcbc27a8090804f 0xfc02a8670809f 0x15ec013856f0446 0x1c25683bf03ee) (w 0xfe2b381bf0abe 0xbb45df867b00a1 0x6fc2b3803f0346 0x104c02781e50012)))) (q (q (q (w 0xe3425681e107fa 0x7dc2bd8027128a 0x1e2af8007077e 0x2642b8a5b0ef9) (w 0xc32013c1470e51 0x3143f0403f8d42 0x1fcc5a880fe809f 0x1f941f387da80a3)) (q (w 0x18e4b587e480af 0x1ab2044c5870e3d 0xfc4f7409180aa 0x27605487d08133) (w 0x28629385390845 0x1e3205ac3d909b1 0x2442440b78ce2 0x3c6114820a8013))) (q (q (w 0x30c2ba84910ef9 0x4d611386ca822f 0x5760b881d10819 0x60e1ea840506dd) (w 0x1f6c21a81430111 0x7aa044c1af0526 0x30c0d941af880e 0x13020f0c93700e6)) (q (w 0x3fa0f4c3190a0e 0x21220f5c0c303e6 0x7ce063809904e2 0x73a0fbc2710eb5) (w 0x14140f4420b915e 0x84629d872a83d3 0x308c512827d069d 0x6ca12dc23b0472)))))) (q (q (q (w 0x215a0d9c93703d6 0xd9c35c41eb87d6 0x484482826b8966 0x4fc02ec05d01fa) (w 0xa4e2fd81ce84f7 0x2d20f0c14103c1 0xa6e2fe87970b7a 0xa8e03e82931665)) (q (w 0xb3c122825d0535 0xdc4099429b80ba 0x9745aa815f0d72 0x17414d82cf0002) (w 0x85c03d807d0bf6 0x1c9214dc199003a 0xb265d98133067a 0x29c172c0bd0519))) (q (q (w 0x2840d782c902be 0x188449984f70bde 0x5fc02e812d0656 0x9d42fe827f003a) (w 0x542050c2790502 0xfb449b849d0292 0x14d2053c12d1126 0xfb405389370292)) (q (w 0x7409688930b7a 0x17f42fd80a10002 0x2fbc14d82d104aa 0x6440cc821503d2) (w 0x1f403d80790546 0x143 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116995523670302840),(3,1941675),(4,856729468851422472749632340027),(6,8412526041763293757582),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,14362787926),(15,1116978477213294620),(16,1711431636585504828),(17,1035928528602734689),(18,59380809293866),(19,119857035821072),(20,1080966727188471920),(23,68915671629080378624761991),(26,14362820694),(27,9150620989089882620001),(28,463901001343385614),(29,118761685377159),(30,8892123369431062618246),(31,343),(32,1085496714558021798),(33,837755849937469489),(35,96217603424401),(36,1425454),(37,100953940049995807583232080),(39,69519949760647998655356982),(40,8265123232005696979002),(42,413),(43,1080987068085764150),(45,1121499123834839191),(46,70729060227873191630889047),(47,1103501769634365555),(48,9187460449436949430387),(49,8855256873742201479190),(57,131956428898385),(64,102265117949968),(68,14564114486),(70,481918149437308975),(71,2312442300355490579888528234397719),(72,353),(73,282280555386464868729455443995),(74,6863017558368448749683),(76,517963990832963606),(78,12483739702),(79,1121528813870080169),(80,69823362131477731656982643),(82,968354193495605302),(84,59),(85,8634085085595334041626),(86,48),(87,1062963870932803631),(88,65288783476244755810246792),(89,75264524655623515695079595),(90,522480784801194034),(91,27649335325),(92,4462655056206179551408873255616652),(93,296761785104262134830914751935056557793395),(95,483376),(96,7785381948),(97,6510313552),(98,517970588104065111),(103,873798944769106058),(110,1035946124077547667),(115,963870386017198219),(116,13355960682153648021546),(117,1080992568462647392),(118,5387097863744825712655),(119,1080983763846643793),(120,1360112928807854094),(123,9187564043223495450739),(125,9187564043226314383574),(127,6510313560),(129,193520556802136),(130,14429937839),(133,491568),(134,72846414748439485005226118),(139,74961665939322517894914128),(140,986406528176316550),(141,175937967849519),(142,8117553796212875042955),(143,4464630029828141572125),(147,193528073035868),(149,7158178969948368552070),(150,420),(151,50583642456090),(152,9187487455640946892896),(153,136904701403248),(154,3991996744684384869592982791661288652735299618),(155,1540279456911474758),(156,193520556769360),(157,8855446079355061403737),(158,58830449360938),(166,2621617),(167,1099002567986659442),(170,80273610948643),(173,75264524556531677361733805),(174,8486344547104082747565),(175,873790146729820294),(176,873792345753075846),(177,85771571142672),(178,124804368777350),(179,7785513020),(180,58829979648070),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,277330306866150144393750110242),(192,1558296054712582170),(193,517967839459205205),(195,75264524646595972656660652),(198,10846928735012546469894),(201,1121499123834757255),(206,12765664863547799822362),(207,136355885252723),(208,1035923583082487942),(209,1035927981128999046),(210,1035927981531652230),(211,1558296054712647754),(212,193520556802128),(216,846825948315481241548315213846),(217,594281949282553235157160230954),(218,1540278906820018198),(220,3691298838),(221,8892357563211104788655),(222,1540279456911474710),(224,75264524655623515695136942),(227,6510305360),(229,2170465435547780508135207559380998),(230,1558295504352788506),(231,15705333875),(233,132502896615563),(234,1666451723256750181),(239,129204361674891),(240,72544183262030420119781418),(241,1053937981860438154),(242,1053944578930204810),(243,1053944579064422538),(244,15504023766),(245,1117015867520909405),(247,1504261105521393678),(248,63140682836628136580608174587552268354),(249,74961444114485487694438425),(250,103915594293390),(251,1116976278189834264),(252,517946396431958042),(253,237499880882190),(254,1121528813870252205),(255,1085481872090595501),(257,777520040665260331767813251119),(260,183623811153990),(261,8375664078812863381619),(264,8264825971336050040848),(268,371),(277,616566985978867816384903127154),(279,7785363769252576936051),(283,842269349196734606),(287,9187564043226246914162),(291,183623408467982),(294,393245),(297,11289668611578937106450),(298,68915745429563624255717533),(300,968375087236817043),(301,75264524642111066874454191),(304,102816619585650),(305,433321934195562145398305284122),(306,837769598330101906),(307,56826413423925238221193362),(308,15052993577442152562713),(309,7018293122932747845498288541982746),(312,8121114712),(315,385065),(317,579412461202287761701955592279),(329,15235244147),(330,96217804750987),(332,37886791143605540932545076570524688534),(334,1121496924475826326),(335,7932888173449453944978),(343,9187505471138766872729),(345,136351858475160),(346,21475221521),(349,1925234),(350,3691397142),(351,8121122904),(352,183628039012422),(361,21475319861),(362,1855615545748684881),(370,170434436194342),(374,432),(375,517972787932479526),(380,1121523865061326963),(381,80273610948675),(389,416),(390,428),(402,1085495067303846033),(403,481941791085092944),(405,424),(409,8523413677836462268531),(410,9187564043225575850098),(412,68915671633582329186009230),(413,114860719424482289627127837),(415,117661167575174),(416,12323397936965328486480),(417,100953940049995807582715918),(418,517973337956999210),(419,616566985868164852638689968280),(422,1040433780785995891),(423,75264524642111064458494120),(424,74961665925842512922214550),(425,8486484121854327742506),(426,1121528813870252208),(427,136903225057395),(430,596756014607177867081553363110),(431,8597218666330316988586),(432,6510280784),(433,247615514018863101733507317766),(436,3959832618),(437,6510215197),(438,9150593986729276547159),(439,63779392733266),(441,129665780637790831972638742),(442,544999333096521745),(444,2332742054721878788405403396096014),(445,1121528812863619241),(446,1008927826593251472),(447,1035948325248360595),(448,1121528813870227632),(449,1630361895557636173),(450,3959816221),(452,7583785007),(453,8486322025257252274310),(456,463901001410535438),(458,9187564043226314358960),(459,1360113478899417105),(462,3288653839),(463,12987624804171660402780),(464,69521278381153046150840435),(465,74961665939322519102947388),(466,103371644061172647422779414),(469,1504255606821888014),(470,55497439296893703018447289698463531025),(472,569508639874179046496250413171),(476,12987624840456081375329),(477,1080966175620202557),(478,13577312604388663763017),(479,1794162),(480,102814740168732),(481,8121024600),(482,6510280733),(483,188030850195478),(484,981884780835176502),(485,7583793169),(487,385041),(489,2028466291749516060052333485178886),(491,6863013045421294633075),(493,132502963167313),(494,12483526717),(495,569508639874179046496250486899),(496,8486511163792654278743),(497,1121499123901980838),(502,66528171753532),(504,8634112177563386011744),(505,69521278376613707965841523),(507,75263934278735716830085235),(508,303),(509,96768432914478),(510,1121528812326477993),(512,96768431890447),(513,56630755123222),(516,896339319089546933522122850346),(517,1585333595798208599),(518,8486322025807343861928),(519,827016490278295077665666449422),(520,15054128486197920202818),(522,134704335847539),(523,1013429227600052344),(527,972895731307700371),(528,193520556793933),(530,1053928080953532491),(533,8523413693229625106547),(535,9187564043223428407462),(545,32438747373585),(554,16644522104),(556,1035946675981140168),(557,9187505488733838868674),(558,481918149437284378),(564,1044962122311319761),(565,1121523862913581171),(566,96217603448967),(568,74961702841849758124474568),(570,3547184),(572,981904029939548275),(573,381),(574,544998783004925981),(575,508963388580306958),(576,1121496924475957398),(577,436899746356011022),(580,1040455772025577647),(583,9187564043226314358957),(588,12987624852548561412188),(589,70730646958599258543751206),(596,1450044),(597,517964540790104090),(598,1532018),(599,1711429987989159965),(601,12765664862997775466522),(602,136905372786883),(603,5050914270840438401461761145094198),(605,6863013050369096867955),(606,117570471080877648846643206),(607,123616354638624696366809105),(608,1044962122311319752),(610,9187564043226314358984),(611,12987624806370683658327),(612,193522167455817),(613,1008885487811043375),(614,107212048482320),(615,12618090917005437362198),(616,1441275038544396384),(618,83572548313112),(619,1932092074401251350),(621,335),(622,8523229028602338467990),(623,60),(625,465522895143708307142464802077541291606022),(626,193520556793944),(630,29),(633,177),(638,16107552912),(639,85771571437656),(640,363),(641,1932092624492707862),(645,12322888965331752198158),(650,189),(657,127007620407462),(660,12987489696179685089360),(661,7969961814378060316720),(663,59487618127104029553023029330987278423),(664,127005338452103),(665,7158160957199126675594),(667,13282196226605859799080),(671,50031738830877),(672,1121523315976298665),(673,981870490338205784),(674,13355960685452451438683),(676,1121528812863561843),(678,9150666051479267508390),(680,8486466123397393989648),(689,224856839094306),(690,8634112156672665083962),(696,63225878470698),(697,1121522766153703619),(698,66526963753040),(700,614091105974070521880817033358),(704,8855256894083166822423),(705,62128917282875),(707,6510280721),(708,126454307012669),(714,123154966773807),(725,8265105198913141243964),(726,8892172917275381571719),(727,1523868),(728,1035946125889323158),(731,517972787597107282),(740,193521630584923),(747,136355885252788),(780,963869287847886934),(781,4243233078744013266991),(782,15089733908562725388294),(783,15089887040847405711394),(784,3449143),(787,3547451),(798,3285287),(799,9187564044322335940742),(804,1085468127255675049),(805,9150458859502760444038),(808,3547439),(811,14942313105852063088706),(813,8264979098123574673466),(815,67707889381477186628796509),(816,3547447),(823,80273610948709),(829,3547457),(830,118761685926023),(831,1666395090622799925),(832,1035908187906162790),(834,1080944184179867760),(835,702641815480746012),(836,15052993570294320398402),(841,3514703),(846,3449175),(848,3514711),(850,3383643),(852,3514715),(853,1116972981198831736),(855,3121505),(857,193521630584924),(860,1053922586415644778),(864,3449191),(865,3481959),(871,3416427),(872,3481963),(874,1711434386572542012),(884,3449203),(885,873798944500670602),(887,8892384607350803529900),(893,116010826260627),(901,833263249520951440),(906,111829881547431942942285874),(910,13208413748962376736809),(926,684627416971264024),(943,1558304301049856026),(960,1085496168627699915),(962,819735405792378934),(964,837749804301860922),(966,21475319837),(969,986407080079843475),(971,981864992377716826),(973,1008886590141939808),(981,58830046847058),(985,2454431560583041301546289728946210),(989,13087727702),(1047,21475172369),(1090,196819561537603),(1097,3449209),(1098,3088705),(1106,74962293200719306162569384),(1109,13651108582383788974135),(1111,1058448728514674830),(1112,11142297321521979711530),(1113,247617327739620402908436430882),(1114,8855419025868775497821),(1118,11142315338119512449038),(1119,1040455773099180175),(1120,118209782169742),(1122,21475319856),(1124,132506722082992),(1125,118211527385238),(1126,126457864577158),(1128,32989308600346),(1129,1121528814205984944),(1130,1044962122311065775),(1131,1121523864993988761),(1132,963850593868234838),(1134,3514721),(1136,3481935),(1140,594245071879327059109264850984),(1142,74961665921321318558793817),(1150,1040432131183337622),(1151,9150593984536427307062),(1154,102814740168794),(1156,102816082477195),(1158,8633913992795529773222),(1163,1085494517078286505),(1164,1040432130981970062),(1168,128653330300989),(1177,3481969),(1179,123159933321309),(1181,1878064273109434418),(1184,2621499),(1192,11142315338119445266446),(1196,1053944579265749130),(1198,100615448510550),(1200,824243403734728790),(1202,10335928343),(1203,8892393616199057277072),(1208,1121528813870096557),(1210,8486511180284925698087),(1212,1121528813870399654),(1221,1711429987989159996),(1223,1657386792460615728),(1225,1035907085978312785),(1226,118211594215559),(1228,127008760782983),(1233,136351858401432),(1244,8486326530506415587462),(1255,132502896590993),(1264,1842027227269890082),(1265,53332421525578),(1266,2621469),(1267,1630365194696540234),(1268,132505110650929),(1273,436897547735875654),(1274,50032745693198),(1275,1085494518957400233),(1276,103916131229846),(1298,1121530463808970968),(1302,123159598211216),(1303,981863890114265169),(1305,614085967264501865862003212471),(1306,1121528814205984976),(1307,1026919682631098536),(1308,6420160574466575908998),(1310,6510305368),(1327,1558304301117038618),(1330,544998782937727005),(1333,648596970684858415),(1335,7158129430352400441490),(1336,1035926881885814886),(1337,9150404798711757217846),(1349,972895730301067417),(1353,981863890114289680),(1357,13318999609771288756258),(1359,968374536943911051),(1361,15052993577442286829634),(1364,3547195),(1368,1121523315238314134),(1370,931039112868096016611281748041),(1377,842273746773524627),(1378,968376736504135827),(1380,131951865233469),(1383,2621493),(1386,14905419600110645796898),(1389,72846045714490915384860847),(1391,1085463729074946190),(1392,8633913992245169733770),(1394,1085463728604979342),(1395,1044962122311000233),(1401,873796744135131270),(1404,1035946125889290374),(1407,1040432681274695830),(1408,7158124910807975280774),(1410,8523413684433464967302),(1411,1504258906229702670),(1417,123155772080189),(1419,96768768532615),(1421,9187577545776375971992),(1426,102816149790859),(1428,1085496168627437740),(1429,102814606057614),(1431,873797845257437327),(1433,1040455773099180166),(1443,9150593952648576835612),(1447,72846340947976033335263408),(1450,96217066496016),(1453,968374534997622918),(1456,968374534997680271),(1459,118210855911559),(1460,119857237205085),(1461,1116971880478941265),(1464,56826413423925238221193367),(1471,1116995522328051832),(1477,7158165463545855164550),(1478,1008923974476701785),(1479,1117015867252736089),(1480,1121528814071316649),(1481,1612345848116207654),(1482,131955691233424),(1490,8634085116382599127127),(1493,128104850071694),(1500,108203104088588605979025455),(1502,702640713217220636),(1507,16175112368),(1516,1121523862846480534),(1519,1116991675178483832),(1521,846818694760842776950768074774),(1525,124806650757288),(1527,1026919682631073959),(1533,1116992770998689846),(1544,1040432681274720431),(1546,1612345298024849446),(1548,1040449723772100783),(1552,1053941280395296874),(1553,1121528813870317752),(1554,828762948898177171),(1556,1008926170479853643),(1557,14942313113000029519938),(1559,6863017558368784269427),(1561,282280555275775397087943393307),(1565,15571148995),(1566,127006680727726),(1571,539769061058762446553242501160),(1578,9150639005135377129515),(1579,8855491099955487432747),(1580,101167352037529),(1582,9150422813660022513722),(1584,1085468127255666827),(1603,1116971880478531599),(1604,7158178974346951868550),(1605,74962256293718160435437736),(1607,8486466127797655748697),(1613,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4425482c50439 0x5fc0dc8784814f 0x177c14687e882a3 0x149c09688930c42) (w 0x16ec0cf83170982 0x97404b82b30506 0x9ec05e81511656 0x5fc2fd81cf003a)) (q (w 0x131c3ed40978336 0x15431086ad051e 0x5240a38245025a 0x39c16780bd0282) (w 0x25c0ed8909024a 0x87a04bc01d02fe 0x23b204bc09709e6 0xb9c1388773028a))) (q (q (w 0x2b9a0a8cbdf001a 0x137c04b81511756 0x28405385fb039e 0x4fc09481b2812f) (w 0xc40a381430296 0x2ccc29281bf0486 0x1504110821f12f2 0x242413d4031839e)) (q (w 0x18143d540a78336 0xa343ec4151804a 0x24840a28ba48323 0x6441ec809902a2) (w 0x5fc00e812d0c42 0x51c0f04099817a 0x308a0a8c0990292 0x2640a882ad01ea)))) (q (q (q (w 0x26600e80a70bfa 0x91412e828f0f09 0x17404c81bf059e 0x66c0bf812d0c42) (w 0x17600e80a7017a 0x51c07a8c230485 0x26659280e7055a 0x3d626280fb0a91)) (q (w 0x26426f82d100b9 0x15040068031014e 0x17ec0f4801d039e 0x10aa006c0a1012e) (w 0x28400681990416 0x11ec4c5400d8092 0x1762b483448063 0xf6453884eb0b6d))) (q (q (w 0x5ec0bc8619107e 0x2660f484ad02ea 0x26604c85fb10bd 0xc74435841705f1) (w 0xb9c1f68507063e 0x2640a28773093a 0x1cb204cc4ad107e 0x28616c814b0796)) (q (w 0x28443184a9178d 0x264050c7f705b2 0x2f1a04cc0a10bfa 0xc7418c859315b6) (w 0x28604c85090a0e 0x164c5e380870481 0x5e40ba85090a0e 0x39425d40878142))))) (q (q (q (q (w 0x264359884c8143 0x158c1de8aa2814f 0x203c3ce84fb0ad2 0x218c1198099109a) (w 0x17e442f40e5810e 0x2314249883f01ca 0x1fdc04c884d0b06 0x19c436b808710c6)) (q (w 0x5e40ba8a7100aa 0xe2402440e582f6 0x5463fb808710c6 0x5fc17686610511) (w 0x1f7c28285070a42 0x54446a87df049e 0x3943fb85070a0a 0x124c1df883e81cb))) (q (q (w 0x218c04c884d0062 0x3943fb82d9010e 0xc415d885e8063 0xaac46b403181ca) (w 0x15435680a681cb 0x20fa043c08710c6 0x26442684930bfa 0xc32018c0870062)) (q (w 0x2a4c0d4408789ae 0x2440040998e56 0x7cc1e487da8013 0xc419040a783ee) (w 0x5e018801682a3 0x116a009c0310025 0xc45a741758062 0xbe018802e82f3)))) (q (q (q (w 0xce20bdc031146d 0xc415741918062 0x67e01882548337 0xd720d7c03117dd) (w 0xc40dd41b38062 0x6ee018834e8373 0xa620f0c0310af1 0xc412d41e98062)) (q (w 0xa9401783e28063 0x14044f3402f82ee 0xc0c2de836e83e7 0xb0410e41f78602) (w 0xc3409e8693037e 0x13cc18182ff05fa 0x91c10280ac8417 0xbf4186813d0d26))) (q (q (w 0x82c024830305fe 0xc0418188aa827b 0x4f415d8818840b 0x82c10c82048417) (w 0x8142fd87ea840b 0x1c8a09ec13d1032 0x5143b342058296 0xc0417f81cd020e)) (q (w 0xbf401f81368433 0x136c123403f8602 0x1ee4114852a826f 0x201c1f782fb153e) (w 0x10d4216803b0926 0x1c8c1da848313e6 0xbf446080650286 0x4f43e980e305fe)))))) (q (q (q (q (q (w 0xcc23c84308077 0x43c1eb82fb132a 0x82c08a81130222 0xec09e87d301c6) (w 0xec01f88028077 0x87649d830a807f 0x1d14069829d048a 0xfc21f8441104a)) (q (w 0x4f43e983010606 0x202c105803b1006 0xc04181821c8077 0x13b43b3403f8416) (w 0xbf409b403b8076 0x1ac102421d85fe 0x8163dc803b043a 0x7de41281f70415))) (q (q (w 0x73c4bc81f31039 0x82c18182ff1032 0x4f43e982050332 0x19c4352821883e7) (w 0x17e4403803b05ea 0x1fac0fb82d903e6 0x2f422f83c683e7 0x5fc29382a10bd6)) (q (w 0x16ec3608519110a 0xdbc09686a1048a 0x7cc40a830d007e 0x82c180830305fa) (w 0x4f43e981f70076 0x22140d5818c8077 0xc18182fd0a32 0xe1028201027a)))) (q (q (q (w 0x66460882a50321 0x194c31e8003102a 0x1b04123825300ca 0x4b4349824504de) (w 0xbf4186803f06de 0xc04002830305fe 0x814105813d0fa6 0xe01d82b903ee)) (q (w 0x16017819302f5 0x4fa017c2930959 0x50c51c403b80ea 0x36408780110016) (w 0x894136861e807f 0x9a415e84df04ee 0x2ad203ac003015a 0xaac62c413d8a5a))) (q (q (w 0x6460828048831b 0x64e0d384d30411 0x1a8a0d5c141098d 0x115c12381cd097a) (w 0x20c20e6c00306c6 0x110409c41f387c2 0x8166128c2e83ef 0x26e2104c3bb09bd)) (q (w 0x1cc1b5420b8402 0x5240a3877910a6 0x4ec08142198282 0x12dc645421d90a6) (w 0xccc1b48c570092 0x1e4c28685f9039e 0x9141df828506fe 0x4400c8af30ffa))))) (q (q (q (q (w 0x1cc0d442338016 0xbbc14381b48483 0x94e1fc88bc836b 0xdfc47e803f0411) (w 0x8ce06c85fd0466 0x129411283af11d1 0x8741c281f70942 0x9dc0a5877910a6)) (q (w 0x2c024807f007e 0x48c09f86ad0022 0x15433882d301b2 0x8643ab85fd0ffa) (w 0x82210ec233106a 0x1cc0fb42098bfa 0x11c104814510a6 0x3641198835043a))) (q (q (w 0x1d5c02a86ad0246 0x10d41a040478432 0x2f42c08587106a 0x18c399885300e6) (w 0xc343498143028a 0x864023878d0ef2 0x1ff409180550ce2 0x902023c3bf0bfa)) (q (w 0x51c0a08853116a 0x18e04880470292 0x154338878d0ef1 0xb4c25f82688247) (w 0x1ccc42980ad105e 0x1543388143028a 0x18c3ab88610f52 0x48c0018047108a)))) (q (q (q (w 0x2de02a80b68247 0xea416f82e311d1 0x9dc26f844b08a2 0x1de445a80ff0186) (w 0x44005807f0286 0x4fc02380630eae 0x41402480db0242 0x1fe42981230ffa)) (q (w 0x214c0238a3d1089 0x11e031807f0276 0x11c0a28ac909bd 0x18e00181ca808f) (w 0x195a03fc0030c39 0xc34441238006 0x72e00187b28277 0x7c2104c0031855))) (q (q (w 0xc20841f18006 0x87600183788433 0x22ca119c00304d1 0x4340d240038006) (w 0x25e0828096821b 0x68a0d2c229017d 0x129c06041a382e2 0x9064ba849a8183)) (q (w 0x6e00d822905ed 0x10ba12ac229072d 0x168c281425b8332 0x31c15f82bd061a) (w 0x17842d1828a84d3 0x1de03b8ae484db 0x175c09985690049 0x1e5c0bb8265029e))))))) (q (q (q (q (q (q (w 0xaec1df81e50d72 0xc4c1848165037e 0x2594147402582c2 0x7e409680fd0c42) (w 0x5fc3c4824f037e 0x5841828525042e 0x5941428b0502ca 0x16aa0a7c161060a)) (q (w 0x47c3438141028a 0xe2409988270b7a 0xb643dd841907b2 0x1240f385f90f2e) (w 0x5940a787d50912 0x47e3c48161060a 0x9424482bb03cd 0x5841828165023e))) (q (q (w 0x1c942208586804b 0x5140a1873d0f36 0xb9c00d411f8282 0x197c3d5401b8296) (w 0xf6408f86870036 0x15433885fd0f2e 0xc1424480490f76 0x12b40ec86b902ca)) (q (w 0x9200dc161004a 0xc1424481e30bf6 0x6e00d816102ca 0x14940e881b7035d) (w 0x47e1828b051876 0x5dc10081050019 0x594256811f160a 0x6c0128161060a)))) (q (q (q (w 0x1ae407487968037 0x133a012c5fb0bfa 0x47e3dd83b1017a 0x1a0408f85710f09) (w 0x79c2fc87970f12 0xcac35086d1004a 0x1a040b081bf061a 0x12b40f340258036)) (q (w 0xd8a012c0250576 0x68c570411f886e 0x2aa43c4414f83ca 0x1a1a0d1c4ad05da) (w 0x6de3c4853f028a 0x1e6c0c98399038d 0x3141ec8687028a 0x2d6c46c853f065a))) (q (q (w 0x64e18686a90d26 0x50403f82330e79 0x1e6c4b2828f0316 0x4240838687028a) (w 0x7e412780fd008a 0x7743c481930f0a 0x1b4431080e91036 0x6fc0d1832b025a)) (q (w 0x6c340866f02aa 0x584012879700ca 0x5fc60a87ba808b 0x2b840a786c309d6) (w 0xefc2fc832b0d72 0x1142fe80650d02 0x1160b0801b004a 0x45446882dd0d0d))))) (q (q (q (q (w 0x2c1c46c410981fa 0x209c2cb8573074e 0x1a1c02e847d103e 0x123425886b912b2) (w 0x122c1df80070bf2 0x6fc18686930212 0x17f43c480450d02 0x58400d83070612)) (q (w 0x259c0a184c282ab 0x174084881f0916 0x1c2fc86b912b2 0xc4418981bf077e) (w 0xc242fe87890d02 0x5540b0801b060e 0x4de19681368213 0xd9c09b810511b1))) (q (q (w 0x1ae4022801b0d02 0x4243cb80250bf6 0xd9c15d881a820b 0x1e5c02287bb026e) (w 0x6c34081610212 0xd9c1d58b5482ab 0x55415d86b9029e 0x4141868693008a)) (q (w 0x6c01281090f2e 0x50c1da8724804b 0x93c05288d9160e 0x9429f868706d2) (w 0x4143c4830d0d26 0x11400d8681037e 0x6e0b081090f2e 0x6c4068105036d)))) (q (q (q (w 0x6fc0b081090f2e 0x9635781a88037 0x1161c081751449 0x12d429c80f7030d) (w 0xe040ba8c2281ef 0x9f40224105896a 0x2bfa082c105096a 0x7c3bc410989ba)) (q (w 0x53e19b8150803f 0x55642882530fe5 0x58621884790865 0x4ea0c3c9cf0091) (w 0x8f4024418b8c3e 0xfbc06d842c8327 0xd841ed83c28347 0x76611c8048836f))) (q (q (w 0x1220e8c1d10091 0x13c3ec41dd8b5a 0xafc30184de809f 0x9b40de41e581fe) (w 0x79e44986210d3a 0x7e61d3822306a9 0x4b4063869d0749 0x2b7c024404f809e)) (q (w 0x94e1fe8048847b 0x572132c0c5145d 0xf642db415d8472 0x5640ab820e8473) (w 0x15e47f805682af 0x56606183990301 0x149c46288950bb9 0x16f42cb85930446)))))) (q (q (q (q (q (w 0x23144f485dc841f 0x1c1c381867b1126 0xb6410785670c12 0x128c0d4420f8b7a) (w 0x129c1f6426d8752 0x122137c76507ba 0x102c24c42758912 0x9e6214822e84ef)) (q (w 0x132409d84490431 0x8145c5413b84da 0x78402442058332 0x2ae055883a83c3) (w 0x86641d8c290965 0x2be401b80a307e5 0x9b61ce85188147 0x28f4224844f03e1))) (q (q (w 0x15437e8493038e 0x7142b6855483e3 0x59e2b38166838b 0xc34354849502b1) (w 0x1f643af87e282b3 0x21cc267884884f7 0x308c018870a84fb 0x11a424780fb06aa)) (q (w 0x71c3f840fb8a72 0x966152825884ff 0x10b2140c0070b2d 0xe040228175082a) (w 0xa0e2318548808b 0x234a04ac2a90129 0xc416c85bb02ce 0x3ba0b3c089144a)))) (q (q (q (w 0x53a077c13909ca 0x4e6216843107ca 0x23612582db0119 0x3ba0a7c5bd03e1) (w 0x3be13b81eb087e 0xf12028cc5d00a1 0x161a0f8c76518ba 0x161a125c72118ba)) (q (w 0xe7a13bc719168e 0x9a213bc277094e 0xeb439b4269888e 0xa2e07e84aa850f) (w 0xa3e400833b1091 0x1220c7c18f0091 0x1f40244197832e 0x86e10d804880fb))) (q (q (w 0x12210fc21f0091 0x8040f1423b8476 0x886110804883c7 0x1220edc1db0091) (w 0x1ec02441998332 0x1e603c804880f7 0x12210bc2170091 0x84c0244215842a)) (q (w 0x68610081a08427 0x1220fac1f50091 0x245c02441df83be 0xa6610083b08527) (w 0x2c1214dcb010091 0x8041ef429d8402 0xab653780488547 0x122157c8af0091))))) (q (q (q (q (w 0x80431f42b396aa 0xb0658b80488573 0x122162cb2f0091 0x246402442c9964a) (w 0xb6e46a804885a7 0x12216ecc190091 0x19240244237846e 0x33e067804885bf)) (q (w 0x122171cc610091 0x8040e042f39212 0xbde1af80488383 0x12206ec20101b9) (w 0x67c02441d383a6 0xbee47e8048833f 0x122014c0290091 0x6cc02442fd881a))) (q (q (w 0xbfe23680488367 0x122086c2010219 0x80427e41b98372 0xc0e21580488603) (w 0x122183cae50091 0x402443118716 0x10602080488003 0x122095c12b0091)) (q (w 0x98c024429f853e 0xc6018804884c7 0x1220aec15d0091 0x14c402440b38166) (w 0x4c60988048862b 0x12204bc0970091 0x24340244295852a 0xfe100803e862f)))) (q (q (q (w 0x12212dc25b0091 0x424024407780ee 0x8061008c3c8213 0x12204ac0950091) (w 0x2840244205840a 0x1260b380488143 0x42a0b3c49514bd 0x8c4040431985a2)) (q (w 0x1ab41ee813b0ac6 0x1fd4056805509be 0x1fca040c0a90f0e 0x1154040831b8152) (w 0xc760a283dc8103 0x206040831f89be 0x279405680430ec9 0x16ba021c0550ce2))) (q (q (w 0xed439083218286 0x154338894104fe 0xcbe4a087f28653 0x15433885f90652) (w 0x31741ba4329863e 0x1fcc0a187210282 0x3043b243339002 0x20042de833307ba)) (q (w 0x2312060c0a90fe6 0x19ec33086270406 0x51c073420385b2 0x10d401883548667) (w 0x1fc413f8a3d074e 0x9fe0a189368063 0xcde436847f0e61 0x10e05480430ff9)))))))) (q (q (q (q (q (q (q (w 0x22c219cca9b0a6d 0x2b2112c1c3044a 0xd0a0fcc36103f2 0x49c2cb433b874e) (w 0x6fc1a285670c0a 0x2b41118b9105fa 0x154356867105ea 0xa143fd87f30ff2)) (q (w 0x49e02180c10652 0x88c0df8b9105f9 0x49c12780bf06d2 0x3041948043050a) (w 0x2b41708134824f 0x1b0402a867105ea 0x1fe40c48225025a 0x1e1c3fa87fb0aca))) (q (q (w 0xbb432880430afe 0x176409382030652 0xbd2060c2ed0182 0xc7c0604127863a) (w 0x4d60ec815a8183 0x317432d8603057d 0x200417a83dd0282 0x56e3f980550ce2)) (q (w 0x80e129828105f9 0x1fc40e383a709e6 0xa143f9815b077e 0x19c409380430182) (w 0x89c047412780aa 0x2b4144828d05c2 0x198402a867105ea 0x49c0c4822505da)))) (q (q (q (w 0x1e1c3fa87fb0ff2 0xca417686510182 0x4e4234408f8152 0x88c05e83550702) (w 0x7e4056828d086a 0x198429c857f0266 0x73c4bc817f05da 0x20404780430652)) (q (w 0x20402187f30062 0xa018c0a9011e 0x159c303843d105e 0x234c2dd801d0e42) (w 0x88c51283350456 0x7e426f80ad086a 0x2040478043050a 0xca402a86fd0ce2))) (q (q (w 0xe3f987f50f0e 0xa018c0a90062 0x10c01881c1039e 0xca40408285011e) (w 0x3cc02240038152 0x5e422f8105068e 0x15fc099839501ee 0xa140e784f30a72)) (q (w 0xca404780030102 0x13cc59440318086 0x14e41948031047e 0xc021808f0102) (w 0x5940af89788007 0x5d420f81508063 0x2dc3be40818506 0x3062658154811f))))) (q (q (q (q (w 0x3c662a80f10e6d 0xc2079c22908e9 0x37c1eb4031896a 0x27207bc00b032e) (w 0x46414f409d8006 0x6641f980e306fe 0x41605080e307ae 0x41208cc47503f5)) (q (w 0x323c1d2412786fe 0x4ce0d8832d04fa 0x1c6209cc4cf0f2d 0xcc1eb41518f1a) (w 0x38c06e816107e6 0x1b541048ad482ab 0x56e05f8acf05b2 0x2faa0b2cb930ff1))) (q (q (w 0x66404a81cf0082 0x1f420bac2db04b6 0x5d402180030092 0x6da024c0430a72) (w 0x1f6c3f4874108a6 0x7820bac0430006 0x1e40c98043000e 0x64c0ba8043030e)) (q (w 0x53a003c043028e 0x121c13d87d90a9e 0xd0421680fd07a2 0x15d41b0803514e6) (w 0xc341da88e10d52 0x1fa4044871f0656 0x15fc00187dd0fb6 0x131c26840898086)))) (q (q (q (w 0x5d602a86710d5a 0x2240938141006a 0x64e011879a82f3 0xd4050c0a10145) (w 0x5041ee81750746 0x28e04480d302f2 0x19c435683b9065d 0x28c2fc805502eb)) (q (w 0xed42ba40a3800e 0x220bcc8790e62 0xdb43d88873050e 0x7540bc843f087a) (w 0x23842a180a1006a 0x1ba418686a90656 0x83c5b54009825a 0x2e3c1258361074e))) (q (q (w 0x1ab402184c70282 0x224093803500aa 0x60c0e585128143 0xcb436a81c50706) (w 0xfc442882d9159e 0x1fcc3cc8857109e 0x22409380350142 0x1b0c02a86fd0ce2)) (q (w 0xe8a050c32b0da2 0x34c0a083dd0012 0x28c02a80a102ea 0x56a003c0070112) (w 0x19c435686fd0992 0x1f6c3f4800980aa 0xc3e887830fba 0x2864a088008113)))))) (q (q (q (q (q (w 0x1dda051c2a3027d 0x3f422e87fb0f1a 0x50c01d83dd03e2 0x154338802301be) (w 0x15433881470142 0x2b541ff81228143 0xb6430585a7027a 0xd9404685bd017e)) (q (w 0xfc442881c90ab2 0x212c3cc8857109e 0x15437e86f10fe6 0x1ba419586d10d86) (w 0xf3c390408d825a 0x1cc422187768247 0x72412a8150827b 0x194402a8671027a))) (q (q (w 0x321c078413d85da 0x9bc0a0824a81e3 0x4f408a80a282b7 0x8c00580df02b6) (w 0x194404680a101e2 0x1c04485f905da 0x23613f840a8047 0x23414781430ef9)) (q (w 0x189c02a86fd006a 0x2374354815505da 0x5d2046c089061a 0x2240aa80350356) (w 0x23418688dd00aa 0x9944c940898636 0x1c0118088811b 0x1d8c05b87d0800f)))) (q (q (q (w 0x1e418381430332 0x62a011c0430006 0x128c567849f089e 0x30c33d8231045a) (w 0xed417680bf06c2 0x1f743ed87e90e3e 0x22600187d10f06 0x68c050c0f9056d)) (q (w 0x38c08282dd0212 0x17e40e789f70606 0x10c00380230112 0x125408382628047) (w 0x1d043b1845305ae 0x1f443ed87e90fb2 0x51c0a183070332 0x226021800300f2))) (q (q (w 0xb6424980250041 0x1c7c3ec83b517f6 0x8600187d10fb6 0x28b42918351067d) (w 0xa9c4fb855d0b36 0x6e416f82930a7a 0x42417d822f002e 0x77c102864b01b2)) (q (w 0x6641a680430082 0x10b408480a0804b 0xc0c07182dd04f2 0x940e789f70a4a) (w 0x8c04480210332 0x24003c043000e 0x1f443c187dd0fb6 0x1c7a004c0030fd2))))) (q (q (q (q (w 0xe00187d1034a 0x1cc2010c1410b5d 0x5fc23a89510452 0x38c46083d700ca) (w 0x2e3c0f240238ca2 0x45401f85f90046 0xbb4356802104ee 0xe001815b00aa)) (q (w 0xc40081a50e6d 0x1caa001c0070642 0xc010c7f3034a 0x142001c0070642) (w 0x2dc5a34023828e 0x9416a8360804b 0x8c02a8043028e 0x8c04780030286))) (q (q (w 0xe8a011c0030286 0x8c3f9876f05ae 0x5d2011c0030286 0xc02a80230282) (w 0x8a41da81188083 0x2a2c0a8832300d6 0x19c421f8025006a 0x150c091843500aa)) (q (w 0x1c0208123011e 0x8401180090006 0xe18f80070046 0x1d4a003c15f07ad) (w 0x1c82004c7170a16 0x2422085871282 0x4fc03280070262 0x19c407b8049019e)))) (q (q (q (w 0xc02a832b11c2 0xcb4275826c8043 0x1d4c3aa8009017e 0x8e01a874d0e86) (w 0x88c0bf80bf02c9 0x1e041fd82210a4e 0x12341e8811d00b2 0x7dc07f81bd074e)) (q (w 0x15435680430882 0xc34350832b0d86 0x9614a80bd00f6 0x88c28c817f062d) (w 0x213c1f880bf065a 0x74c01180250fe6 0xcac47086c30042 0x17e408a8127006a))) (q (q (w 0x51404e81410092 0x860a180030086 0xf3421885e91191 0x85409a88cd1196) (w 0xfa4117801712c2 0x2be412c810f0df6 0x10640718105052a 0x27407b80950092)) (q (w 0x50c0018043028a 0x110404681f68047 0x43c09f80650012 0x50c06780070262) (w 0xd404e80f70282 0xcac47080550d5a 0xc0a280490042 0x133c3a940078046))))))) (q (q (q (q (q (q (w 0xdcc18640258e96 0x1104267883a8083 0x2f4012804103e6 0xc343508007052a) (w 0x5040108023006a 0x1e00181450092 0x25c4516837d0171 0x2f6402681bb03fa)) (q (w 0x14e45588195027e 0x2d6c14c83d70222 0xfc021814301c6 0x8e10885508043) (w 0x1ac1da81f70011 0x15435681430046 0x8e01a832b11c2 0x20ec03585f90181))) (q (q (w 0x100c26781430422 0x2f43508023109e 0xd401f8299061a 0x11bc17c40238042) (w 0x156c51a8357145a 0x14e40a180fb039e 0x5140a080210046 0x1c04e80030086)) (q (w 0x84406287288007 0x8e07980218e5e 0x4540aa82ed006a 0x50c151813f0282) (w 0xfc001834d01be 0x16bc0a28007013a 0x30ca003c3bf0007 0x114422584410752)))) (q (q (q (w 0x71c4f186a90302 0xd9c3a18493147a 0x1fc40a087fb061a 0x1c15d87f50fe6) (w 0xe2d780a90006 0x1e0e982e30025 0x1fb2001c31f0005 0x17f4001c0030152)) (q (w 0xfe12b8002806b 0xa021c25d0005 0x17ec001404985d2 0x1461658002809b) (w 0xa02cc1290005 0xb1c001406b824a 0x23608980028113 0xa047c2cd0005))) (q (q (w 0xb3c00140958242 0x2862568002813b 0xa051c2610005 0x76c00140a983a2) (w 0x2e612f8002816f 0xa05fc2c30005 0xbac00140c183ae 0x3c64828002819f)) (q (w 0xa079cac30005 0x2dc400140f79656 0x416133800281f3 0xa083c2af0005) (w 0x8dc00141098592 0x44664d8002821f 0xa089c2f30005 0xf04001411596fe))))) (q (q (q (q (w 0x47656280028233 0xa04fc09f0005 0xa40014121833e 0x48e1f180028053) (w 0xa02dc05b0005 0x7a400141258366 0x4a60ee8002824f 0xa000c0010005)) (q (w 0x574001412b8256 0x4d60c880028263 0xa04bc0970005 0x3224001400d801a) (w 0x160028002827b 0x1c7a001c02f0005 0x48a017c7e50796 0x1aaa0a8c2a9031e))) (q (q (w 0xbdc59441558326 0x1c744f0415b8262 0x210c17a84eb0276 0x21243ca883d1082) (w 0x1ab4176867b0fb2 0x4ee19586c300aa 0x48a0aec1791065 0x2a410b817b054a)) (q (w 0x14095415182a2 0x53c43c40058152 0x53c1b389e2829f 0x15fc09dc13b07b2) (w 0x154356801d01de 0x13409686e903aa 0xf640da414f826a 0x20ec428832d0e2a)))) (q (q (q (w 0x1ba40a787db109e 0x13400e812d0d3a 0x53e0508135006a 0x4fa0b2cb8f01fd) (w 0xdc0bac0df00fa 0x20a40b3876a82f3 0x8ec09341679066 0x1dc110821f02a6)) (q (w 0x45c1d980290252 0x41c18686a902ce 0x55406f807d032e 0x3f4046806b012a) (w 0xdba03bc13502f2 0xf6406285130bb6 0xcac05084eb0d86 0x213c196883b10a2))) (q (q (w 0x215c02681079056 0x53c09a803500ee 0x13e220804e80ef 0x66c0bd803d0161) (w 0x93201ec12b0426 0x94c01e815b0446 0xe9c0398bbd0262 0x13fc49b84350186)) (q (w 0x19403c80090282 0xc343498077027e 0x7401a804d009e 0x4e43404009826a) (w 0x4ac188807b007b 0x2405e8025019a 0xc34350801d009e 0x260508035026a)))))) (q (q (q (q (q (w 0x284058c04f0049 0x1f417f813f017a 0x7418680090d42 0x672004c035026a) (w 0x23407e80f10cbe 0x2c2066c09500d6 0x1d2a08bc0bd01a2 0x12ac013c3b5004e)) (q (w 0x7402789370186 0x2404680fd006a 0x732004c0a1026a 0x31c064834b0306) (w 0x1eac34986a90196 0xc341f8808702d2 0x1341ec80c510a2 0x20ec3cc884b0fb6))) (q (q (w 0x24050884f065a 0x7403b85d9006a 0x1bac09f4009826a 0x272043c0b702a2) (w 0x21c09e80c98a2a 0x4a618c809c824f 0x44c084805b0446 0x4240ba81268213)) (q (w 0x21e03b8009010e 0xfec03e80cd11b1 0xc3405686a90446 0x28404a806b026a) (w 0xd40438095000a 0x210a004c0770012 0x176422884100ba 0x19ec0a289e5003d)))) (q (q (q (w 0x1ae203bc00905da 0x12c09f40878a5e 0x12e1868693017a 0xe9c11186ef09cd) (w 0x524099804b015a 0xc343508131003a 0x56a025c135009a 0x23e026808f09e6)) (q (w 0x2f409f82710001 0x23c02584350082 0xd400e800900ee 0x11fc342404b826a) (w 0x19403e82b30d02 0x160406384d480ef 0x12e02580a0811f 0x31e09a80e70225))) (q (q (w 0x4fc14d814d0581 0x33606382ed0cf6 0x740a480c700ee 0x162203bc1350012) (w 0x6fc02e84df099e 0x51409f8311017a 0x4d400e830d0d42 0x16242a2840e80bb)) (q (w 0x19419b814509be 0x1dc005804700ba 0x1b4418686930296 0x7402680350656) (w 0x1760508009026a 0x1de09582f10209 0x31e00481490199 0x31c03e82c500ed))))) (q (q (q (q (w 0x1740988009028a 0x7b42b58c4680ef 0x3a41a98249030a 0x162415e828d015a) (w 0x111421d84df1242 0x6fc02080250812 0x7409f8311017a 0xbb4330830d0d42)) (q (w 0x9609a832b0da2 0x88c10980430251 0x4c41298203002e 0x2c01280650676) (w 0x2840a2814900ee 0xd4186869300ba 0x13402581350012 0x12ac21284b28013))) (q (q (w 0x5c4f2876c802f 0xbb433d830d0d52 0x16404680fd003a 0x28409a804d0012) (w 0x48406782428013 0x1060cb815e804b 0xb4408582231149 0x4fc10b80f28087)) (q (w 0x5d405b86eb0256 0x176064804b8012 0x44c03d82970441 0x5d4025805d027a) (w 0x224299405d8012 0x1de03580950082 0xa82044c00900ba 0x21c46c40b781be)))) (q (q (q (w 0x21e04a806b022a 0x21c03ec07d0441 0x4d4026832b0d86 0x2dc32540298052) (w 0x10404480290146 0x2402e806b012a 0x134021809c8053 0x24014804b05be)) (q (w 0xfc003813c8087 0xa400481750086 0xfe0048077000f 0x2dc078826b11b1) (w 0xc34354803f024a 0x1ac04a804d0082 0xa4050800701fa 0x2572003c1350012))) (q (q (w 0xa605e80df007a 0xa4150807d0279 0x14020830d0d42 0x28402e806b012a) (w 0x160048007006a 0x1e0678049035d 0x1f6438f823514c9 0xf60ec81fe8013)) (q (w 0x41416884a90241 0x3e404d82ac807f 0x7641ab84c5008a 0x27c0dd81fd12e2) (w 0x13405081cf0166 0x25c0504041800a 0x11600280a90087 0x79a024c1770085))))))))) (q (q (q (q (q (q (q (w 0x504096808f171a 0x51409f80570002 0x740a1802501f2 0xe8a012c171026a) (w 0x2374077804b9626 0x9400e8035061a 0x2202bc135001a 0x11c09f80010512)) (q (w 0x27408280f9048a 0x15340bf84df05a2 0x73c01a812d0c42 0x5c402b814b009a) (w 0x4d40068025003e 0x1240508005008a 0xc540b64009800a 0x25403580050152))) (q (q (w 0x140048043003f 0x162c29480ea8013 0x11c04c82350282 0x23740a1803f00e6) (w 0x7402a86d7061a 0x43a012c035026a 0x12bc3b7403f80f2 0x24dc061885110a6)) (q (w 0x1bf401a802500e6 0x119c1fb402580aa 0xb9405d4043972a 0x5b40a482b10086) (w 0x2fc0fa802f00f6 0x2ccc0bf803505a2 0x5140968621039e 0x2418a804d004a)))) (q (q (q (w 0x5c4054801f007e 0x1409a800d02ee 0x8d4144871e8013 0x4141228047015a) (w 0x5fc3108009013a 0x1340e78b33025a 0x5dc054801f062a 0x1409a800d007e)) (q (w 0xa243ec40098142 0x145404e8245016a 0x7417686610b7a 0x5fc11e8001006a) (w 0x3405481d90436 0x5dc00f8041026a 0x2409a8005001a 0x73c45f40018142))) (q (q (w 0x3405482d3009a 0x140008199026a 0x70c19c40018142 0x161c88039035a) (w 0x1c742d4825100c5 0x19fc01c80050b7a 0xbbc1a4812d0dd2 0xcac3618bb90312)) (q (w 0xaa40ca8122800b 0x35c28e84308013 0x177a006c46501ca 0xc3446e84c902fa) (w 0x19ec56780550de2 0x7e05685bd05da 0x11aa012c2910139 0x48c15c81a102e6))))) (q (q (q (q (w 0x21241458036805f 0xe641c885703d6 0x46a01fc0d507e5 0x50c00082ed0cf6) (w 0x1c4199813e8083 0x10418080008087 0x1a142e4879a8083 0x186c42840458f2e)) (q (w 0x36006818c808f 0x440a38a6b01ed 0x15e0e080008093 0x1e8442080750ea5) (w 0x624146405d90b2 0xbb4330840900ba 0x27202ec30b0d9e 0x18458d82b104e6))) (q (q (w 0xe9c22c837b00be 0xa0c07f80c3086a 0x50c1e78a9280bf 0x1740df805f16d2) (w 0x25d4146405d809a 0xbb4330805d0fb6 0x15c1f980bd01aa 0x104000804d039e)) (q (w 0x186c610405d806a 0x5b43c28681009a 0x4018816f02d6 0x18342b380ae8063) (w 0xe9c5de82e7049a 0x15437e89370186 0x1c5c1da852880ab 0x13c02fc0550282)))) (q (q (q (w 0x3ec00e830d11ba 0x186021804d039e 0x20ec1f8823910a1 0x10c0e780fb00c2) (w 0x17400e8031009a 0xc60208001006a 0x149c21a80ff0481 0xa0c49b85990742)) (q (w 0x16c41f783e9009a 0x20c0a1808506aa 0x4406d813f14d6 0x124c08f81a680bb) (w 0x32c1d780c507b2 0x1cec3a087530e96 0x1a8402780b10a52 0x18618688dd0d52))) (q (q (w 0x1843ed8047109d 0x75402681cf00ae 0x7401a812d0dd2 0xc4045804900ba) (w 0x2d1a018c0410002 0x50c49b80ff13ca 0x19ec18688dd0772 0x51c02a404785da)) (q (w 0xd400080470282 0xb9409f405d8062 0x1cac1238071040e 0x214405682b51852) (w 0xc8c02e87db0f36 0xc343498001053a 0xd417686610cf6 0x11a030c04d039e)))))) (q (q (q (q (q (w 0x1840188035007e 0x1cac0a18b12807f 0x401f82b505ea 0x2cca01fc2ed0cf6) (w 0x10c2ca4061821a 0x754030813b0f36 0x1340e7803f003a 0x401a812d0dd2)) (q (w 0xfe01880410afe 0x10e0248035008d 0x50c0218b1309bd 0x4406d813f14d6) (w 0x1f6c134874c8087 0x10c00e805d10ae 0x4018803f0092 0x3845b381608063))) (q (q (w 0x2e3c053403f8016 0x51c0d54043803a 0xfa023c01d0086 0xec02f403f806a) (w 0x1a8446e804f022e 0x73c0208057061a 0x13401f801d006a 0x11a027c0310002)) (q (w 0xd401f804f0122 0x34409f40478062 0x213c07a89990086 0xd401f801d0c36) (w 0x1f6c02681cf10a2 0x1040008031008e 0x51c49b81648063 0x6ac1dc403f8286)))) (q (q (q (w 0x11e08388568087 0x2f64003802508d5 0x25e429c805302a6 0x2945b08009001a) (w 0x38c460828507e6 0x14e419281ba800f 0x9640408a6b0902 0x1c00880b901ba)) (q (w 0x230407180410002 0x8a400f8736800f 0xbb4328847502ae 0x20ec61489f48013) (w 0xc8c286800910a2 0x38c0b083f316c2 0x27e404e400980ca 0x268c4fb81e3035e))) (q (q (w 0x12406e811d0222 0x1c00480110172 0x15fc00080e31182 0xc40268035039e) (w 0x30406440078082 0x36402d80290026 0x1c9a004c30d0d42 0x4f40388023079e)) (q (w 0x2410582ab027e 0xbc15282a905da 0xd40e7800101ea 0x1c0208031009a) (w 0x2f8c01f83b88013 0x1a8405e80d3171e 0x152006c30d11ba 0x83426583b90282))))) (q (q (q (q (w 0xe2008cb3302fe 0x42009c037020e 0x194418688dd039e 0x12a008c01305da) (w 0x50c0a3893702ca 0x3409f80650022 0xd400080070012 0x1c9a003c031009a)) (q (w 0x63405682290042 0x872004c1cf01ea 0x5044148831126e 0x23741dc804302ba) (w 0xbb43288157061a 0x11c09686e903aa 0xac0b080091332 0xec09f8065005a))) (q (q (w 0xd4003800b01be 0x4018804d039e 0x13b408c40078082 0x2e276876c8013) (w 0xf4433e400d825e 0x2ac07f8435001a 0x1640468009126e 0x5c005400981fa)) (q (w 0xc343548009003a 0x16404680fd009a 0x1441504009800e 0x29402c81610066) (w 0x38c04a828500d6 0x9a004c009000e 0x40c0b384ab0882 0x237435480ab0352)))) (q (q (q (w 0x864415400b861a 0x1aa40058b6910a2 0x3f40268009061a 0x1e0038059011a) (w 0x58c26f40098296 0x5140048001079e 0x3c000c0a1000e 0x261878000800f)) (q (w 0x2005c3090001 0xc4c000400d860a 0x4600a8000801f 0x2009c0190001) (w 0x204400040158f16 0x1c009801a802f 0x237402240198022 0x1c0088035061a))) (q (q (w 0x88c4c7401b8026 0x13341db81ef0802 0x1a4c499801b0296 0x13440d830d0656) (w 0x434280351012 0x4c00880070032 0x760a580ec8037 0x425a8a330401)) (q (w 0x2c0078009001a 0x60404980fe8017 0x205c32f821d0f56 0x1aa4402800b0286) (w 0x13340f783a9075e 0xd9c18686930756 0x13440d80351012 0x5400b880d0036))))))) (q (q (q (q (w 0x400980070022 0xd451e88088017 0x7e000880d087e 0x4dc40b84b5104e) (w 0xd440483670016 0x400d804d1036 0x564080807e8017 0x50c3a387690466)) (q (w 0x203401a8809028e 0x860008017002a 0xf4c27184d30f55 0x205c1968327075e) (w 0x108400f8827096a 0x237435080351012 0x6c026881b061a 0x400a8017101a))) (q (q (w 0x1b40378020803f 0x1c008800b01da 0x1c14e400b8026 0x12010c00d0006) (w 0x91c198857f09d6 0x1a4c01a880906ce 0x2d6c0108817061a 0x6c026881b014a)) (q (w 0x440008017002a 0x1605080070026 0xf643d5848d08e1 0x4dc40b84b50142) (w 0x7bc1d38005100a 0x1a4c01a880906ce 0x2c026881b061a 0x400780090036)))) (q (q (q (w 0x1c008800b003a 0x19c00f40058026 0xd9c40683ab00d2 0x61c26680351012) (w 0x4d4402830d0d26 0x6c026881b000a 0x2600380190002 0x5dc01e80fd0209)) (q (w 0x9d405080970966 0x4dc1d38817096a 0xd4404836703de 0x201418686a90d26) (w 0x13440d8005026a 0x3400980190036 0x1da2001c0010006 0x10040a28223049a))) (q (w 0x61c26680090006 0x400c801b000a 0xe 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h31 h32 h39 h55 h59 h61 h62 h79 h80 h95 h96 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577050 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,(R u34 Z2125 34),(R u62 Z3194 62)⟩,⟨(R Z378 u16 16),(R u82 Z1332 82),(R u125 Z2308 125),Z3633⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z922,(R u34 Z1917 34),Z2871,Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3333⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2342,Z3722⟩,⟨(R u79 Z656 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z966,(R (R u39 Z1982 39) u55 55),Z2921,Z4005⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4127,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1229 u96 96),Z2230,Z3510⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),(R Z2380 u126 126),Z3787⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1795 u103 103),Z2682,Z3923⟩,⟨Z1025,Z2031,(R u62 Z2971 62),Z4025⟩⟩,⟨⟨⟨Z281,Z4145,Z281,Z281⟩,Z1274,Z2256,Z3579⟩,⟨(R u79 Z556 79),(R u62 (R u32 Z1513 32) 62),(R u80 Z2474 80),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2736,Z3943⟩,⟨Z1071,Z2086,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z402,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u125 Z2322 125),Z3641⟩,⟨Z637,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨Z935,(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1190 32),Z2211,Z3341⟩,⟨Z459,Z1429,(R u62 Z2348 62),Z3739⟩,⟨(R u79 Z660 79),(R u39 Z1753 39),Z2652,Z3908⟩,⟨(R u18 Z971 18),(R u39 Z2013 39),(R (R Z2934 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,Z2235,Z3536⟩,⟨Z528,(R u125 Z1491 125),(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1802 34),Z2696,Z3929⟩,⟨Z1038,Z2056,Z2989,Z4029⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4149,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1286,Z2265,Z3594⟩,⟨Z565,Z1532,Z2488,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1867 39),(R u62 Z2755 62),Z3948⟩,⟨Z1076,Z2094,Z3117,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4089,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,(R u98 Z2158 98),Z3317⟩,⟨(R u1 Z423 1),Z1369,Z2331,Z3684⟩,⟨(R u79 Z646 79),(R u98 Z1731 98),Z2598,Z3884⟩,⟨Z950,(R u98 Z1949 98),Z2904,Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨Z488,(R Z1441 u96 96),Z2359,Z3760⟩,⟨(R Z694 u16 16),(R u39 Z1765 39),Z2664,Z3913⟩,⟨(R Z995 u28 28),(R u39 Z2018 39),Z2946,Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,Z2241,Z3543⟩,⟨(R u79 Z543 79),Z1500,Z2435,Z3806⟩,⟨(R u80 Z821 80),(R u98 Z1827 98),Z2706,Z3933⟩,⟨Z1051,Z2064,Z3007,Z4034⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1311 u28 28),Z2273,Z3614⟩,⟨(R (R Z591 u16 16) u28 28),(R (R Z1552 u96 96) u126 126),Z2513,Z3858⟩,⟨(R u82 Z906 82),Z1887,(R u62 Z2768 62),Z3953⟩,⟨(R u18 Z1094 18),Z2106,(R (R Z3122 u123 123) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2170,Z3324⟩,⟨(R u65 Z441 65),(R Z1388 u95 95),Z2336,Z3703⟩,⟨Z651,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z961,(R u39 Z1962 39),(R (R Z2910 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,Z1212,Z2226,Z3495⟩,⟨(R Z509 u66 66),Z1447,Z2370,Z3765⟩,⟨(R u80 (R u79 Z752 79) 80),Z1781,Z2678,Z3918⟩,⟨(R u82 Z1007 82),Z2025,(R Z2962 u123 123),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4141,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1264,Z2250,Z3572⟩,⟨(R u79 Z550 79),(R u62 (R u32 Z1504 32) 62),(R (R Z2459 u16 16) u64 64),Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨Z1058,Z2076,Z3071,Z4040⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3618⟩,⟨(R u80 Z610 80),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2539,Z3866⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2795,Z3957⟩,⟨(R u82 Z1113 82),Z2115,(R u127 (R u125 Z3164 125) 127),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1130,(R u34 Z2131 34),(R u62 Z3196 62)⟩,⟨(R u80 Z387 80),Z1337,Z2309,Z3635⟩,⟨Z626,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨Z925,(R u34 Z1922 34),Z2875,Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2198,Z3335⟩,⟨(R u65 Z450 65),Z1423,(R u62 Z2343 62),Z3725⟩,⟨(R u79 Z657 79),Z1746,(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨Z967,(R (R u39 Z1983 39) u55 55),Z2922,Z4006⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R Z1234 u96 96),Z2231,Z3517⟩,⟨Z520,(R u125 Z1480 125),(R Z2381 u126 126),Z3789⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1798 u103 103),Z2690,Z3924⟩,⟨Z1027,Z2051,(R u62 Z2972 62),Z4026⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4146,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1277,Z2257,Z3589⟩,⟨(R u79 Z557 79),(R u32 Z1514 32),(R u80 Z2476 80),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),(R u125 Z2744 125),Z3944⟩,⟨Z1072,Z2088,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z406,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2324 u111 111),Z3644⟩,⟨Z638,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z937,(R u98 Z1942 98),(R (R Z2883 u55 55) u64 64),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨Z460,Z1430,(R u62 Z2349 62),Z3756⟩,⟨Z669,Z1754,Z2653,Z3909⟩,⟨(R u18 Z974 18),(R u39 Z2014 39),(R (R Z2935 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4133,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2236,Z3538⟩,⟨Z532,(R u125 Z1492 125),(R u63 Z2394 63),Z3800⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1810 34),Z2697,Z3930⟩,⟨Z1039,Z2057,Z2994,Z4030⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4150,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1288,Z2266,Z3595⟩,⟨(R (R Z586 u16 16) u28 28),Z1534,Z2499,Z3840⟩,⟨(R u82 Z901 82),(R u39 Z1868 39),(R u62 Z2761 62),Z3950⟩,⟨(R u18 Z1083 18),Z2097,(R (R Z3118 u123 123) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4090,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,(R u98 Z2160 98),Z3318⟩,⟨(R u1 Z424 1),Z1370,(R u62 Z2332 62),Z3686⟩,⟨(R u79 Z647 79),(R u98 Z1732 98),(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨Z951,(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1200 32),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z491,(R Z1443 u96 96),Z2362,Z3762⟩,⟨(R Z695 u16 16),Z1766,Z2665,Z3914⟩,⟨(R u82 Z997 82),(R u39 Z2019 39),(R u125 Z2955 125),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,Z2242,Z3559⟩,⟨(R u79 Z544 79),(R u32 Z1501 32),Z2446,Z3816⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨Z1052,Z2065,(R Z3012 u126 126),Z4036⟩⟩,⟨⟨⟨Z329,Z4156,Z329,Z329⟩,(R u82 Z1316 82),Z2275,Z3615⟩,⟨(R u80 Z597 80),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2525,Z3860⟩,⟨(R u82 Z907 82),(R Z1899 u103 103),Z2776,Z3954⟩,⟨(R u82 Z1103 82),Z2111,(R u127 (R u125 Z3161 125) 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4094,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),Z3325⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R u62 Z2337 62),Z3716⟩,⟨Z652,(R u98 Z1739 98),Z2624,Z3899⟩,⟨Z962,(R u39 Z1976 39),(R Z2911 u128 128),Z4000⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,Z1215,Z2227,Z3496⟩,⟨(R Z511 u66 66),(R (R Z1469 u31 31) u61 61),(R Z2376 u126 126),Z3773⟩,⟨(R u80 (R u79 Z755 79) 80),Z1792,Z2679,Z3920⟩,⟨(R u82 Z1009 82),Z2026,Z2965,Z4021⟩⟩,⟨⟨⟨Z244,Z4142,Z244,Z244⟩,Z1265,Z2252,Z3574⟩,⟨(R u79 Z551 79),(R u62 Z1507 62),(R (R Z2460 u16 16) u64 64),Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R u125 Z2731 125),Z3938⟩,⟨Z1063,Z2077,Z3085,Z4041⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4162,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3619⟩,⟨Z615,Z1659,Z2541,Z3868⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R Z2801 u126 126),Z3958⟩,⟨(R u82 Z1114 82),Z2117,(R u127 (R u125 Z3165 125) 127),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1132,(R u34 Z2134 34),(R u62 Z3197 62)⟩,⟨(R u80 Z388 80),Z1341,(R u125 Z2319 125),Z3637⟩,⟨Z627,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨Z926,(R u98 Z1932 98),Z2878,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1184 32),Z2200,Z3337⟩,⟨(R u65 Z452 65),Z1424,Z2344,Z3733⟩,⟨(R u79 Z658 79),(R u39 Z1751 39),(R (R Z2646 u119 119) u123 123),Z3905⟩,⟨Z969,(R (R u39 Z1984 39) u55 55),Z2932,Z4007⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2232,Z3521⟩,⟨Z521,(R u125 Z1482 125),(R u63 Z2385 63),Z3791⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z1800 34),Z2691,Z3926⟩,⟨Z1032,Z2053,(R u62 Z2977 62),Z4027⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,Z1282,Z2259,Z3591⟩,⟨Z558,(R u62 (R u32 Z1515 32) 62),(R u80 Z2479 80),Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1855 39),(R Z2749 u119 119),Z3945⟩,⟨Z1074,Z2091,Z3111,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u1 Z417 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2329,Z3651⟩,⟨(R Z639 u15 15),(R u34 (R Z1729 u2 2) 34),Z2594,Z3882⟩,⟨Z938,(R u98 Z1943 98),(R (R Z2884 u55 55) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨Z471,Z1436,Z2356,Z3758⟩,⟨Z671,(R u39 Z1763 39),Z2655,Z3911⟩,⟨(R u18 Z983 18),(R u39 Z2015 39),(R (R Z2938 u59 59) u61 61),Z4011⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,Z2239,Z3539⟩,⟨(R u79 Z539 79),(R u125 Z1493 125),(R u63 (R u39 Z2396 39) 63),Z3801⟩,⟨(R u80 Z814 80),(R u34 Z1811 34),Z2699,Z3931⟩,⟨Z1043,(R Z2059 u103 103),Z2995,Z4031⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4153,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1293 18),Z2268,Z3596⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1549 u96 96) u126 126),Z2511,Z3848⟩,⟨(R u82 Z902 82),Z1872,(R u62 Z2762 62),Z3951⟩,⟨(R u18 Z1087 18),Z2102,(R (R Z3119 u123 123) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4091,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1161,(R u98 Z2161 98),Z3321⟩,⟨(R u1 Z426 1),Z1375,Z2333,Z3688⟩,⟨(R u79 Z648 79),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨Z952,(R u39 Z1959 39),(R (R Z2907 u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R u32 Z1202 32),Z2223,Z3489⟩,⟨Z497,(R Z1445 u96 96),Z2364,Z3763⟩,⟨Z722,Z1770,Z2670,Z3915⟩,⟨(R u82 Z998 82),(R u39 Z2020 39),(R u125 Z2956 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1260,Z2243,Z3561⟩,⟨(R u79 Z545 79),(R u32 Z1502 32),(R Z2456 u64 64),Z3823⟩,⟨Z830,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨Z1053,Z2067,(R Z3016 u126 126),Z4037⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1319 82),Z2276,Z3616⟩,⟨(R u80 Z598 80),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2537,Z3861⟩,⟨(R u82 Z909 82),(R Z1901 u103 103),Z2782,Z3955⟩,⟨(R u82 Z1107 82),Z2112,(R u127 (R u125 Z3162 125) 127),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3327⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R u62 Z2339 62),Z3719⟩,⟨Z653,(R u98 Z1740 98),Z2630,Z3900⟩,⟨Z963,(R (R u39 Z1979 39) u55 55),Z2912,Z4002⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4125,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1218,Z2228,Z3503⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R Z2378 u126 126),Z3774⟩,⟨(R u79 Z761 79),(R Z1793 u103 103),Z2680,Z3921⟩,⟨(R u82 Z1011 82),Z2028,(R u62 Z2966 62),Z4023⟩⟩,⟨⟨⟨Z247,Z4143,Z247,Z247⟩,Z1267,Z2254,Z3575⟩,⟨Z554,(R u62 Z1510 62),(R (R Z2461 u16 16) u64 64),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2733,Z3941⟩,⟨Z1064,Z2080,(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4163,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3620⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),(R Z2804 u126 126),Z3959⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),(R u127 (R u125 Z3166 125) 127),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4083,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1135,(R u98 Z2145 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u80 Z399 80),Z1355,(R u125 Z2321 125),Z3639⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨Z934,(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1187 32),Z2205,Z3339⟩,⟨Z455,Z1428,(R u62 Z2345 62),Z3735⟩,⟨(R u79 Z659 79),(R u39 Z1752 39),Z2647,Z3907⟩,⟨Z970,Z2011,(R (R Z2933 u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,Z2233,Z3524⟩,⟨Z522,Z1490,(R u63 Z2388 63),Z3794⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1801 34),Z2693,Z3927⟩,⟨Z1037,Z2054,(R u62 Z2978 62),Z4028⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4148,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1285,Z2261,Z3593⟩,⟨Z562,(R u62 (R u32 Z1516 32) 62),(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨(R u18 Z894 18),(R u39 Z1866 39),Z2753,Z3947⟩,⟨Z1075,Z2093,Z3113,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),Z2330,Z3680⟩,⟨(R u79 Z645 79),(R u98 Z1730 98),Z2597,Z3883⟩,⟨Z948,(R u98 Z1948 98),Z2898,Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1197 32),(R Z2220 u123 123),Z3445⟩,⟨Z472,Z1440,Z2357,Z3759⟩,⟨Z678,(R u39 Z1764 39),Z2656,Z3912⟩,⟨(R u18 Z986 18),(R u39 Z2016 39),(R u125 Z2944 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,Z2240,Z3540⟩,⟨Z541,(R Z1494 u95 95),(R u63 (R u39 Z2399 39) 63),Z3803⟩,⟨(R u80 Z818 80),(R u98 Z1826 98),Z2700,Z3932⟩,⟨Z1044,(R Z2060 u103 103),Z3001,Z4032⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4154,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1297 18),Z2271,Z3613⟩,⟨(R (R Z590 u16 16) u28 28),(R (R Z1550 u96 96) u126 126),Z2512,Z3854⟩,⟨(R u82 Z903 82),Z1886,(R u62 Z2767 62),Z3952⟩,⟨(R u18 Z1089 18),Z2103,(R (R Z3120 u123 123) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,(R u98 Z2163 98),Z3323⟩,⟨(R u65 Z434 65),Z1381,(R u62 Z2335 62),Z3697⟩,⟨Z650,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨Z960,(R u39 Z1960 39),(R (R Z2909 u119 119) u128 128),Z3998⟩⟩,⟨⟨⟨Z146,Z4121,Z146,Z146⟩,Z1211,Z2224,Z3493⟩,⟨(R Z507 u66 66),(R Z1446 u96 96),Z2368,Z3764⟩,⟨(R u80 (R u79 Z751 79) 80),Z1780,Z2673,Z3916⟩,⟨(R u82 Z1000 82),(R u39 Z2021 39),(R u125 Z2957 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2249,Z3564⟩,⟨Z548,(R u32 Z1503 32),(R (R Z2458 u16 16) u64 64),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨Z1057,Z2070,(R Z3017 u126 126),Z4039⟩⟩,⟨⟨⟨Z332,Z4159,Z332,Z332⟩,(R u82 Z1323 82),Z2277,Z3617⟩,⟨Z607,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2538,Z3864⟩,⟨(R u82 Z910 82),Z1905,Z2783,Z3956⟩,⟨(R u82 Z1109 82),Z2114,(R u127 (R u125 Z3163 125) 127),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3328⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),(R u62 Z2341 62),Z3721⟩,⟨Z654,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z964,(R (R u39 Z1981 39) u55 55),Z2920,Z4003⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4126,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1224,Z2229,Z3505⟩,⟨Z515,(R (R Z1471 u31 31) u61 61),(R Z2379 u126 126),Z3784⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1794 u103 103),Z2681,Z3922⟩,⟨Z1023,Z2029,Z2969,Z4024⟩⟩,⟨⟨⟨Z276,Z4144,Z276,Z276⟩,Z1273,Z2255,Z3577⟩,⟨(R u79 Z555 79),(R u32 Z1512 32),Z2472,Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R u125 Z2735 125),Z3942⟩,⟨Z1065,Z2083,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R Z349 u103 103),Z4165,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3632⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z917,(R u34 Z1916 34),Z2859,Z3981⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),(R (R u125 Z3175 125) u126 126),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
