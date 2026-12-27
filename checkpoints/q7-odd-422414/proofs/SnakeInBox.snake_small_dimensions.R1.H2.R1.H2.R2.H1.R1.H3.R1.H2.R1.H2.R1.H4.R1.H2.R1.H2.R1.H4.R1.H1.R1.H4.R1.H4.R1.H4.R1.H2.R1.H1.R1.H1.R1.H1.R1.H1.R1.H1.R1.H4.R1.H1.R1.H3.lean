import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133055537627226) (lf 155655) (lf 155655)) (lf 1071952929991475342) (lf 5973385299) (lf 1121530463204868280)) (node (lf 96216999387271) (lf 66524816023607) (lf 12765570287405265141786) (lf 3244337)) (node (lf 84122774184073) (lf 106115490054320) (lf 1071984270166769830) (lf 3309923)) (node (lf 19596214316) (lf 129207314768011) (lf 16040911055) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 138554169589866) (lf 13355901063) (lf 13355901063)) (lf 12953460881) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 96766755192968) (lf 1116998273120780440) (lf 68725718605901) (lf 3506491)) (node (lf 3959644179) (lf 56630151012359) (lf 16175145161) (lf 3375473)) (node (lf 127005338427527) (lf 15906611405) (lf 64329148424243) (lf 136349911810076))) (node (node (lf 5033517067) (lf 133603213631667) (lf 122609976631447) (lf 3260675)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 6376087639) (lf 3162443)) (node (lf 981886983818403978) (lf 1035945575462789254) (lf 131407411765419) (lf 3375481)) (node (lf 58827831877675) (lf 1071970524325265550) (lf 66528306159701) (lf 119859250413626))) (node (node (lf 112159850864778) (lf 1396146674501828646) (lf 136903762043093) (lf 3277089)) (node (lf 5838659591) (lf 106115557187741) (lf 15705358563) (lf 3490135)) (node (lf 990878240020267148) (lf 58829979639883) (lf 13429788193594314162220) (lf 3539327)) (node (lf 4094042157) (lf 12470512451469814947858) (lf 66528306077753) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 1917034) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 7852466261) (lf 14020102025498824900700)) (node (lf 113811198697607) (lf 11511056563710617616408) (lf 121510733373595) (lf 3424565)) (node (lf 119307280507017) (lf 630857) (lf 62129454243913) (lf 3424615)) (node (lf 56628003266567) (lf 1053962173263995018) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 10268778631) (lf 138555109113976) (lf 10268778631) (lf 10268778631)) (lf 1080969475564880016) (lf 47834326425623) (lf 1958111)) (node (lf 3422773267) (lf 33539064422427) (lf 139103053766869) (lf 3375425)) (node (lf 6107389979) (lf 12027736550504451858438) (lf 59930564976683) (lf 3539313)) (node (lf 1368201) (lf 1695823) (lf 1666395641519685682) (lf 102266795671606))) (node (node (lf 13624254603) (lf 133053390700723) (lf 999917878962176150) (lf 3350935)) (node (lf 117108525703317) (lf 35738222026797) (lf 778327) (lf 3440975)) (node (lf 6241361947) (lf 7047028807) (lf 1071986469458493610) (lf 3187075)) (node (lf 10994736881380184383498) (lf 7583948877) (lf 68727597867061) (lf 131953878499386))) (node (node (lf 3154255887) (lf 101717107957911) (lf 136903762043033) (lf 3260709)) (node (lf 118207768879251) (lf 105565801365660) (lf 1612345848116297798) (lf 3359067)) (node (lf 221207) (lf 12175256455500821782538) (lf 139104396091597) (lf 102264245534736)) (node (lf 26941189349415) (lf 118211795902611) (lf 13872528070710125199416) (lf 126457662455886)))) (node (node (node (node (lf 2617368583) (lf 2064508) (lf 2617368583) (lf 2617368583)) (lf 62126769446957) (lf 16443416787) (lf 139104664527069)) (node (lf 927837190347636870) (lf 136902151184567) (lf 999920078253867210) (lf 3473719)) (node (lf 972878684850667668) (lf 1745101) (lf 1621361844068098120) (lf 3359083)) (node (lf 12282355879) (lf 6241755211) (lf 132507192074417) (lf 136349643374616))) (node (node (lf 13490069641) (lf 63225878454323) (lf 12617996332616565440534) (lf 8658067521)) (node (lf 10403094675) (lf 1414163272302936090) (lf 139103053766813) (lf 3195205)) (node (lf 120407060603027) (lf 127008023060679) (lf 1630362445917274154) (lf 3473779)) (node (lf 1908913) (lf 12322848423038629232654) (lf 134706483585203) (lf 119858981978166))) (node (node (lf 11476885643) (lf 4094074931) (lf 1777753) (lf 3547567)) (node (lf 30238247673875) (lf 68723570860085) (lf 14967038159) (lf 3244369)) (node (lf 103914386186381) (lf 15638012103) (lf 68727060930667) (lf 3416479)) (node (lf 129205167022219) (lf 1513271052548505616) (lf 139104933028083) (lf 117660629778496))) (node (node (lf 43433863536651) (lf 828762948696850582) (lf 977398781112287384) (lf 3211559)) (node (lf 118209782145171) (lf 4362575929) (lf 131407277777123) (lf 3490139)) (node (lf 1288081172219478030) (lf 129206509478091) (lf 138554573168844) (lf 1179664)) (node (lf 1360113478899417102) (lf 120410953375891) (lf 136905641238713) (lf 138552290541646)))) (node (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 16174686383) (lf 14564368533) (lf 139104597410012)) (node (lf 792713258540826760) (lf 12953526425) (lf 990912328639266970) (lf 3359035)) (node (lf 1269787) (lf 56630151028807) (lf 136904835915977) (lf 3539307)) (node (lf 15503646887) (lf 7315628109) (lf 132507124957360) (lf 113260167282716))) (node (node (lf 2885804043) (lf 63225878437907) (lf 122610110881991) (lf 3162371)) (node (lf 14161207443) (lf 102816351084699) (lf 995415378645057692) (lf 3162439)) (node (lf 120409073868947) (lf 127007486173319) (lf 130307900334283) (lf 3277173)) (node (lf 1044936280432230536) (lf 131405532717199) (lf 134156727763122) (lf 136351656640566))) (node (node (lf 86321394720907) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3408159)) (node (lf 3691175955) (lf 68723839311925) (lf 194620672491619) (lf 3293523)) (node (lf 121506572181645) (lf 1044953874296258696) (lf 68726792478765) (lf 3408255)) (node (lf 128655344099466) (lf 63228026200147) (lf 136355885498580) (lf 128655746220096))) (node (node (lf 5301985295) (lf 35737953558581) (lf 50033349713947) (lf 3408175)) (node (lf 963870386017198226) (lf 8657575993) (lf 1071984270166999238) (lf 3318163)) (node (lf 204817) (lf 129206375243915) (lf 16175194287) (lf 133050571571216)) (node (lf 792729753094504590) (lf 981902380739747986) (lf 136905574121656) (lf 1785946))))) (node (node (node (node (node (lf 141838208024582) (lf 136354072559706) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 6241820755) (lf 2072701)) (node (lf 113809185431687) (lf 66524279136281) (lf 122610379350227) (lf 3162419)) (node (lf 101715094462613) (lf 12953551032) (lf 1071983720075411622) (lf 3342691)) (node (lf 1368103) (lf 1053962173398221003) (lf 16040911023) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 16174817457) (lf 1761367) (lf 1139544861982818492)) (node (lf 96766755176584) (lf 1531963) (lf 68725718605853) (lf 3522875)) (node (lf 6107127827) (lf 56630687883271) (lf 16712016073) (lf 3408241)) (node (lf 127005875298439) (lf 14832738445) (lf 63228563054643) (lf 138548935098396))) (node (node (lf 9597722763) (lf 133602945163411) (lf 118211661586583) (lf 3285391)) (node (lf 1220629) (lf 102816283967642) (lf 6376087631) (lf 3244363)) (node (lf 981886983751221386) (lf 1646665) (lf 129207851638955) (lf 3424633)) (node (lf 32438747488267) (lf 1071978770998050958) (lf 66528306159669) (lf 1523770))) (node (node (lf 112160656171146) (lf 1396146674501828630) (lf 119311441764505) (lf 3178789)) (node (lf 5838921751) (lf 139101174472891) (lf 16242229475) (lf 3539287)) (node (lf 990895282651873428) (lf 50033081278475) (lf 139104396091627) (lf 83572547584016)) (node (lf 7315267629) (lf 12470512453668838203410) (lf 66528305946681) (lf 117661569302606)))) (node (node (node (node (lf 9799024774) (lf 1966192) (lf 9799024774) (lf 9799024774)) (lf 35737416622097) (lf 7852499029) (lf 14020102025498824900668)) (node (lf 783705509597364358) (lf 11511308769138242387992) (lf 122610245066955) (lf 3359031)) (node (lf 119307280490633) (lf 178126521466952) (lf 66527500755017) (lf 3457383)) (node (lf 56628540137479) (lf 1053962173398212746) (lf 70926084186217) (lf 1245208))) (node (node (lf 110511187370119) (lf 1466419) (lf 12617996333166656897094) (lf 1949918)) (node (lf 5570256915) (lf 32439015923739) (lf 121510733455517) (lf 3522881)) (node (lf 50031738707979) (lf 118211393167559) (lf 58830516477995) (lf 3359091)) (node (lf 1908903) (lf 5302214727) (lf 1666395090623021106) (lf 105565330604086))) (node (node (lf 10403045515) (lf 133053122240658) (lf 972895731106496662) (lf 3449251)) (node (lf 116558434312338) (lf 35738222026781) (lf 778319) (lf 3457359)) (node (lf 51131384569883) (lf 729161) (lf 1062978719843958954) (lf 3219847)) (node (lf 102816082649227) (lf 7583948873) (lf 13724918087124272185396) (lf 136351925076026))) (node (node (lf 5301739535) (lf 100617327796375) (lf 136903762026649) (lf 3309861)) (node (lf 100615582834823) (lf 138551351550138) (lf 1612345848116297766) (lf 3391835)) (node (lf 221199) (lf 12175328513094859710474) (lf 138554573168874) (lf 105562780467216)) (node (lf 26941189316623) (lf 133605361361107) (lf 13872528070710125068344) (lf 131955220676686)))) (node (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 11216124835161333661712) (lf 14295916693) (lf 139104664527037)) (node (lf 1187857) (lf 12416639129) (lf 8191345281055680184474) (lf 3506487)) (node (lf 7969822186296669536392) (lf 14228750536) (lf 136905372803303) (lf 3391851)) (node (lf 11745419399) (lf 7315497035) (lf 132507124990184) (lf 138548666662936))) (node (node (lf 13490135177) (lf 32439284424723) (lf 122610110882003) (lf 8658034801)) (node (lf 12013707411) (lf 1414162721943142426) (lf 139103053717661) (lf 3227973)) (node (lf 102814874558603) (lf 118210990497927) (lf 1630361895557480490) (lf 3539315)) (node (lf 1515657) (lf 131405532717255) (lf 133605898215603) (lf 1490998))) (node (node (lf 13624369291) (lf 4094107701) (lf 66526426882133) (lf 3383707)) (node (lf 3691192343) (lf 33539064438813) (lf 122610177982670) (lf 3342673)) (node (lf 121506572230797) (lf 13490512009) (lf 62129722712141) (lf 3473789)) (node (lf 102266259726474) (lf 1728595) (lf 136905641320661) (lf 119859653066816))) (node (node (lf 3154239495) (lf 101167352037526) (lf 1117012018828214424) (lf 3162411)) (node (lf 118209782145159) (lf 4362575921) (lf 128108608413863) (lf 3539291)) (node (lf 237593) (lf 113813212455051) (lf 16175194347) (lf 126453501706256)) (node (lf 1360113478899384334) (lf 133605092909203) (lf 136905641107641) (lf 119861129461846)))) (node (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 16443482325) (lf 139104597409980)) (node (lf 79724123619464) (lf 16711688377) (lf 999919527894007962) (lf 3391803)) (node (lf 3959660571) (lf 56630687899719) (lf 16712016103) (lf 3309933)) (node (lf 15503515783) (lf 14832738507) (lf 132506990739632) (lf 119857237147676))) (node (node (lf 5033287691) (lf 11289920813158069854226) (lf 122610110881943) (lf 3187075)) (node (lf 12013756563) (lf 103366643826858) (lf 1135028616763703452) (lf 3211591)) (node (lf 120409073868939) (lf 127008023044231) (lf 130307900334251) (lf 3309941)) (node (lf 1400875) (lf 131405532684431) (lf 133605831098546) (lf 138550679928886))) (node (node (lf 112709673787531) (lf 1499191) (lf 66526426767385) (lf 3473695)) (node (lf 5838659603) (lf 68723839311917) (lf 194621209362531) (lf 3342675)) (node (lf 121508719730837) (lf 1663051) (lf 68727060930637) (lf 3441023)) (node (lf 3288703019) (lf 63228026216531) (lf 138554908754132) (lf 131954281152576))) (node (node (lf 81605370723237347941498886) (lf 31339772813337) (lf 12765570287955625001034) (lf 3440943)) (node (lf 963870386017198214) (lf 11806492703664571351088) (lf 1071984270166999206) (lf 3514795)) (node (lf 532505) (lf 129207314800843) (lf 16040943847) (lf 136349106503696)) (node (lf 1071953480082866342) (lf 1089988771796639890) (lf 136905573990584) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 35737416622125) (lf 7852433491) (lf 68727329366109)) (node (lf 113811198713999) (lf 66524816023605) (lf 121510733439179) (lf 3277107)) (node (lf 119307280507029) (lf 12953551024) (lf 1908841) (lf 3359079)) (node (lf 30239724199943) (lf 981897982156300426) (lf 16040714415) (lf 113259898847256))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686353) (lf 48934106587207) (lf 1056863)) (node (lf 1204243) (lf 33539064487979) (lf 12839352759550854397980) (lf 3277117)) (node (lf 3959644171) (lf 12027664488512367419398) (lf 1117024664621465800) (lf 3457393)) (node (lf 1450151) (lf 15906480269) (lf 1666395641519816786) (lf 105564793733166))) (node (node (lf 10403029131) (lf 133603213598867) (lf 122609976533143) (lf 3293443)) (node (lf 86321931657363) (lf 1548349) (lf 778331) (lf 3342667)) (node (lf 1286173) (lf 598087) (lf 1071986469458690250) (lf 3449251)) (node (lf 58827831894059) (lf 1071978770998018190) (lf 68727329415221) (lf 126456320278586))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 136903762043081) (lf 3195173)) (node (lf 47832446984199) (lf 139100906021021) (lf 16242262243) (lf 3211609)) (node (lf 990895282651873420) (lf 58829174300683) (lf 132507057873101) (lf 85771570872336)) (node (lf 7315365933) (lf 120410953392339) (lf 66527500640313) (lf 119860592590926)))) (node (node (node (node (lf 1105927) (lf 1982578) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 14564368595) (lf 14020102025498824769596)) (node (lf 927837190414786698) (lf 12953526455) (lf 122610245001371) (lf 3408183)) (node (lf 828746454143238280) (lf 1679561) (lf 66528037642313) (lf 3309929)) (node (lf 1324114368627269638) (lf 1679437) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (lf 10268844169) (lf 32439284441139) (lf 12617996333166656897046) (lf 8658067577)) (node (lf 5570453523) (lf 1414163272303001642) (lf 139103053766861) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 127007486189767) (lf 1630362445917470794) (lf 3391859)) (node (lf 1515697) (lf 5302214671) (lf 134706483716307) (lf 113261912113206))) (node (node (lf 11476787339) (lf 133053390676114) (lf 999917878962077846) (lf 3482023)) (node (lf 116558702747794) (lf 68723839311931) (lf 14967070935) (lf 3490127)) (node (lf 86322065875085) (lf 860233) (lf 1071985919098699946) (lf 3375485)) (node (lf 129205167055019) (lf 7583948817) (lf 13724936101522781667380) (lf 138550948364346))) (node (node (lf 3154239499) (lf 101167352135846) (lf 136903761928345) (lf 3326245)) (node (lf 118207768879239) (lf 138551351550108) (lf 1612345848116068390) (lf 3440987)) (node (lf 188431) (lf 12175328519691929477130) (lf 131957302051020) (lf 113259361976336)) (node (lf 25841409253391) (lf 120410819158163) (lf 13872528070709319761976) (lf 133054732320846)))) (node (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 12953460911) (lf 14832836821) (lf 139104664395965)) (node (lf 139279) (lf 16711622839) (lf 999920078253867162) (lf 3522871)) (node (lf 972878684850667656) (lf 1630279) (lf 132506789404873) (lf 3441003)) (node (lf 15503581351) (lf 761933) (lf 1085498367919587504) (lf 102265050841116))) (node (node (lf 1138699) (lf 63225878470707) (lf 119311441748167) (lf 8658034753)) (node (lf 10403111059) (lf 103916399648939) (lf 139103053652125) (lf 3293509)) (node (lf 120407060603019) (lf 127008023109831) (lf 131407546245323) (lf 3178869)) (node (lf 1908921) (lf 113813078204559) (lf 134156727894226) (lf 128655075131446))) (node (node (lf 13624500363) (lf 7852204085) (lf 66526426882121) (lf 3244303)) (node (lf 5838675991) (lf 68723570860077) (lf 1859683) (lf 3162451)) (node (lf 121508719730843) (lf 15638143177) (lf 62129722712109) (lf 3359103)) (node (lf 128655344124075) (lf 50033618231379) (lf 139104664576213) (lf 1572928))) (node (node (lf 5301723143) (lf 100617260679318) (lf 1794139) (lf 3309867)) (node (lf 819738705199775878) (lf 8657575997) (lf 131407143526599) (lf 3178845)) (node (lf 237585) (lf 129207314784459) (lf 16175194343) (lf 128652524994576)) (node (lf 1360112928808026126) (lf 133605361344659) (lf 136904835801273) (lf 1753174)))) (node (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 14832803989) (lf 139104597278908)) (node (lf 792713258540826760) (lf 136902151184537) (lf 1810525) (lf 3440955)) (node (lf 6107144219) (lf 56630687948871) (lf 136905372803273) (lf 3342701)) (node (lf 100617059360903) (lf 15906480331) (lf 1990771) (lf 1277980))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 119311441649815) (lf 3195139)) (node (lf 14161240211) (lf 103366643826842) (lf 1135028616763637916) (lf 3293511)) (node (lf 981870491076804746) (lf 963883583378350214) (lf 130307900137643) (lf 3342709)) (node (lf 32438747504683) (lf 1071978770998051014) (lf 2007157) (lf 105565599039546))) (node (node (lf 112710479093899) (lf 31339772796967) (lf 12691760790363645214744) (lf 3490079)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 194621209395299) (lf 3424599)) (node (lf 121508719730829) (lf 50033081294923) (lf 68727060930605) (lf 3473791)) (node (lf 4094009387) (lf 50033618214931) (lf 138555110105300) (lf 133053792796736))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 12765570287955625000986) (lf 3457327)) (node (lf 963870385950048390) (lf 106115557171377) (lf 8781695141208057757862) (lf 3162467)) (node (lf 532497) (lf 120410416439435) (lf 16040943823) (lf 138548129792016)) (node (lf 1071953480082866318) (lf 1089990970819895442) (lf 1121530463204868280) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 26941189365777) (lf 6241853525) (lf 68727329366077)) (node (lf 113811198697611) (lf 66524816023577) (lf 121510733439131) (lf 3309875)) (node (lf 101715094462601) (lf 12953518256) (lf 66528037642343) (lf 3408231)) (node (lf 56628540203047) (lf 1053955576194228362) (lf 8855513644349823500462) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 48934106587159) (lf 25636634718)) (node (lf 3422740499) (lf 33539064487963) (lf 12839492372788570325020) (lf 3350935)) (node (lf 6107127819) (lf 12027736546106405347334) (lf 1925227) (lf 3482023)) (node (lf 1515687) (lf 1062970472097464460) (lf 1666395641519816754) (lf 1425454))) (node (node (lf 11476770955) (lf 102266796662930) (lf 999917878962176198) (lf 3326211)) (node (lf 117108257235091) (lf 35738222026805) (lf 6376054863) (lf 3359055)) (node (lf 4093878299) (lf 5973286983) (lf 1071986469458690218) (lf 3539321)) (node (lf 58827026554891) (lf 8781650092016033906830) (lf 68727597867093) (lf 128655343566906))) (node (node (lf 25839664226315) (lf 1396146124410372118) (lf 119311441666201) (lf 3227941)) (node (lf 100615582834835) (lf 139101174472861) (lf 1892455) (lf 3293529)) (node (lf 990895282651824268) (lf 58829979607051) (lf 139104127639757) (lf 100065222246416)) (node (lf 1433647) (lf 133605092925651) (lf 13872528070710125199448) (lf 1687630)))) (node (node (node (node (lf 1543626759) (lf 2031736) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 14832804051) (lf 14020102025498287898684)) (node (lf 927837190414786694) (lf 106115288719513) (lf 120410684874907) (lf 3424567)) (node (lf 972861642219094152) (lf 1745097) (lf 1621361843598311496) (lf 3342697)) (node (lf 1324114369164140550) (lf 630859) (lf 132507192107241) (lf 131951596797976))) (node (node (lf 110511187435657) (lf 63225610018867) (lf 12617996333166656798742) (lf 8658067569)) (node (lf 10134659219) (lf 1414163272303001626) (lf 121510733389981) (lf 3178821)) (node (lf 102814874558611) (lf 113812943986823) (lf 1630362445917470762) (lf 3424627)) (node (lf 1450121) (lf 43435743043599) (lf 134706483716275) (lf 117659958689846))) (node (node (lf 13624270987) (lf 3825639475) (lf 999917328870719638) (lf 3514795)) (node (lf 1237015) (lf 33539064504349) (lf 14967070927) (lf 3211601)) (node (lf 103914386186389) (lf 14564270279) (lf 1941613) (lf 3391869)) (node (lf 129204361715851) (lf 1513252360850833424) (lf 13724936103172250435636) (lf 113262583201856))) (node (node (lf 5301723147) (lf 101167352135830) (lf 1117012018962530504) (lf 3162407)) (node (lf 118209782161559) (lf 1581121) (lf 1612345298024710182) (lf 3473755)) (node (lf 1812127759) (lf 120410416455883) (lf 138554371817676) (lf 119856431841296)) (node (lf 1360113478899417126) (lf 133605361377491) (lf 136905641238745) (lf 136353267253326)))) (node (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 16443449557) (lf 139104127525053)) (node (lf 79724190736521) (lf 136901614297241) (lf 999920078253801626) (lf 3211577)) (node (lf 972878684850651272) (lf 47834058006599) (lf 16175145191) (lf 3457387)) (node (lf 12282290311) (lf 893005) (lf 132507124990128) (lf 105563585773596))) (node (node (lf 1812062219) (lf 63225610002451) (lf 119311441748119) (lf 8657969217)) (node (lf 12013723795) (lf 103916399648923) (lf 1135028616763703500) (lf 3342661)) (node (lf 120409073885339) (lf 118211393151111) (lf 131407546245291) (lf 3228021)) (node (lf 1908873) (lf 122609439694991) (lf 134156727894194) (lf 131953610063926))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 66526426882073) (lf 3244315)) (node (lf 47832447000599) (lf 68723570860061) (lf 63229100089443) (lf 3277139)) (node (lf 103914386137229) (lf 14564270217) (lf 68726792478797) (lf 3383707)) (node (lf 128654538793098) (lf 63227757764691) (lf 139104933028053) (lf 126456722931776))) (node (node (lf 43433863536647) (lf 1515577) (lf 51133398278219) (lf 3359023)) (node (lf 963853893275631750) (lf 4362543153) (lf 127008828350631) (lf 3244381)) (node (lf 532509) (lf 120410282221707) (lf 16175194319) (lf 131951059927056)) (node (lf 97318524510351) (lf 1089990970954121427) (lf 136905574121688) (lf 126458199326806)))) (node (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 16443416725) (lf 139104060407996)) (node (lf 96766755192972) (lf 16711622809) (lf 68725718605909) (lf 3473723)) (node (lf 50031738724379) (lf 47834057990151) (lf 16712081641) (lf 3285391)) (node (lf 127005875364007) (lf 13758980237) (lf 64329148555315) (lf 128653330300956))) (node (node (lf 5033385995) (lf 102816619585683) (lf 122609976631495) (lf 3227907)) (node (lf 14161436819) (lf 103366643761306) (lf 1826911) (lf 3342663)) (node (lf 981886983818403986) (lf 1035941177416278150) (lf 131407411962027) (lf 3252619)) (node (lf 58827026571307) (lf 999912930287337614) (lf 68727597867123) (lf 113262180548666))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 12691900403601361141784) (lf 3522847)) (node (lf 3691175943) (lf 95509714830349899516968988) (lf 133606435250403) (lf 3473751)) (node (lf 846763051944411276) (lf 58829979623499) (lf 13429734148749316948012) (lf 3506559)) (node (lf 7315234859) (lf 63227757748243) (lf 2039929) (lf 136352327729216))) (node (node (lf 113809185431691) (lf 35737953558553) (lf 12765570287955624935450) (lf 3522863)) (node (lf 1253401) (lf 106115490054320) (lf 1044962122311188646) (lf 3260771)) (node (lf 1297071878934036496) (lf 129206509461643) (lf 16040943791) (lf 85772107743256)) (node (lf 1071953480082833550) (lf 1089990970954113170) (lf 136904768684216) (lf 131956025983066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ae3b8820f0f4d 0x19ea416c06903e1 0x20c6384882f8e8a 0x203a419c04d0785) (w 0x22a41ac8070a0e 0x19443554837809a 0x20e608c82bc8d57 0xf123a1c7450e85)) (q (w 0x4a43e1483b8032 0x20fe26f84f8907b 0x19da420c4670625 0x141c2f346778eae) (w 0x194c3aa86269087 0x21163ab87408ca7 0x1a623aac7570ea9 0x1be433546998eae))) (q (q (w 0x211e18581810d6a 0x13bc424c64d0e15 0x21360d3826e9097 0x189c3aac7550e81) (w 0x1a2a428c843109f 0xdec248468b908a 0x214e18a83bc908b 0x1c8242ac3350779)) (q (w 0x13c1e248578eae 0x216e1d3831290b3 0xf0a42ec3730625 0xdc41e1485f8096) (w 0x197e328865e90c3 0x7ba431c1cd0401 0x6ec15f4865830e 0x9ca433c1f10232)))) (q (q (q (w 0x1c82434c0eb033a 0x90415d46778cee 0x21b63af862690d7 0x196e33e87270cb5) (w 0x9ba437c0e704dd 0x3b42264871819e 0x21d6025849690e7 0x7c243bc4c50ff1)) (q (w 0x5f43b84879838a 0x21f6122800a90f7 0x8ec33187490d05 0xa04130423b8302) (w 0x21fe16682fa8d07 0x18b42e482d10c15 0x1c1642b87049103 0x7ca41cc2c51071))) (q (q (w 0x158c2c948578cf6 0x221617381649107 0x1bdc443c73f0d65 0x129625288898616) (w 0x16e2445c4690bfd 0xb9415e488d8ba2 0x224614c8116911f 0x1b2a449c2930219)) (q (w 0xaac13346cb8e4e 0x225e1118306912b 0x1a3a366c6fb0d99 0x4d4005464b8c96) (w 0x1d5c37448998262 0x226e32786a08dd3 0x1bc244ec7510d35 0xb94408489b9136))))) (q (q (q (q (w 0x18c4408489f8f86 0x1ba6374874c9143 0x125a3adc75b0c4d 0x2102451c4ad06de) (w 0x193433e484188c6 0x229e13b8264914b 0x4fe0a08009027d 0x5063e785850f49)) (q (w 0x1b723d2c68b04c9 0x1c9c3ae46dd8e8a 0x7cc33ec6270cfa 0x19fe328867e9153) (w 0x9d2364c6dd0d91 0x12b418948ab833e 0x22be3a8874e915b 0x203a327c64f0cb9))) (q (q (w 0x19763d987d50502 0x60434b874b0cc9 0x22ce14b826e9163 0x19a411e86430d09) (w 0x1a16357830a8c87 0x19260c086490cd9 0x17ea336c04b0401 0x6ac2ff48b58ba2)) (q (w 0x22e617182bc916f 0x22ee15e80510575 0x152245ec1cd03f5 0x161431548bf839a) (w 0x230e10e83009183 0x16da462c89d0d19 0x1d5c36348c78ba2 0x23263a886ea8d8f)))) (q (q (q (w 0x232e318862d0fbd 0x203a466c5d10bed 0x18cc40748cf8c5a 0x1f5431a880e91a3) (w 0x1a3e417868e91a7 0x56c066482f83e6 0xdf424848d5883a 0x23660cf820091af)) (q (w 0x236e40b83db0ff5 0xafa46ec50709d9 0x19b631481cb0cda 0x202246fc4c90fe9) (w 0x238e40688e189ae 0x1fe2472c4af02c1 0x7f2473c79d023a 0xfa422448e98396))) (q (q (w 0x6ac2cc43e988c6 0x1d7e37d875e91d7 0x9ba468c8d11015 0x1662476c0e7047e) (w 0x193439248ef86aa 0x204425187f88e4b 0x1d5c38848f18f3a 0x23ce19c83c48e23)) (q (w 0x23d616b81c50561 0x1cba33bc6770b19 0x13404c48f78e8a 0x1d5c3954047808e) (w 0x1d5e2a785948e57 0xf1247cc1b50b31 0x1c443a648fb866e 0x6ec11582ba91fb)))))) (q (q (q (q (q (w 0x24060da835891ff 0xf12481c7410bd9 0x1a3c0fa49058042 0x241e3a486388d1f) (w 0x24260c080030cc6 0x1cb2485c1bf038e 0x7140fa490d8ea2 0x207c14087d8921f)) (q (w 0x18ec31c80029223 0x18ee45787228c73 0x17b2391c5bf0b51 0x19e2345c2650d16) (w 0x1a6e34d89138ea2 0x245613f82810f21 0x1832328c6510d45 0x61c27746a38b7e))) (q (q (w 0x246616687ce922f 0x1a4234cc6990e99 0x14c2a6464d8c9a 0xdec1e3491b80a2) (w 0x247e26587e6923b 0x2486026804f0a99 0x17b2481c5071205 0x158c2a349238a0e)) (q (w 0x21dc1bd891e924b 0x24a62de8618924f 0x24ae2de82c50c39 0x1244456c4a91159) (w 0x19de33b81f0925b 0x24be31287a71056 0x1cb2498c32b0779 0x153c494472d9226)))) (q (q (q (w 0x121c15f49298b4a 0x12742de861c9267 0x24de09c8494926b 0x1a7c49cc7270e2d) (w 0x24f60d281fc9277 0xaba326c64d0e15 0x714298470b846a 0x25063a88712927f)) (q (w 0x16f430d49438d1a 0x24ec29749458a9e 0x10441fd493b8562 0x25261468300928f) (w 0x1cbe39787450e29 0x6e24a5c5a50a5a 0x1944156494d86ae 0x254628a8592929f))) (q (q (w 0x982389c9130e25 0x1d2436a4913830e 0x141427446d58d5e 0x1b063a486c092a7) (w 0x6e24aac2e30c39 0x248a4abc35306a2 0x154430749238c4a 0x256e14187de92b3)) (q (w 0x1c224aec3ef0935 0x16141e147098e8a 0x160419a83c692bf 0x21562c0885492c3) (w 0xc4a4b1c7a50bd1 0x8c1df4965882a 0xf343b549678036 0x6c42cb476b8fb6))))) (q (q (q (q (w 0x15dc31549698b26 0x25b619b844e92d7 0x17da4b7c22b04e9 0x8ac16149718bb6) (w 0x1f5c26b87d892e7 0x24a6494852c92eb 0x1936276864d04c9 0x25de2fb81b50bf5)) (q (w 0x14c24bcc1b10bfd 0x641df497b9272 0x25fe2bb83bc92fb 0x9d24c0c8a503e1) (w 0x80c1834983909a 0xc48386ae930b 0x15fc27046af8616 0x8cc48449078b06))) (q (q (w 0x26260c28987845a 0xc0a4c5c6150bb9 0x24ea4c6c305035a 0x13542db498f838a) (w 0x264e12082749323 0xb0a4cac5050bf1 0xa3418149978482 0x266e20b86189333)) (q (w 0xc4a4cec61505d9 0xc4425e40318062 0xdd424b44bb8976 0x210443944bd895a) (w 0x267e20d85b490e7 0xef24d0c3eb092a 0x26962be89a386f6 0x269e29184650bed)))) (q (q (q (w 0x1252321c6430301 0x16ea4d4c49b0736 0x1d4432c49ab8482 0x189c3aa85ea935b) (w 0x1d624d8c5bf135f 0x189c23d89b39192 0xd741b186ae936b 0x26e626f85b4936f)) (q (w 0x12542488053070d 0x26f62d885d89377 0x16aa4dfc3a10add 0x14b24e0c5330556) (w 0x144c2cc49c38aa2 0x1baa4e3c629138b 0x221c36846eb935a 0x1aba1e7c3cf0616))) (q (q (w 0x11fa368c3dd07aa 0x164a443c361023a 0x1c9c37749ad937e 0xd84299847b0e2e) (w 0x1d8c0ba877e8e2f 0x134419a844e8e4f 0x161449e82008ec7 0x217e029885e927b)) (q (w 0xdac32386a70d89 0x159c2a249c98006 0x16da4e6c3711397 0x1941e049cf8482) (w 0x13441a083c093a3 0x275602c805693a7 0x13ea4ebc1d1132d 0xc1a4ecc1990a2e))))))) (q (q (q (q (q (q (w 0x16404d49db8442 0x277e173830293bb 0xc1a1e0c6290781 0x278e11189e1851a) (w 0x1d443acc7590c4d 0x1d7c370474f8e9e 0x1d7e21787518c4e 0x18224f2c29913b5)) (q (w 0xa4c13949e78e9e 0xc0a4f5c19713d3 0x1adc18549ed85c2 0x2840d983068d6f) (w 0x1d7e071875e93df 0x18aa4f8c4d50a99 0x1fc1e149f38afa 0x1b8637d86e093eb))) (q (q (w 0x1d824fbc1d110f9 0x189c15989f98ca2 0x27f614c830693f7 0x1d8434ac6ad0d29) (w 0xa0c356c62704c6 0x8422449ff81ae 0x741de4a01888e 0xb5c1574a038786)) (q (w 0x281e47c8300940b 0x6d41834a098446 0x283611183049417 0x99a507c2230601) (w 0xcfc2234a118d2a 0x280c1a04a139402 0x18a44e94a15877a 0x1d763ae862693a7)))) (q (q (q (w 0x135450bc50709d1 0x286e0d682729433 0x18aa50ec28d04d9 0x69c2ff4a1f8af6) (w 0x13ea510c51b09f6 0x1acc1854a238332 0x289607182628d67 0x13e427d80230679)) (q (w 0x13e40d58502944f 0x28ae2e886189453 0x9ba516c8330a91 0x4a41594a2f8be6) (w 0x28ce14b82729463 0x28d62be83711429 0x11fa51bc4d509d1 0x3bc2394a398252))) (q (q (w 0xc2a51dc447089e 0x131431346b58d6a 0x28f43aa85ec947b 0x13542da47558506) (w 0x28fe2ee85b4947b 0x18aa520c51109d1 0x1b541854a438ae6 0x291623585fa8dab)) (q (w 0x126a378c6fb0de1 0x27e431346fb8276 0x291e2b9896893f3 0xe12210c0c90841) (w 0x29262a3854500aa 0x28b24fcc9f9055d 0x33c2254a2d86fe 0xb141804a4b862a))))) (q (q (q (q (w 0x189c4d9847c949b 0xaf2527c11f1367 0x6d41804a5185c2 0x295619a844694a7) (w 0x9b252bc5130b25 0x33252cc26f003e 0x133c4514a5b8166 0x2576266895c9147)) (q (w 0x262a42ac4d110a9 0x18cc421498b8836 0xfa607483e89087 0x25b246bc4cf11ad) (w 0x3ac4f5496d89a2 0x2116267884493d7 0xa322c6450005 0x18f400146478c8e))) (q (q (w 0x18fe31f80028c7b 0x602001c6410005 0x19940c046418cc6 0x199633381808cc7) (w 0x602333c6690301 0x1a2412c41818cd6 0xc2e358830a84b3 0x962313c7610c4d)) (q (w 0x1d2437e42598e8a 0x19ae3a486b88cd3 0x19ca337c7490cdd 0x1d2c31e46738e92) (w 0x198e3a586628c7b 0x1cda185c74b0615 0x1cfc31f46898e7e 0x199639f86648c7f)))) (q (q (q (w 0x1bfa358c73f0d65 0x1c7c00146b38e3e 0x199e38f86668007 0x1b6235cc6f90d79) (w 0x1be437346bd8df2 0x191637c86448db3 0x191a35ac6f90d69 0x10444de46478d4e)) (q (w 0x1b9e318887e8d4f 0x1ad237cc4c90ebd 0xec237ec45508a6 0x1b2c240843102de) (w 0x1d6c3ae88c90dba 0x227415746ff8eb2 0x1cde08f8a048e3f 0x182a39fc269048d))) (q (q (w 0x23243ac47458d32 0x1d2e1b089b48e93 0x16da3afc3a10b2d 0x211a3b0c3f9017e) (w 0x142c423487f8696 0x26f602881d6936b 0x4f2502c0b91305 0xb0a52ec2bd00a2)) (q (w 0x2405e8a5f83ae 0x298e32986a894c3 0x2324306883908f9 0x20e632987590e9a) (w 0x2852343c6450d0d 0x1c7c32c4a6586de 0x1b2636483b08cb3 0x267a38fc56912d1)))))) (q (q (q (q (q (w 0x10442dd499f881e 0x15d43154a678b6e 0xef4027838894d3 0x16043154a6b878a) (w 0x111c27a862a94db 0x29be2b7859289eb 0x1aba538c2db0c91 0x221a539c31f062e)) (q (w 0xf4c51e4a758946 0x29de05c83f8947b 0x16e231dc63b0c15 0x7044234a7987a6) (w 0x2646115899094f7 0x26b253ec74908fd 0xb8c30f49ad8a26 0x293613b8a4c94ff))) (q (q (w 0x9b2540c04b0115 0xf4c24a4a83834a 0x75c4cb4a858232 0x141a083c4950f) (w 0x11f2544c389009e 0x2a2e30687370b42 0x1872546c4110c39 0x15c42a24a8f85ca)) (q (w 0x2a4e13b83009523 0x21c254ac01b0015 0x16f42d248718456 0x2a6635a870c952f) (w 0x1c6a54dc6470e1d 0x1b7a2afc55f0d6a 0x135c215852d1272 0x1c6e1ed8361063a)))) (q (q (q (w 0x2a762ae855b108d 0x186254fc2c50605 0x2a8e2eb8aa18ada 0x2a2a552c37b1521) (w 0x11f2545c4a3023e 0x2812553c11d0946 0xa3c1814a05817e 0x2aae10183049553)) (q (w 0x1862556c01d089d 0x1b541f04aaf8bb2 0x12cc25a83128dab 0x452559c61f1563) (w 0x192438e4ab5836e 0x266e20a899a956f 0x15443044ab9955e 0x111c05c83fc9577))) (q (q (w 0x145427c4abd889a 0xc1255fc3310aea 0x2b0e1738ac1844e 0x1c02562c3510b25) (w 0xf8626d83e10d7a 0x151235ec57b107d 0x9542e6483f89be 0xf9c2da4ac78bda)) (q (w 0x2b1c2f34ac98baa 0x2b2e077844c958f 0xe1a566c19904e5 0xdd42a24acf873a) (w 0x89c1834ad18aca 0x2b561cf809a95a7 0x14b2441c5731105 0x1c3a56bc3990722))))) (q (q (q (q (w 0xcc42234ad98c92 0x2b76266862a95b7 0x6e256fc5bf1575 0xe0424c4ae1805a) (w 0xd4427d4ae38276 0xb8c15f4ae58a06 0x2ba609b82bc95cf 0x137c41f839b1491)) (q (w 0x2bae19d844c907f 0x111a576c24b0585 0xd544414ac5958a 0x2bc6115826295df) (w 0x15cc2b18aef1589 0x2bce2d6861a958b 0x74457ac133057d 0x2be606280c095ef))) (q (q (w 0xfea579caf31491 0x26da57dc497017a 0xc742154afd81c2 0x298605f8a6095ff) (w 0x2a724dec9bd0579 0x183c30685c90b8e 0xc3c1988abc9603 0x15d428a8a6e9607)) (q (w 0x15a45574b05861a 0x2f41c38496960f 0x2c264dd83fb0012 0x332585c24104d9) (w 0x2c3608a8117015e 0xc4a587c6490e79 0x15c2588c4af0956 0xc02589c5450742)))) (q (q (q (w 0x15a430c4b158522 0xf4c1ad8928962f 0x9d2494c495092e 0x15d44d64b19849a) (w 0x2c6e22885fa935b 0x11841894b1d84ee 0x146427c446188ca 0x13e41a78a26963f)) (q (w 0x11b423583129643 0x25c620d89709647 0x17fa57dcafb0921 0x13cc1394b25853a) (w 0x4c424a44f3889a 0x272e1ba89ca964f 0x92a594c6710319 0x2cae15d82bf0176))) (q (q (w 0x1692596c57b09c5 0x1662597c75b11ee 0xa542ff4b31835a 0x17fa59ac51b1667) (w 0x15cc28f8595035a 0xb408a4b378ac6 0x2cee21c84f89673 0x1d4457fc3db15fd)) (q (w 0x28be51785b68ea3 0x124259ec3f50b75 0x183a59fc3a1073a 0x90415e4b41893a) (w 0x1d863b085b49687 0xef25a2c4d50a95 0xd6c4294b4786e2 0x2a2e16b8a8a90a7)))))))) (q (q (q (q (q (q (q (w 0x2a94589831115f5 0x21162068844954b 0xc4a5a4c36f15f5 0xc241934b4b86e2) (w 0xcdc41d844c8613 0x2d362eb89769077 0xdae34286c106d5 0xc4a360c5d70625)) (q (w 0xc445a44aa39546 0x2a961bd8aa49693 0x2af25a7cb11092d 0x15325a8c30f0656) (w 0x2d4e2be837f1066 0xef2422c4151089 0x1a9c3104b55865a 0x2d5e18784b88c43))) (q (q (w 0xaea5acc2110c91 0xa441814b5b85c6 0x1ad439d85ca96bb 0x2d861cd896496bf) (w 0x29f25b1c2990605 0xdfc1e14a7d8252 0xfcc078844896cb 0x2da62e985b496cf)) (q (w 0x4e424d4b6b87ce 0x14745374b6d87ea 0x28d2537c5770626 0x266c1894a35861a) (w 0x11ba4cdc56315de 0xb0a5b7c30d0622 0x1ad439d4b71848a 0x15dc267862a8d6b)))) (q (q (q (w 0x2c9e1fa8b268e77 0x29525b9c40d07f9 0xcd4268844d0172 0x2f405a876296eb) (w 0x2c1e1888b068ec7 0x2dde28d829f0bfd 0x2c7e2c0832d163d 0x17e25bcc4cf14d9)) (q (w 0x15b25bdc51b052a 0xcbc1e24b7d8622 0x2e061ed842c96ff 0xaf25c1c3db0855) (w 0x194c4814b8590fa 0x226e44d82b09207 0x16625c3c22b04d9 0x17e25c4c51f0446))) (q (q (w 0x184c1804b8b8536 0x166c111829b0bf2 0xc1a5c6c51f0446 0x19441584b8f8362) (w 0x2e4e34a82649723 0xc025cac0bf07f5 0x105c2ed4b978406 0x17a25cdc5f91733)) (q (w 0x2e40054b9d8cba 0x6ec0f84b9f803e 0x2e8e14387b89743 0x15325d2c1cd0585) (w 0x298c3734ba789be 0x298e16b860e8dcf 0x191a5d4c50d1539 0x19025d5c121024a))))) (q (q (q (q (w 0x49c3224bad840a 0xe5c2b04baf8246 0x2ece10281809763 0x27425dac137057d) (w 0x10342da49d186b6 0x2040ff4bb7882e 0x2eee26f8bb69773 0xf0a5dec087078d)) (q (w 0x13443154bbf899e 0x2f0e0ec82009783 0x2f1624b80bd0921 0x29da5e3c19509f5) (w 0x1b2457f4a77881a 0xe741c246c9863a 0x2b1a1c2c54d0a8e 0x91415e46b58d6a))) (q (q (w 0x594058816695ff 0x2f260db80a28163 0x7ea51eca3d1385 0x2ec15d4bcb832a) (w 0x1840b04bcd857e 0x2f461968312979f 0x1e2a5e9c04b0015 0x2f5613f865d08d2)) (q (w 0xf125ebc1830401 0x25bc3d94bd98b0a 0x1cac0f985ab030e 0x1ca639487210cfe) (w 0x25b2395c2d7131d 0x25624bec33712fa 0x1a6616b88f50d32 0x1c5430e88f7152d)))) (q (q (q (w 0x20c1df48f5858a 0x12fc4b5498f866e 0x22b424a4a97923e 0x2f7625f862a97b7) (w 0x1e9c0c387a51245 0x247c2c08585100e 0x3c4079800a9247 0x24a25f0c8df17bf)) (q (w 0x24a625f8941121a 0x2f8e38a870909d5 0x126c1df897d1501 0x25c42fb4a818b0a) (w 0x25c62ed89768bef 0x17f25f2c54f0a5d 0x2d4c0054be78b7a 0x247c46f84bf066e))) (q (q (w 0xfc41f784e31346 0x247c2be88df097e 0x25cc2d549a390ee 0x111c5cf844c92e7) (w 0x2fae09c800a97d3 0x1e7434c87c30276 0x204408c849d1622 0xecc496849b0922)) (q (w 0x12fc227896d0656 0x202c43b88df0c4a 0x20242c287a70aee 0x24b648f8bdd0afa) (w 0x2d409d897d0015 0x247c46f84bf0912 0x248a4b6c92d10ee 0x248e407878b0506)))))) (q (q (q (q (q (w 0x1ecc22884611082 0xdf41d98be1088e 0x237c25f89a90936 0x2f742bb880b10ee) (w 0xece49680cf123e 0x25f45f6c07f0015 0x12fc21e8a81077e 0x2d45ee891f11be)) (q (w 0xecc43b8489125a 0x1e7434c88108913 0x111c1958b11115a 0x12744b687c30912) (w 0x21dc46f8625097e 0x16143d385771016 0x247c5ee857d1012 0x248a244c3b30232))) (q (q (w 0x2804076845108c2 0x2f84005836f0f66 0x2d424488d70922 0x202c49680cf0766) (w 0x237c25f8bdd0aee 0x20421d9c877123e 0x12262a785511572 0x19441587290b19)) (q (w 0x12241df8967131e 0xf4c31284bf106a 0x123c21b8435101a 0x238c40485850f4e) (w 0x21dc1d983ef0afa 0x247c2c0880711be 0x1ca60bc87708d33 0xecc24784bf131e)))) (q (q (q (w 0x11a43c5891f10ee 0x1e7234cc8df0d32 0x7a429748d782e6 0x212449c858d09d6) (w 0xefa491c6250e4a 0x12fc34c800b0096 0x237c21a83f1123e 0x1a6643b83b3091e)) (q (w 0xef2496c67f03e1 0x247c25f848f0d32 0xecc46f843510ee 0x12fc49384968d33) (w 0x1604514496790ee 0x237c21a891f12db 0xee424b497d8766 0x21dc48f84bf17ba))) (q (q (w 0x60c5f14a818d32 0x20d424480250a5a 0xc4c230800b06ae 0x125c1ad836f06fa) (w 0x25f440388e31502 0x1a644b3880909ca 0xfbc1f8891f097e 0x10dc21a887707ca)) (q (w 0x202a244c3b311be 0x2a244c489152e 0x12fc41d83c310ea 0x21dc1d983f1123e) (w 0x2f4a34cc48911be 0x113443ac3bf0032 0xfc448f84bf0656 0x259e46f88770766))))) (q (q (q (q (w 0x247c25f844310e9 0x237c43b83b307e2 0x24ec47a881090eb 0x153c0e2872b0a5e) (w 0x4d41d387c30f3a 0xcdc00580450276 0xfc41e98875089a 0xc4c08c87a7101a)) (q (w 0x20241f788e312ce 0x125c2c088070afa 0x1a6448f8585097e 0x237c1d983e50912) (w 0x270c408469990ee 0x1c1c4a089290e57 0x1e9c471818709d6 0x1614282880b100e))) (q (q (w 0x20ec1ac85770b02 0x11345f080150f66 0x2024189800b0656 0x249c1b7837d091e) (w 0x12fc244869906b6 0x20341f283f1123e 0x237c43b83b307de 0x247c0418bec8913)) (q (w 0x237c43b83b307e2 0x1c1e0ba87708d33 0xcac3ce83bf0d32 0x247c25f88ad0962) (w 0x21dc1d98489090a 0x25cc3e1487591be 0x248c0dd81c50e62 0x121c40683d3125e)))) (q (q (q (w 0x268c47188090912 0x237c43b83b307de 0x1a6403287a7100e 0x11a40bc878a91eb) (w 0x23d428288350bee 0x154434c877107de 0x268c40488751022 0x1224242891f10aa)) (q (w 0x1a661d988df10ee 0x18ac34c85771015 0x1d4a34cc91f097e 0x20d42a88adf1246) (w 0x15dc4b8880b101e 0x1a641df83c3086a 0xf9431284bf0f4e 0x238c404849d101a))) (q (q (w 0x215440383ef1346 0xecc2448485123e 0x21d440888df10ee 0xece48f84bf1182) (w 0x2a244cb730899 0x91c2dd4625816e 0x11241a7833e8d33 0xf343b84753889e)) (q (w 0x21de1f785ba90eb 0x1a6246fc1dd1211 0x67c13948e387de 0x1a6e34d82b091eb) (w 0x202248fc1c51011 0x2f543d9492393e6 0x24a648f87c2924f 0x1532479c58111e5))))))) (q (q (q (q (q (q (w 0x1c4c298492f83a6 0x259e19a85029277 0x28a24b9c31509dd 0x934137497d866a) (w 0x24224d1cb19034e 0x8d42d441898312 0xd6c2a785489503 0x2ae62be8b64952f)) (q (w 0x14142de863b0b19 0x190231dc5ff0bf6 0x24342d44b198ce6 0x2f4e33f81ee96cb) (w 0xf125eac23504c1 0x18542ed443d887a 0x125c1d0854a8c2b 0x742814bdd86ea))) (q (q (w 0x16041e14be18036 0xfec207849697c7 0x60c5c34bef8df6 0x19440f782ad170f) (w 0x103c1fd4bf18cfe 0x2fd60c3880697e7 0x2f6a5bfc57716fd 0x2a3618784a9151a)) (q (w 0x2f6e11682d10559 0xd024b7c18312dd 0x135c2d34bf7869e 0x152c15a824697f3) (w 0x159c30c861b0736 0x121415a854a97f7 0x24ca5fec6190c36 0x18a424b49338c2e)))) (q (q (q (w 0x122c3154bff8a9a 0xadc5ff448b8a6a 0x187229ac9330c3a 0x14dc15a862b0906) (w 0x91c5fe848b0a6a 0x2fc5fd84610ec2 0x2edc2e885b70b6a 0x1532241c5d112ee)) (q (w 0x1d821cec547073a 0x15041ba862b0866 0x19da245cbb70b6a 0x14d63ea8637041a) (w 0x150603c80690ed9 0x133c051880b0a6a 0x153c1d287a70ec2 0x141431585450866))) (q (q (w 0x6dc2da8bb70626 0x150229ac3550362 0x1e7233bc0650142 0x232440887f9154e) (w 0x1f5410681f10cf2 0x1db402f815e8edb 0xecc234895d0196 0x125c1d180a28edb)) (q (w 0x2fc1e9876d0ec2 0x6dc0d886770b6e 0x16d45db83550626 0x24ce43a87e68edb) (w 0x7d23b6c7a70eda 0x61c3188bfb8cfa 0x1edc3ed8815104e 0x1e9c33b83b30eda))))) (q (q (q (q (w 0x18a42be81b1036e 0xad4180848b0a6a 0x120c0dd81cd0572 0x6c45db83130bea) (w 0x16d405f8355048e 0xc1c176448b8b6e 0x61c454453582c2 0xe841d285348cef)) (q (w 0x22a65fa87b28edb 0x152c1cd839f0a69 0x1d8423480cb0eda 0x17d42418bdd057e) (w 0x16dc05f82470362 0xd54189839d0c52 0x10b229ac5b5176e 0x17c051476d81c6))) (q (q (w 0x12c046813d17eb 0x2ffe43d87d497fb 0x16d405f8bfd0142 0x28c5ff4bfd8b6e) (w 0xdd42a583a51803 0xc042be81b717fa 0x2fc1238535056e 0x15fc2fa81b10b6e)) (q (w 0xd54189848b073a 0x11c2245c5b5176e 0x14d61868471853e 0xec403280f90049) (w 0xc7421586df0d96 0x201c3f387f508a2 0xe041bd800b034e 0x17d605f83d306b6)))) (q (q (q (w 0x1e9a36fc9f30fcd 0x1a543d98bfd9226 0xc7421586e38dc6 0x201c36f87f508a2) (w 0x17d454886290afe 0x11c41a7846d06ae 0x8ac24183ef0a6a 0xecc13b8bb707a6)) (q (w 0x16dc2da848b0bf2 0x2044317875a88e3 0x201c5fe864b1016 0x10cc315857f0f66) (w 0x9dc1d984710ec2 0x8ac241848b0bf2 0x11c65db85b70b6a 0x1d84267851b1641))) (q (q (w 0x16d450f857b0866 0x17e2238c471176e 0x148c477848b835a 0x10cc3b08ad10626) (w 0x2edc2388a430ae6 0x18dc41344718b6a 0x11c623889768a6b 0x17d61ce85710a8d)) (q (w 0xb344a7c94f0c4d 0x2c8603c87ce9523 0x7f40fd804b1529 0x300e15f8bcd152b) (w 0x187c30d841b0bb1 0x16dc53385dc980b 0x30262bc81fa980f 0x126a605c5790b31)))))) (q (q (q (q (q (w 0xce40124c0d817e 0x3046572833c981f 0x13ea609c4df0a05 0x69c0fd4c1589be) (w 0xc542814c17835a 0x306e20783f89833 0x75c1d085790ad9 0x7e260ec61d0c36)) (q (w 0x166260fc1ad034e 0x158c2ca4c218aee 0x309638184da9847 0xfcc3a94c278c92) (w 0x126c4d483869853 0x30ae0ce8274870f 0x1402616c57f0709 0x16fc3bc4c2f8af6))) (q (q (w 0x15d427047798efa 0x174430d4c318ae6 0x30d61d0856c9867 0x30de042802d0141) (w 0x218a616c1cd1859 0x7342a648638afe 0x29e62de8a789873 0x1f9c61dc8751015)) (q (w 0x30fe1e687e6987b 0xc1a4a6c3551299 0x30d430e4c418536 0x280407a4c438c36) (w 0x64c5dc4c458892 0x312603e800a988f 0x85c0c9808103f1 0x6400f81fe9897)))) (q (q (q (w 0x9b43128629189b 0x6ac2fc4c4f84e6 0x176c20b88b698a3 0xe5443f441798a2) (w 0x182c30481e104a6 0x125a43fc62f0b1a 0x314e1c088b7826a 0x31560ff804d03b1)) (q (w 0x315e0d681a7182e 0x83462cc5070b19 0x31762d784e298b7 0x2ed262fc02f021d) (w 0xb8c1804c6185ca 0x25462ba895098c7 0x319628985750b29 0x1662633c29b18c5))) (q (q (w 0xd8423f4c698a3e 0x31b609b849498d7 0xff455e8007067d 0x31c60e2852e98df) (w 0x1af61aa834f0d79 0x1bca639c51b09f5 0x14c0a14c758cfe 0xefe1e083be98ef)) (q (w 0x1f521e0c8cf1021 0xa4413648a19142 0x135c425875c98f3 0x31ee14885fe9097) (w 0x31f640784570f15 0x1fd263fc21513c1 0x160c46c4c8198fa 0x111c1a88a1291b3))))) (q (q (q (q (w 0x321627085ba9907 0x932643c04d03f5 0x3226139826d016e 0x17a2645c57f0c55) (w 0x3b408a4945928a 0x321c0ff4c8d8052 0xc341c483c2990f 0x32462c1862a991f)) (q (w 0x29da649c29d13d9 0x106c30a4a77886e 0x2b462b98ad08c2b 0x295a45fc57f117d) (w 0x13444b04a578aea 0x29562688a5492c3 0x2d1a51cc4c51471 0x13444984b478afa))) (q (q (w 0x263e268898e9263 0x2562351c62d0d45 0x13243b649598c5e 0x1db62608b808993) (w 0x308a5c0c5831795 0x16044b34bcb8ae6 0x308e0798c2a92cf 0x2a9a443c4c3110d)) (q (w 0x130c53a4aa7898a 0x20ee268883a94eb 0x249a5a8c4d116a1 0x18cc62d492785de) (w 0x1d4626187509857 0x21424bec58112f9 0x18b44d848518c66 0x1c5e26187169363)))) (q (q (q (w 0x2a92532c30d14c9 0x15e43154aa58afa 0x132e26586fe98b7 0x23a31dc62f0c75) (w 0x3ea046c08d000a 0x2692047c0f9000e 0x15dc49840f9899e 0x13062608b8281f7)) (q (w 0x2b7a37fc46516a1 0x133c53249318c66 0x1d2e261874a934b 0x1b2241fc57b107d) (w 0x133c55246c9898e 0x23ee26888fa94cb 0x1d52548c6311521 0x131c38d47558c5a))) (q (q (w 0x18fc32a807a8e37 0x195617185dc80f7 0x1662552c0191559 0x135c2754aad843e) (w 0x2d461bd8bbe95bf 0x11325c1cc5503f5 0x641394c55867e 0x325e02a83c2992b)) (q (w 0x32663f783cd0ef5 0xa2633186970511 0x1a5e40d85071051 0x143a64dc4d11181) (w 0x694644450f95b2 0x204c283881e95b3 0x30466088502993b 0x1fd264fc37d177d))))))))) (q (q (q (q (q (q (q (q (w 0x2034650c7f90eda 0x32961b084809947 0x280a653c3610a65 0x2d409e4a0386f6) (w 0x32ae1d280629953 0xaf2656c12f0579 0x88c4a44caf816a 0x32c6077826e9293)) (q (w 0x301a659c5730b2d 0x13444b54cb58482 0x301c0cc84e0996f 0x166265cc2411616) (w 0x6945854cbb8a42 0x1df41e687f0997b 0x209c2df8822879b 0x1a9633386a4997f))) (q (q (w 0xa6c660c2150601 0x331626b8a169987 0xf0a663c41b12e1 0x141c2f441f783ee) (w 0x4e460682bc9993 0x7342bf8c02981b 0x333605e85ba9997 0x2802667c4cf0935)) (q (w 0x4dc24b4cd187de 0x15e410f81fc99a7 0x335e040820099ab 0x2cb62a48b2d0a95) (w 0x9ba66cc0b50585 0x336e1208b0b003e 0x1124227834f12c9 0x337e1e486b699bb)))) (q (q (q (w 0x1762243c48707f1 0x17666218c0516fa 0x1384483833b0a01 0x301600d8c9496fb) (w 0x9ba64ac35b0935 0x67c1364ce181e2 0x339615a830099c7 0x1a8a673c1991821)) (q (w 0x18323a7c62d0e9e 0x1d3453cc47d14f2 0x33a643686530de2 0x166263dcb9b18f5) (w 0x33b61118ceb8a2e 0x17fa677c1391529 0x146c5ccc5f91732 0x11542f34cf18536))) (q (q (w 0x2ea63168a9d1752 0xa0c22b80d70d15 0x33ce11a82628d17 0x33d643686cd0761) (w 0x33de149819104e5 0x1fa63f481870f59 0x21e267cc11b0f35 0x169a49dc1c51276)) (q (w 0x1cbe26b8c710e5e 0x1cb40f74cfb846a 0x17442fc472d8b4e 0x1f9c1b087f899fb) (w 0x33e60948cf899ff 0x61c638894304c1 0x2a624a1c23509ae 0xd242888393080a))))) (q (q (q (q (w 0x13bc29985ab0b4e 0x135c0e2894309d6 0x243434889391092 0x61c11a82610d1a) (w 0x24962b989248d1b 0x1e1a4a1c2e30c35 0x19323c3c0e301a6 0x114030464d830e)) (q (w 0x1eba54cc16702c6 0x1e1e3c3878101aa 0x1ebe0c380d30f19 0x189a680c35b0a61) (w 0x61c40c4bd397a6 0x337424a4d038f72 0x341626683ef1352 0x1d72683c3950d5d))) (q (q (w 0x1e41d84d098c5e 0x38c1324d0b863a 0x7bc01c88de9a1b 0x69410048df83e6) (w 0x13ac2de89909a1f 0x192c38485e90d06 0xd6c4f849918e86 0x27c618e8d0b09de)) (q (w 0x99a688c19704e5 0x9540c04d138466 0x3a4076800a9a2b 0x34661d9886c9a2f) (w 0x1e7268dc0790fcd 0x5ec3c54d1d82ee 0x348603686449a3f 0x1fd2651c6e11945)))) (q (q (q (w 0x2a02691c4cd01c6 0x16f458d4a8187b6 0x1ed40c388129637 0x1b9a692c1f310f2) (w 0x154463846e78c62 0x27c0d7809a9a4f 0x34ae12085b89a53 0x34b6483853f03ad)) (q (w 0x2d4244dc89b08fd 0x64c0ff4b518afa 0x213e42785e89a5f 0x3182538c2d914e1) (w 0xe40e44d31839a 0x34d61c0854c9a67 0x34ce0f78d3303e5 0x34de0d180eb04e5))) (q (q (w 0x182a69cc59d1911 0x16322f0c58d0bc2 0x27d2303c5e90c0e 0x20c47949f586fa) (w 0x34ee0e781fc91e7 0x14ba474c07d11d1 0xdec5e24d3d9272 0x2f865f08c109a7f)) (q (w 0x31ca6a0c1250c71 0x2e443134c73832a 0x350e1d98a909723 0x17a430585050ead) (w 0x15941b885488eaf 0x351e4758c089a8b 0xfe26a4c1690d59 0x29e26a5c5bb14ce)))))) (q (q (q (q (q (w 0x7ea53cc8af1192 0x8544fe4d4d8306 0x145628a85989a9f 0x2f2a6a8c0df0c71) (w 0x31407e4d538a2e 0x355e64089ae9aab 0xc4a6acc2a70d59 0x10142e74d5b9976)) (q (w 0x147c59185fe9abb 0x13626afc29f0ad2 0x14742cc4d618e06 0x6ec6a68bd49ac7) (w 0xecc6ab4d4d8d2a 0x35962e8861c9aaf 0x315a6b3c23513f1 0x2f2e0da85791796))) (q (q (w 0x16f46b4c6331991 0x35b629186009ad7 0xdec4978921177d 0x13bc1a485109adf) (w 0x9740f7434989d6 0x18c4313867f0dce 0xe8418945119522 0x2422548c59711de)) (q (w 0x30826b8c0d901be 0x80c4fe4d73844e 0x1b403989089aeb 0x7d40b782669aef) (w 0x35060908d409af3 0xb546bdc1850c82 0x27ec1568bdb1af2 0x189c32886950cfe)))) (q (q (q (w 0x354606c8d509afb 0x35fe0de81c31311 0x32ca4a7c1c5129d 0x35742d54d818ac6) (w 0x1cf426c8d5d8b4e 0x360e32086490cd2 0x35ba6c2c4df0905 0x146c5c54d6f8afa)) (q (w 0x361e05f82469717 0x7ba690c0731a41 0x34843804d89837a 0x175430e4d8b89b6) (w 0x363e13b8a9e9b1b 0x30d66198c351ac9 0x13fa548c4151521 0x2f52617cc2f09ca))) (q (q (w 0x137c608482f905e 0x364e10f85969b23 0x18926cac1c50559 0x23d41368c87189a) (w 0x8645e54c4d833e 0x313e6438c4e9797 0x14ba6cbc4d70b55 0x33f25d8c2a51762)) (q (w 0xd545584d998362 0x366e45a8cfd1aca 0x9c2511c1b51445 0x10242e642718306) (w 0x15822e6c5e90bda 0xd6c1df4561956e 0x25464a88ab2956f 0xa5c28c846d0bfd))))) (q (q (q (q (w 0x1d644a085329567 0xc642744d9d89ae 0x24fe1b0893e9b3f 0x21e26d0c1911911) (w 0x1c8a34dc1c50d36 0x1a1c11e472387b6 0x1a1e0e58af4847b 0x4b257ac5171841)) (q (w 0xefa096c63f0cae 0x2240ff465780a6 0x29e653c880c9b47 0x60c0f581ff0f4d) (w 0xefa0f5c20300ca 0x24b43134da5862a 0xb7635282dc925b 0x31a248bc31d122d))) (q (q (w 0xb40894da7844a 0x34be10b8d2e9b53 0xbb60e682ed057d 0x80266bc1cd19ad) (w 0x295c40342018112 0x10b458d85a894af 0x1d6c13b86e111ee 0x140258dc6ad10da)) (q (w 0x18bc4054dab8a36 0x24545d187809b5b 0x24544ad87828f03 0x85c0c881fe922b) (w 0x24b60dd892c92b7 0x44a5d1c5d10ec1 0x15126d7c02d053e 0x1a43bb4b4b9696)))) (q (q (q (w 0x24b649682be9b63 0x2f326d9c6bb064d 0x36d6125800903ae 0x16526dbc9bd0575) (w 0x36e6314851f044a 0x164a6ddc45116ed 0x357c6dc45938a3e 0x15429e81d69b7b)) (q (w 0xaf430f86a70932 0x12c417281370c3a 0x14f45674dbf98c2 0x251c24c853d80aa) (w 0x4dc30e8d650c3e 0x251e63084b105ca 0x2b3e31483810a91 0x344614b80eb1a21))) (q (q (w 0xc744258d351011 0x2b340c1880709c6 0x3706406862904e6 0x296a6e1c20d1641) (w 0xcfc2254a5b883e 0x371e6de880a9b8b 0x9ca6e4c6290b2d 0x18a4149822511d6)) (q (w 0x372e0e1898691d7 0x32226e6c22b13f1 0x6942ca4dcf8332 0x374e15481f09ba3) (w 0x36141638d831019 0x61c6bf8807055e 0x20440de88090f66 0x3bc5194dd58bbe))))))) (q (q (q (q (q (q (w 0x2a519c1831baa 0x37561208cdb1176 0x1ec63f980e30f61 0xafa3f9c1230d5d) (w 0x17c04d4ba19742 0x375e0168b771646 0x2626ecc1b10141 0x303a6edc02d034a)) (q (w 0x9c07580830346 0x16403f809a981f 0xb0c0268dda9bbb 0x376e02c82411616) (w 0x26a6efc0590145 0x2e6c5994de1809a 0xa5c01680470362 0x1400381429737))) (q (q (w 0x379602f81609bc7 0x17fa6f3c2030145 0x17fa28ec3130a3a 0x12c4e94de98a3e) (w 0x133c6f1814318ee 0x21be05d886e93a7 0x28a63bc0c90625 0x3240b04de3805e)) (q (w 0x148c3604deb8956 0xa5c59185ff0bf6 0x22d40d58c889bdb 0x6ac67e4def8bfe) (w 0x9bc139824d1be3 0x2c02e8161020a 0x12d414b8def13d6 0x9cc0d4810c9be7)))) (q (q (q (w 0xa5c6f980c501ce 0x37b44f588991be7 0xca61a283289beb 0xd1613088ff03e9) (w 0xaca47fc2931671 0x24b24b7c1ef12de 0xbd4179879d026e 0x133c3f3807902ee)) (q (w 0x34a2496c2c50f4e 0x20c6eb4b3980b2 0x61c097800b100e 0x8ac13282bd1176) (w 0x38c31386ad0d2a 0x2c03f8b389baf 0x37de14b8d1111da 0xbc43ce8dd70f66))) (q (q (w 0x134c0bb887b05ea 0x1fd43d382c5125a 0x127c22f42f5901e 0x1324218847d068e) (w 0x38c36c8d2107ba 0x1b661a68b5e88bf 0x163430584a1093e 0x117c0b8492d8c1e)) (q (w 0x19cc6998185175e 0x15742a881810c82 0x11443b6445f81c6 0x9e422f863b125a) (w 0x193c071820d05f6 0x1aac43686f10dc2 0x1d3439086270cfe 0x369c405445f8ca6))))) (q (q (q (q (w 0xa8c07f862908be 0x1fd43d3880f0ff2 0xaec0dd8bd288bf 0xbec58d822b04ba) (w 0x202c406820d07b6 0x204444f8dbd1b36 0x189c355829f08be 0x203c15187a70ff2)) (q (w 0x132222fc7f501c6 0x4b4055863b9b76 0x7c44038185007a 0x1b84151867703e6) (w 0x193c0b886270cfe 0x201a055c0e310da 0x34344058187138e 0x2ac10182f7041a))) (q (q (w 0x1f9c03c86270d2a 0x1e9c22f8475099e 0x5dc3ce887b101e 0x18dc6e340ab8fea) (w 0x1ecc05588a108bf 0x2ae43d82f5101e 0x239445081051b81 0x2e6c2ed85fb1646)) (q (w 0x2c02c8ddb1bd6 0x1f9c4a3813713d6 0xa5c4768df709a6 0x5dc43d879d0156) (w 0x2bd2055c7f5101e 0x8fc65642f5844a 0x2a339caf70016 0x3082472c8bb14b2)))) (q (q (q (w 0x2ac4496c2250a42 0x16fc408861d128f 0x239411585a90b7a 0x23b46ea880d07b6) (w 0x36da472c7f90fea 0xce428183bf0a86 0x4bc0b8800b00ca 0x22ec15e82bb0232)) (q (w 0x5dc3ce8629058a 0xbd440548bb8456 0x201c45d82fb041a 0x1a546868183030e) (w 0x189c356864f0d56 0x18d43d384d310da 0x1fd43d980e310f6 0x834675880a85eb))) (q (q (w 0xb1440382fb0406 0x8ac68682bd030e 0x189c35686ab0d2a 0x197407182f5026e) (w 0x177c3d386290f66 0x1e743fa80ab0c6a 0x186c40842f582ee 0x17a4303854f0b7a)) (q (w 0x177c403883518b2 0x4bc0054607858a 0x10c24e3c1331177 0xf6c0c1816d1832) (w 0x203427281ef03e2 0xaf415f82410376 0x18a46078673138e 0x2392339c4cf0ff2)))))) (q (q (q (q (q (w 0x181c40584cf0526 0xb1417882f30ce6 0x189c33f886d0dc2 0x23dc32987410e42) (w 0x5dc3ce887b0eb6 0x2ac31a87a705ea 0x377400546078fea 0x23b44f58673805a)) (q (w 0x1aac10682fb04ee 0x5dc3ce887b0c4e 0x282472c6350f4e 0xb4112800b00fe) (w 0x202c14988ed13d6 0x21ec055860711ca 0xbcc5d0460785ea 0x339c40348e5858a))) (q (q (w 0x2b8c1ad84e51a16 0xfec3a7849d0932 0x1646ed8deb101a 0xa4c4f588ed0016) (w 0x189c366867f11ca 0x4dc03c881110da 0x181c26987e71b7e 0x5dc43d879d05ea)) (q (w 0x18a405585df0c6a 0x366a055c7f50f4e 0x158c40442f5853e 0x1a3e34782668c0f) (w 0x8cc1168d7702e1 0x2e444fc864f037a 0xb343188ae390da 0x1fe409487a715eb)))) (q (q (q (w 0x2c6a57bc7b3099e 0xbd440683db046a 0x1fe46de880b0c6e 0x261a17ac0e3099e) (w 0x35fc5c88b1b8592 0x5c4686807300da 0x189c356864f0d2a 0xbd4469865d10da)) (q (w 0x38c43d8af71022 0x4a43fa87a70f66 0x2ac3e184cf0ff2 0x2c40cc89d285eb) (w 0x187c1d28c891be6 0x366c6f6830d096a 0x39c6a549d3852e 0x13dc1a04b9b84de))) (q (q (w 0x26c2a683bf005e 0x2c032805906fe 0x9bc06780e702e2 0x13de3148a5904da) (w 0x8ac32788090526 0x27e443681bb038a 0x18c4166854d9722 0x133c3fc81290f4e)) (q (w 0x2f4c5c382b294b3 0x30aa5d0c6270ca2 0x203c4038835128a 0x2e9c1bf800a928b) (w 0x24d423e437f8486 0x2e6a49ac3db0b52 0x24d440684df06fe 0xbc41528945181e))))) (q (q (q (q (w 0x133c3fc87f50c52 0xdfe0e288090376 0x39c08389dd0015 0x25bc5d0806501d6) (w 0x194433f81c510f2 0x373427b49358c4e 0x193c5d081bb06fe 0x23dc3a0886d0de2)) (q (w 0x1c8449a88090eb6 0x4a443d820d0ca6 0xdfe14984cf0ff2 0x71449a82f31721) (w 0x20241128d80926b 0x234c1bf880b126a 0x21ec52c881113a6 0x1fe409487a705ea))) (q (q (w 0x347405587c3099e 0x202c31b8ae285eb 0x1fe409487a71b7a 0x234c571437f899e) (w 0x21ec57b881106fe 0x133c3fc81290f4e 0xbd416280ab0f86 0xdfe3fa87b301c6)) (q (w 0x71411584f71011 0x2e444fc864f0376 0x1fe409488a110da 0x2fb227bc2c5099e) (w 0x37cc02f8d2910de 0xa5c27b8ded13d6 0x153227bc7c30f4e 0xb143d384f711a6)))) (q (q (q (w 0x4a417a837f10f6 0x2ac3e184cf0ff2 0x6f46bd42f59a3a 0x14441bfc1f304f2) (w 0x262435644f78dce 0x13dc17b82051a1a 0x2bd433f8695024a 0x38c45088110c4e)) (q (w 0x360c0de81f089ef 0x9e433f88f7129e 0x189c3ad867705e2 0x8d431b820d0d5a) (w 0x35946af880d1016 0x144630f86030bbe 0x61417d8205130d 0x5c468681251ab2))) (q (q (w 0x1ab432786ab0d2a 0x234c32e886d0c4e 0x7c22a6c7b301c6 0x19fc0b882fb06fe) (w 0x21b4313864f0d56 0x36f44058637041a 0x12c42a68511058a 0x5dc43d879d09ee)) (q (w 0xdfe03c87b301c6 0x2b3c0b2854f1681 0x3ac312889900b2 0x20240c1826d04e6) (w 0x2fc443c81f30376 0x21c40b844f78cfe 0x1446436864f13f2 0x13da2a6c62913e1)))))))) (q (q (q (q (q (q (q (w 0xb34373827705d6 0x1d3431387c31022 0x7d227bc8a10ca6 0x7144a7886f970e) (w 0xab2438c6270cfe 0x17c63b486f90de 0x1454588816502c6 0x6ec0f4854d100e)) (q (w 0x464438880910de 0x1b3403c86290a22 0x189c328867f10da 0xa4c101875d1092) (w 0x202c3e188a105d6 0x204416684f7041a 0x134c3f3837f00f2 0x1fd405587c305ea))) (q (q (w 0x5dc3ce887b0f4e 0x114406788fe89ef 0x16f415489af02e2 0xbc4179861d03e2) (w 0x193c43d87a7058a 0xaa6313867f10da 0xe044038ba70499 0x3ac07386250312)) (q (w 0x144413682730242 0x6ec0e181bd0306 0x7cc13b82851012 0x18a417d887903e2) (w 0x189c33f86ab0f86 0x354c2a688068313 0x21bc40481bb03d2 0x834405829310e2)))) (q (q (q (w 0x212415481890406 0x1d74366867f0ca2 0x234c407886d0c4e 0x1e427b8df50962) (w 0xbd426987e706fe 0x1e9c3fa80ab0f86 0xec2055c1770f3a 0x5c46a883630652)) (q (w 0x190408c86bf0313 0xb6416d88e514e2 0x15740c0424d80f2 0x16f44058baf0c16) (w 0x222c2fd851302e2 0x1974493827904be 0x61412682fb04ee 0x1aac33f874d03e6))) (q (q (w 0x189c329864f0d9a 0x13343fc842310da 0x1e433b88071022 0x13443f387b31142) (w 0x36ba126c7a70156 0x8ac0dd82c3029e 0x9840fa8345019e 0x2ddc403818704ca)) (q (w 0x189c34a867f08d2 0xb4600414f8f4e 0x8ac0dd82c302a2 0x1e434181f5068a) (w 0x5dc3ce84d10fce 0xb6e26a8c188553 0x18a467f85330762 0x2ebc0c442f58fce))))) (q (q (q (q (w 0x1e45d98bad0d72 0x6242e487568313 0x203c1548185030e 0xbcc17b879d029e) (w 0x1a543a0874d02ee 0x194c32786cd0cfe 0x202c3b8886d0c4e 0x934101820d0416)) (q (w 0x108c31488a11022 0x1f9c03c84cd0ff2 0x1ecc3d380ab09a2 0x6260c38a56829f) (w 0x16cc40784690895 0xb7412b824b0bd2 0x140c17d850503ba 0x3b419d825f0a02))) (q (q (w 0xaec08c89c702e2 0x6ec0c182bf179a 0x19fc3a081f103e6 0x194c403864f0d56) (w 0x18a433b886d0c4e 0x1f0c26887e700f2 0x9363ce889f0f66 0x21ec126845f11a5)) (q (w 0x181a126c60302ee 0x227c403895105ea 0x1e740c1818703d2 0x1a5449c81770552) (w 0x189c3ae86cd0cfe 0x234c407865d10da 0x82c40587711b7a 0x180c1268203041a)))) (q (q (q (w 0x1e426687b3029e 0x1e9c05584d10fce 0x147c405414f8f86 0x234c31b82971116) (w 0x7cc0c189e8849b 0x13443f3867d00f2 0x93407787a704af 0x222a12fc0ab029e)) (q (w 0x3bc47542a98a3e 0x202c105877105eb 0x2ac3d3825f041a 0x69c27d414f829e) (w 0x2dda12fc629036a 0x1974373432988d2 0x1ecc33b88070652 0x1f9c03c88111142))) (q (q (w 0x1e9c055814f09a2 0x1b9c13b85108653 0x1f9c03c8811059a 0x13343fc812909a2) (w 0x228405583290f4e 0x37c6e54329829e 0x2bd41a2cb9113f2 0x1eca1bfc205059a)) (q (w 0x1dc41bf82f585ea 0xca4106820b1016 0x4a43d388a11022 0x2ac26687f9029e) (w 0x153c67f893a8653 0xdfe6c28c331012 0xb1c22fc1c31211 0x7c406c80df0592)))))) (q (q (q (q (q (w 0x1aac33f817105f6 0x197443686270c9e 0x28cc0f944f78f66 0x19fc32888f7038a) (w 0x8d4313875b13f6 0x201c27b837f101a 0x13443f380790cee 0x180c26687f90252)) (q (w 0xbe4417437f8f66 0x357c619880d0312 0xdfc46986371016 0x1ecc26887e700f2) (w 0x201c6c2880c8313 0x1ecc33b84f71ace 0x202a17cc69b1012 0x234c31b8469166e))) (q (q (w 0xb1434d880905f2 0x13443f380790312 0x62626687f90252 0x62412680ef04ad) (w 0xca4055814f0f4e 0x5c417983448313 0x4a403c886d0c9e 0x36f446982f5040a)) (q (w 0x13343fc84d10fce 0x82c3b8820d1016 0x2ac0a783290312 0xb408640ab8f4e) (w 0x6263148be0829f 0x37a2105c6290709 0xa043f7424d853e 0x146c2fc42578f5a)))) (q (q (q (w 0x32408842f5853e 0xf6c2d542f988d6 0x19404f4329846a 0x317462843458406) (w 0x16d46c385b686ff 0x2c8c02d8098870b 0x159c5a544f78212 0x22c414545118626)) (q (w 0xd6c24e84988517 0x15361128bfe8a27 0x9ca2aec3d70d5d 0x7145184417882e) (w 0xaae15581f48c0f 0x1a0e09383670901 0x1f5234dc2430015 0x61c56f40ab8156))) (q (q (w 0x1b9e1708b628d73 0x13ea3abc299112d 0x884499482f834a 0x21c64fe880b10df) (w 0x1efa458c0ab0eae 0x279438348e580f2 0xa3c4f688eb8f3a 0x5d43ce49358156)) (q (w 0x25461708304928b 0x1dc24b7c0e315e1 0xa644ef8989928a 0x27a605589e513a7) (w 0x1e740b882e11079 0x21b40ba864f0606 0xc1c111880b0c5e 0x20443b880e300d2))))) (q (q (q (q (w 0x27a43d987f50ff2 0x2ac3d3829913ca 0x27c645884cf09a2 0x5c2518c9df11d5) (w 0x1a4067822b0cb2 0x6943b8827304da 0x1f0c162812913ca 0xa3c4f68303060e)) (q (w 0x2a2c1158a788cb3 0x227446488af0e6e 0x1f0a39bc75905ae 0x239c4788737126a) (w 0x1fe440886590f3a 0x27a43d389f1099e 0x1c1a39bc0ab1162 0x19643ce828f15a6))) (q (q (w 0x1cdc317880b0ff2 0x27c44f487a71022 0x2ae05588b1099e 0x19663148b3b1441) (w 0x31ea383c2211881 0x1cde0d281b11616 0x107406548b1851a 0x1d8220ec15f02ca)) (q (w 0x644c948e7976e 0xaf45468b94926b 0x27a609b84b118da 0x27c63e681291009) (w 0x2082519c37d10a9 0x113252bc7cd038a 0x6941394a59866a 0x602545cc6314f3)))) (q (q (q (w 0x4743e04a8d8412 0x2b6418347958f2a 0x207465f8bf88f83 0x3bc56648239046) (w 0x2b3e2a889e6959b 0x2a569c2e105fd 0xdf40054ad983a2 0x2ae25f80aa95c7)) (q (w 0x276225fc4cd19a1 0x15ec5d349d98aea 0x2476267891c95eb 0x218228ac5750a29) (w 0x15f46a248618afa 0x8062c2820095ef 0x196259bc5771b4d 0x131434146598a36))) (q (q (w 0x1a0e05b8cae898b 0x305a263c4c71a15 0x160c6264b3b920e 0x2d2e3198c589683) (w 0x37ba5b1c629189d 0xa4463d4b87852a 0x27a617289e8972b 0x2c025cdc4c319e9)) (q (w 0x15f448e4b018c6e 0x2e862bf8cd6923b 0x2052261c4c318d5 0x1222411c8251046) (w 0x125a244caa5003a 0x8844f04ae395c6 0x2ece2a88808974f 0x1f9c3fc8cff0d91))))))) (q (q (q (q (q (q (w 0x2f3650f88068d93 0x303e52189f31879 0x1e2c06a8ca310d9 0x1d9206ac7f51902) (w 0x23c43a7476582f2 0x3066407880d1022 0x31363be81750f45 0x2aa416282e11831)) (q (w 0x8c45d44aa981aa 0x4a4305849f13f2 0x1fe43e185bf0e9e 0x1fd440688111016) (w 0x194c3a68741101e 0xa3c5548303058a 0x27b43ce40d581aa 0x1e2c6ab827702e6))) (q (q (w 0x299461f4aa9901e 0x20243b88a1f09c6 0xb143058551174e 0x1d34554828f0606) (w 0x204440585bf0ca6 0x2aa606a880f101a 0x201a5d4c2e11769 0x26c442882771b9e)) (q (w 0x20444058c810b7e 0x2ed64068aa9101e 0x373c2718a651879 0x182c2a88809174e) (w 0x1d34408880b0b7e 0x35418182c50ca6 0x203c5da828f1552 0x5cc3b240d5901a)))) (q (q (q (w 0x278c06a47278e4e 0xc1c0d88b9481ab 0x1fea06ac0d50522 0x1d96217876d063a) (w 0x5e63bb81790f1d 0x35418182e30f81 0x220461340d5851a 0x1f0a440c5511a4e)) (q (w 0x28741158809129e 0xbf465e82c5034a 0x303a06ac0d51332 0x3564f080d5174e) (w 0x1e3217ec23f0015 0x1e4a3fbc7f708ae 0x7342fa49e18b7e 0x8541834a1d8afe))) (q (q (w 0x2e5663f87a69553 0x2e525dac2e11319 0x5d43bb4b9581aa 0x30664838c06981f) (w 0x1e463c881730f41 0x20442df8835109d 0x213e46b878a8f43 0x203a46bc30305c2)) (q (w 0x9dc406880b0f42 0x83c3b947a191ae 0x32f418348d7902a 0x125a3d0c7a1051a) (w 0x69418342b7856e 0xa3c0778273184f 0x29e23d0cb950f42 0x1afc1924a7981de))))) (q (q (q (q (w 0xa343d087c0864b 0x15444c28b4a8d7f 0x261454f8bf08f83 0x202252bc7cd14ae) (w 0x1c843138a570f82 0x2aa43d347c18ca6 0x2fc23e0c7a10f82 0x22060e2888105aa)) (q (w 0x80c44082150f4d 0x24e43a683070b3a 0x204c68486270ca6 0x1e843e0881b0f8a) (w 0x7145f846bf8d7e 0x1f02440c7a70f83 0x80c10a87a7153e 0xc1c3e48627103a))) (q (q (w 0x1afe14687a10d7e 0x2aa416282031101 0x1f2c3138303060e 0x1e8435f881f051a) (w 0x15fc0fb85488d7f 0x1e8654e887e83ef 0x5e23e0c86f060d 0xc1c53c87c10442)) (q (w 0x1afc5ca89f3051a 0x1f061f784908d7f 0x2b34536893302f1 0x21be56d83128f97) (w 0x5e435f8a6d1265 0x2e5435f87cb051e 0x63a0bcc9e3174e 0x198c11d86710002)))) (q (q (q (w 0x8ee1158606831f 0xb9c53c82210e4d 0x3540bc8303060e 0x35663f828d0f4e) (w 0x33820bcc2e31331 0x644643428f847e 0x19c603e8d3a8cc7 0x1afe0f78dc303e9)) (q (w 0x264a393c2411831 0x2ae23e5c241109a 0x4d45a7487f80fe 0x64460f8b0a9103) (w 0x9040e582c30096 0x266622183be9267 0xc4a52bc2931b51 0xaf253cc32b1146))) (q (q (w 0x3140864a9f85fa 0x34d2566c02d1573 0xb0a56dc57f039e 0x12525cac1cd047e) (w 0xb9454f4bf18962 0x1f4c65287ce9833 0xbc04d4c1f8fb2 0x2cf61218b3c987f)) (q (w 0x1fb2338c57f0ce1 0x103462a47ed863a 0x20ca627c3fd061e 0xf6c6cb483380aa) (w 0x2e565ca800a98ab 0x1f5c3ee884b0fb1 0x10bc3f6881698b3 0x313c3a947ed8eda)))))) (q (q (q (q (q (w 0x313e38f8312902f 0x7ea331c2190cc5 0x245f74c5d8322 0x2a7e54f82bf00aa) (w 0x31ae18982191975 0x31ee1a783530225 0xc6290803106b1 0x26a651c0bb1999)) (q (w 0x16403f8ca5805a 0x32be1bb8b4e995b 0x12da653c4d7194d 0x21466a4cbb933e) (w 0x334604283c4999b 0x27d22aec3df0ab9 0x5ec3c249f58aee 0x33860d681fe99af))) (q (q (w 0x1222673c48f077d 0xfcc2dd4489800e 0x2fba685c24319eb 0x125a5f7c0090276) (w 0xcfa699c3770276 0x8340f9435186a2 0x2dd65ba800a9a6b 0x373a69dc20d0b19)) (q (w 0xdf45f74a239446 0x2e5e5cb858c9a8b 0x25da242c485077d 0x10344dd4cc7998e) (w 0x355e22b87849aa7 0x35662cc81af06b1 0xc0a6afc1cb1279 0x158c5244d778536)))) (q (q (q (w 0x33cc462870a9af7 0x36161d98652918b 0x209a48ac9150f55 0xe0a6c3c6330c5a) (w 0x1d2426143838736 0x7400c844c9b2f 0x18b431788249b37 0xecc094847c9b4f)) (q (w 0x36be394878a9b53 0x1f526ddc0790ced 0x1ba44ac4dbd9a3e 0x202467f82cd1472) (w 0x1ba63ea880b0ff2 0x1e0e3cb81730f05 0x28a3bfc17b0efd 0x37346744dbf8442))) (q (q (w 0xc3c25b4ce98766 0x88c6204dc1861a 0x371e0948ce89b87 0x373616688a1093a) (w 0x2fee1d9818717f5 0x9d613a80810d35 0x20fc26f83a11975 0x32ee6e687d48d37)) (q (w 0x365c4044dcd8ff2 0x36a26cbc3b30fce 0x21e26e7c3d30e92 0x8743b887a700d6) (w 0x37563f38203044e 0x291a6ebc51f0b35 0x282c2ca4ddb8742 0x33a41628a0c9bd3))))) (q (q (q (q (w 0x28360948dcd093a 0x37345068dc3119d 0x1c05b8dc4941b 0x37362ba8cec9b8b) (w 0xe841138bc90b35 0x28343fc4bc98746 0x2cce28f8b32941b 0x1f62506ca0d1021)) (q (w 0x232467484c3059a 0x33a448c83b30eb2 0x47c67449198252 0xb343ea42d785ae) (w 0x12746d38dc71bdb 0xf4c6d44def941a 0x33a4162898c9be7 0x37bc0948da7093a))) (q (q (w 0xf2c5804ce9941a 0x12743ac88af1bdf 0x369c1d982cd0fca 0x1fe26fac8030ffe) (w 0x37b43064ce999d2 0x1d6445789770b7a 0x37de1d98ce9093a 0x1f6a39fc0b70e7d)) (q (w 0x37dc6fcc62f0c62 0x25e46204a0d941a 0x33a450689798536 0x361c4144a0d9022) (w 0x1dfe0bb877e99d3 0x24625d9cbb31015 0x371a48cc7f91142 0x37d26c3cded1142)))) (q (q (q (w 0x246465d87d3148e 0x105425b83a1093a 0x11a46de4919941a 0x246650689191977) (w 0x29f26fbc2151881 0x1f9c4048361093a 0x2f246d74a7d8766 0x233c40584691bf7)) (q (w 0x12dc3fc8a7d0c5e 0x154449f48cf882a 0x24644678a0c94fb 0x5c4035817e919f) (w 0x199c32086611aa2 0x28e416882d506c6 0x23243278dc70252 0x1f9c3d9875910da))) (q (q (w 0x35407f82ef0ff2 0x51423983b30782 0x27c10d87a680d7 0x1ca40b8806500f2) (w 0x1ecc069886d0c9e 0x21d20bfc3b30252 0x1f9c521880b0e0e 0x12ec6e088cf00d6)) (q (w 0x246424e8a0d082a 0x2a4410f8bfe80d7 0x2ac314849d0dd2 0x10540358dc108e6) (w 0x37d43e942d5941a 0x353c16a8ddb1b0e 0x370424e84730156 0x283420a806b096e)))))))))) (q (q (q (q (q (w 0x19863838dae85ab 0x9ba374c3611385 0xdfe148827306fe 0x1e2c405862f02fd) (w 0x37ec1bf87f90fce 0x233c34d85451232 0xe841d182d508d2 0x10ec6e084b716c2)) (q (w 0x283420a806b0c52 0xccc439406b9022 0x47c165889a82ff 0x20243ce8cff038a) (w 0x34743ea42cb8766 0x202467f8a3885ab 0x1a6405b85ba86ff 0xdfa467c44910eb))) (q (q (w 0xecc4698749093a 0x23241bf47498ff2 0x127448cc3b30eb2 0x34760778cf6941b) (w 0x18a46c94d878156 0x314074810e9b8f 0x37ee07788fe9beb 0x137c1d08ac90971)) (q (w 0x373c4dc4dfd907e 0x1ac24e883f0c22 0xc345ab483f8766 0x2d5e2b18a469373) (w 0x293e1d98a4f0f39 0x26e424e8a1307a6 0x373e3a4806b1bfa 0x233a6f9cdf31589)))) (q (q (q (w 0x111c0778315146e 0x5ec1e9878b0892 0x37cc40588351b52 0x21b43ad86f10e12) (w 0x1f545588a1f100e 0x1ac151849d1b9e 0x234c3fc83b30e92 0x373e10682fa946f)) (q (w 0x926e3c5631b8d 0x345c19980810306 0x13540e7800b09d6 0x73e0178a490a92) (w 0x18442da83ab1431 0x371c4058835039e 0x36a451c83d306b6 0xbc6fa86f10e12))) (q (q (w 0x1e2c436875b0156 0x1f5441f817b100e 0x234c24e87f9101e 0x1d241898bff0fce) (w 0xb5425a84b30c52 0x73e1d9806b146e 0x73c1d5c5d112ed 0x294c2cd41cf80d6)) (q (w 0x20fe48f87a68e93 0x15ec26f83311451 0x2bcc562831290db 0x213a48fc5630ae6) (w 0x28660e788eb91d6 0x73c50c82e71319 0x88c6c041cf80d6 0x1e406981709433))))) (q (q (q (q (w 0xecc3d9878b0252 0xb2e16587d4946f 0x1af44058903100d 0x1e2c143891915de) (w 0x234c228880f0faa 0x2ac425a88410766 0x127403581cf05aa 0x158449f49198ff2)) (q (w 0xb4c16786ef1272 0xe3408f889b0986 0x12e43ce883f19fe 0x316c3d387e71012) (w 0x73c20a8603093a 0x47e1d9858900d6 0x11cc3af821d0155 0x47c31489b90972))) (q (q (w 0x47e48c81cf082a 0x1f9c1bf86eb146d 0x12744a48c5b0f4e 0x31d46ea42d385ce) (w 0xb4c31488ef06fe 0x12d440488410626 0x73c20a849d023e 0x283208fc06b1232)) (q (w 0x266a08fc11f11a2 0x13546cf42d39bb6 0x1d0438485b50d6a 0x194c3ad85bd080a) (w 0x20d41c683d310a2 0x37f425c8a4f100e 0x1144301859d093a 0x202c468880f082a)))) (q (q (q (w 0x73c08f87e705a6 0x2e5a1bfc3b300d6 0x9dc390861b0a9e 0x214448186530b7a) (w 0x2ac435e8807106a 0x2344405837f05ce 0x114408f880f05a6 0xecc0358919039e)) (q (w 0xb9c5608dae823f 0x47e08f87f885a7 0x213a1bfcb8b09c1 0x2ac40e7811f08d2) (w 0x1ac0e7811f08ca 0x20a431a87e080d7 0x17744e7411f9196 0x10163bf8782839f))) (q (w 0x1d2c4a085bd1479 0xecc1b08759159e 0x186e505859a8973 0x208231acda719d1) (w 0x1ad63f887a3110e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(24,72845750580096534981427345),(35,792727552393306248),(53,8966113035201688485947),(61,23575750664013640577925126),(70,113261375783055),(71,117659959230615),(85,14966702233),(88,990895282651816076),(106,9150584965792367902814),(124,129207314800838),(125,1085485721589465289),(143,138555109671041),(150,27202970889757340920266758),(159,119859250954395),(160,1076465869292830766),(167,828746454143238289),(188,139101174456503),(191,8191322754810601742471),(192,27112407084),(196,69823805015486530030190735),(199,34458149238030938830897191),(231,76171477315281166437671095),(245,130845172359183),(251,71335294326890695084089519),(256,932341341542989959),(261,71032730835103358228185226),(285,11585361481452877209647),(286,34456525915544701164929030),(294,136905372663961),(299,9150512902143969075257),(300,127243722429311588778786836),(303,127008761438393),(312,828762948696719399),(314,601694173906050288695307788426),(324,2361439976303886696472),(325,4427506839406015512600),(327,968376736571383955),(340,1121528812796313753),(341,91276076326414622486913038),(347,67103500542403733152555187),(357,4746623651378383267493345296343087),(361,1139543209829179544),(362,1573020),(363,73446966471072129072193565),(365,1071983716048068679),(366,4575067281746565627932),(374,76170997470230226033410202),(378,136905574113433),(380,9187437916593593720982),(382,842273747645841542),(388,12027736546106740891654),(389,216059672625224),(402,15052930516600733884422),(404,111829881506892948957519927),(418,79723988656143),(420,108816532174566936611143718),(424,1049465170840576134),(437,32039633624114613744893962),(447,1121530463339176129),(449,1053963823470985419),(450,1099011914909302966),(451,70730351788228314701971594),(462,1071985919098724522),(469,139104933011672),(473,95),(479,113813011087502),(480,16913465473),(486,1135020365459718257),(487,378345254753468432),(496,34458149440711615975153682),(500,999917329071677587),(514,12886179992),(523,9298280542510085759126),(526,6936682921528885657740),(528,73752592536779443454320793),(542,71939277598838493468090510),(559,17833574512392820748337158),(560,136903762043084),(568,9187577560622870315190),(577,9335174031210683580598),(578,8154447284910385840270),(579,8154424767462272884882),(580,73148203422956718444896391),(581,136905574121649),(594,3431499767861029175324),(604,601677549331117465749892587599),(605,138553297944732),(606,9335110969269954388122),(607,1094495120471548039),(608,12618090910408166268998),(609,12765628834750780792858),(610,1558304301049856011),(611,12322888959833657655343),(612,1540279456911474743),(613,38688983926947801589170246),(633,576949881964397217394233630870),(634,8523418201229513908434),(635,616559730283776518244101374091),(647,4427691511731091570732),(648,76473339799274552521515208),(649,986403777450582091),(650,132506654941360),(654,9187564034979037544632),(666,1135039056150757441),(670,130305953980587),(672,113259361722383),(678,16174809265),(686,34759827421229969580310534),(687,33853944816845430664527916),(688,4575296993366718709804),(713,136905372844268),(742,7627107077052457967525339045756980),(748,9335169527061636006076),(752,63145794043468081231188187460934246448),(762,9298240007917839073450),(763,9298280542513307295960),(771,11585037213481465954351),(778,134706416558269),(781,132506990420144),(784,76473708738656327737770163),(786,98416425255046),(787,28992077918),(794,138555110064257),(796,213856219643910),(797,103372345096015134195335223),(798,216055242899462),(799,218254266155014),(800,26038665260),(801,4206118886174890491922),(802,222652312666118),(803,224851335921670),(804,27447951404),(805,3449143),(806,31435871654542306642878486),(807,3514655),(808,3547451),(809,27717009502),(810,9150688559029829476539),(811,932353984919879819),(812,1121523315976691927),(813,2482463),(814,136352328237113),(815,3547423),(816,16711688344),(817,1085498364362350731),(818,26642645036),(819,26911080492),(820,3187043),(821,3187015),(822,8228094636420488282251),(823,3186983),(824,1058442681200550027),(825,7637659195779690143878),(827,38689426680315922522431502),(830,20335034462),(831,3547439),(833,103366643605651),(834,213310893555784),(835,846779546028187787),(836,3252597),(837,38690090808156164995727385),(838,2434173912501107104681488659439663),(839,16624574905800796888285198),(842,3547447),(843,9298276032309361516649),(844,8966135548799832473746),(845,76171292811814381706494158),(849,14020088512500852293692),(850,21273935916),(851,136355885244595),(853,3547457),(854,4722789852024635015190),(855,3099395317538511470598),(856,218258695880776),(857,3285347),(858,856730678146122925657738149979),(859,224306009833544),(860,108203104088588605979025455),(862,1094503917571219657),(863,91281500304216125042147366),(864,1139547611365736648),(867,3383631),(868,539804121051369032002596167694),(869,3481935),(870,3514703),(872,27506272503542194532073478),(874,34457559077345613054541842),(876,36272091640020210794725428),(878,3449175),(879,15772401742),(880,3514711),(881,12655286185361358127154),(883,106115422724249),(884,109412398870107956041179215),(888,3514715),(892,576509136654090295),(893,8191340772507713495179),(894,1824024375511933004),(895,9187568539678377894089),(898,3023207),(899,16711688337),(900,3449191),(901,11585073225236054728730),(904,3383659),(905,2973999),(907,32342381650910976496230442),(909,284758853980834210783664201807),(911,139104396099789),(913,111830250545370408986271794),(914,3481969),(915,76171477315288311585497263),(916,1179673),(917,13356577678601401155658),(918,287236849347309189185243791398),(919,287236849716500806075570077743),(923,76171513983567890132426929),(925,16175030479),(927,102266997989527),(929,3449209),(930,11622025295916583190588),(932,1085497265521918128),(933,4722848418613416312911),(935,4612231017210527318076),(936,38689869442725882091987023),(937,69521425950599287017750662),(938,37783396443447394352685081),(939,16174817433),(940,27918336094),(941,28186771550),(942,28455207006),(943,1085498366912733360),(944,9003105606939157643476),(945,1040449725315375251),(946,6937153602757642903437406078885910),(949,1080969473349509184),(950,12618090910408166268950),(956,9298248963432396005392),(960,1116992773347090489),(963,117659959230487),(968,136349912072312),(970,981886983817609243),(976,517290344743221007296047717385400513667124),(978,1697887849535553558),(983,8486186851289478258711),(984,981902378725490711),(992,8966117539901095993546),(997,133603213631638),(1012,8486430115490425069607),(1014,6937183316948720518830955654995990),(1017,27506161791550352840015878),(1019,8486466127797655748697),(1035,4908912643605202254936924618899590),(1041,7505115550093248009750285254524978),(1045,95667176218673),(1046,1360113478899417105),(1047,1071984270166999217),(1048,2941231),(1049,1071978770997797003),(1050,136354877808745),(1051,783720353071489158),(1052,3793251341227086400811801053454418),(1053,1071975473000079495),(1054,12482994203),(1056,119311441690777),(1057,13872496542763753201752),(1058,1058466323519676623),(1059,378344154973241388),(1060,3481959),(1061,38689869460746878073749542),(1062,100617260687510),(1063,1278104),(1064,4464634545523806421080),(1065,1071978770997010503),(1066,127008023109834),(1067,1891538234929102862),(1068,8781650092016101015691),(1069,8707854111270720045196),(1070,954876934080757899),(1071,1071978770997665931),(1072,1058467972115964046),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,91280836198875739233411086),(1076,828762948495417479),(1077,1094478076094898346),(1078,1094503917571203273),(1079,69823657410009293121011916),(1080,131955221340313),(1081,8191322754810400415879),(1082,8966135548799832473751),(1083,1094498968963571890),(1084,11142315338119512449038),(1085,1179713),(1086,1094477525801844870),(1087,1058467972115472523),(1088,8191340768109532520587),(1089,139104396075240),(1090,9335043399328464060556),(1092,191870416814152),(1093,1121523864993988761),(1094,1139547611231568050),(1095,1139513522008596634),(1096,972883632652976264),(1097,824242854515867784),(1098,93693927983656080322551830),(1099,16174817464),(1100,120407060603014),(1102,3416379),(1103,103914385932346),(1104,16913006721),(1105,1139531116141191322),(1106,3481903),(1107,1396217593001721878),(1108,126456051392551),(1109,1040432131183337622),(1110,139103053766856),(1111,3416445),(1112,9298280515572252205233),(1113,1121496924475826326),(1114,1139547611231617208),(1115,8191345281055142944907),(1116,1139516821147631770),(1117,842259452384067718),(1118,8781708627814328426662),(1119,1062978718233223343),(1120,14899863727),(1121,1085473625686343855),(1122,34758831188952601950634006),(1123,1139547611231699122),(1124,3416411),(1126,1139547611231748312),(1127,601707171592830304607492587702),(1128,16644964481),(1129,16644571265),(1130,121508719665298),(1131,8855473062466562695215),(1132,1040432130981970062),(1133,8929260079443331440723),(1134,13208413754460270542886),(1135,747734221765796391422965989382),(1136,128650578813027),(1137,73450582456316567458594962),(1138,927843781712404495),(1139,9003105606939157668054),(1140,8781492448984833335435),(1141,1581212),(1142,842274297670213779),(1143,1085498366644265136),(1144,138553096110173),(1145,1040453573605990535),(1146,1040432681274695830),(1147,3449203),(1148,132507124572336),(1149,1071974922706862215),(1150,3121515),(1151,972878135094853777),(1152,972888033719689352),(1153,38690090848697360352739384),(1154,8781650092012610896007),(1155,16040878255),(1156,234211371087118342),(1157,3947837444795876392966),(1158,3416435),(1159,11142315338119445266446),(1160,9150639008432972570679),(1161,11437445227251558137903),(1162,9150449851754151936057),(1163,108202661326189092844003375),(1165,1071985919098314891),(1166,1058466322848465038),(1167,344406135513004305246517994179434097770684),(1168,1071985919098216587),(1169,14899863658),(1170,1139543212648317098),(1171,977399328853729337),(1172,128655343083563),(1173,139102985822269),(1174,132505044328593),(1175,71939757254709658328088714),(1176,114852565094406983399596124),(1177,1094477526070583435),(1178,8965959893569615552647),(1179,8191345281055680061587),(1180,3481963),(1181,32644945066125572801159182),(1182,113811198918798),(1183,109411771653779054783848495),(1184,3416427),(1185,1139544861982597307),(1186,1277969),(1187,9335137990317157097617),(1189,35063092006408789468790858),(1190,977391632407462054),(1191,38689574254271261716135983),(1192,106115422879901),(1193,1612416766616289350),(1194,1139544860908855483),(1195,905332938857906342),(1196,14020088508102268911676),(1197,1071957328373358734),(1198,1094495120404332698),(1199,999912930287149198),(1200,1040449725315760270),(1201,316949224343213723158590046230),(1202,121510599164104),(1203,1040455773166624934),(1204,16175186156),(1205,16175055055),(1206,127008761307334),(1207,1396214296614469687),(1208,1135044011537137876),(1209,1612398074918617126),(1210,8634112159971199967296),(1211,16712106200),(1212,16711876801),(1213,1914089222441615402),(1214,127008761372879),(1215,1085489569880162502),(1216,1914056233065988110),(1217,12282380438),(1218,12953518129),(1219,2176963526717731848198),(1220,1278096),(1221,136355885326525),(1222,1581244),(1223,968387732895309959),(1224,69955552220664109067963232467118645286),(1225,1094477526070509718),(1226,136905573728361),(1227,1094477526070542490),(1228,7933050325029493072014),(1230,1103503417627091100),(1231,133605831188693),(1232,8966135555399117086874),(1233,1089973376687194258),(1234,8781686127410928017613),(1235,136905573982409),(1236,999919527894032538),(1237,1094498968359362743),(1238,9298280541963685781725),(1239,4722911482202540408888),(1240,4612231017210527285304),(1241,4722789871818260496410),(1242,36573880323514957748928556),(1243,27506161805062804009533446),(1245,70730351792736862400528588),(1246,8633923006042299809963),(1247,138554371817693),(1248,7505387856700126030729720984199195),(1249,13356005721448725102666),(1250,1121528814340202672),(1251,102814874558598),(1252,32039412254177976394006534),(1253,9335124487216131956941),(1254,9335124487216131858637),(1255,1099011914909311159),(1256,1071970524055822351),(1257,139101174177936),(1258,61057026490673648194666635),(1259,8966176068551893532811),(1260,132506655146167),(1261,12953518225),(1262,707144865620779144),(1263,139101174431901),(1264,9297843626821280489496),(1265,16174817463),(1266,12953264273),(1267,4722929496601989464156),(1268,76473487314676498885468317),(1269,12282175623),(1270,106115422945437),(1271,106114684428430),(1272,1135026965348057115),(1273,15772401871),(1274,8892330563055696093323),(1275,8966176068551625236614),(1276,4722789854223926706202),(1277,4722789853673566847002),(1278,12953452697),(1279,38690090763120168722120729),(1280,999917878962176135),(1281,8781708647058667856007),(1282,14161469587),(1283,1085498365033545904),(1284,132507124637884),(1285,15637946544),(1287,132504104698040),(1288,1950088878576943126),(1289,69521425955105635693084872),(1290,71939572769261121202372808),(1291,13208413754460270772294),(1292,139104396075201),(1293,100617193570454),(1294,9298240006267967332527),(1295,15772475614),(1296,1121527164602958040),(1297,8929296115395498295479),(1298,1396163716999209010),(1299,71939646596776410226475208),(1300,130857387704518),(1301,1139547611231781084),(1302,8781713157805322133643),(1303,75264598406563314047271062),(1304,139101174431897),(1305,1040451924875927691),(1306,8671005664617938149581),(1309,614085362801592058547415859383),(1311,9298276039463033012434),(1312,891425031574052344718489616454),(1313,16175161566),(1314,1121530461929537689),(1315,16175169771),(1316,71939794188743398680805580),(1317,972895731105456151),(1318,106114683740217),(1320,869297544366366874),(1322,1040450275608510671),(1323,7969817682697042165905),(1324,8523395679932774998166),(1325,134702188167317),(1326,65893393987040003142942866),(1327,8633918497494601515146),(1328,1053958323832209555),(1329,114852675792881974466011165),(1330,623994928667413969166757707983),(1331,133605831123122),(1332,16175128798),(1333,71939720343215909902057670),(1334,15503966415),(1335,76171514199766512648708300),(1336,224858517020733),(1337,26297235985448724523532298),(1338,12765709907790410670109),(1339,119861331779735),(1340,76472638732920062094139546),(1341,32341865070008871686668331),(1342,896306371543924372040243961903),(1343,1139540462862344379),(1344,111829918476942290041921591),(1345,101167352135857),(1346,999920078252826651),(1347,73450877460088965743984778),(1348,39549279527968023207775302343701651656),(1349,9334921798841802350742),(1350,1819516375354712111),(1351,1139544860908806301),(1352,1085498366912831664),(1353,106115489988665),(1354,8781442908838840983698),(1355,1071985915339841611),(1356,8117486230120816607376),(1357,198463056855046),(1358,4612194985114302218292),(1359,4908892835657731628581331590660230),(1360,9335151511563212128460),(1361,76473745650166570851860680),(1362,999917328870269063),(1363,1558314196654506013),(1364,12953518255),(1365,12953550897),(1366,1085498367650685073),(1367,9335169527061367455956),(1368,139103053611165),(1369,1121523314298642585),(1370,1049457472782409878),(1371,113812742193227),(1372,6789108968389319221384),(1373,114852675792886373922201692),(1374,73148203422957272563351750),(1375,1085494518957662409),(1376,132504104698001),(1377,1139543209829179537),(1379,7627107077052457967525339046019156),(1380,1139544311555875029),(1381,8191327264457341984921),(1382,6789108968389319221393),(1384,1085496717980950733),(1385,869297544769175709),(1386,923349533773119624),(1387,1630361895557636173),(1388,1058448728246075526),(1389,1058470171944280203),(1390,15973703895),(1391,13208386729564038815782),(1392,8560118009300832690321),(1393,67103500542406479582478470),(1394,1071983720075436198),(1395,1139516821147566234),(1396,986391685037965469),(1397,8523395679932774531207),(1398,8929066404872709161106),(1399,1139543212648243401),(1400,1396214294534086678),(1402,1094503917571096746),(1403,1085496716705767594),(1404,63475173277808086433841299),(1405,73148203431966121018425546),(1406,225331384385924658206475477010),(1407,1094478076094660755),(1408,940872213253372989263015583804),(1409,73148535482366097423524041),(1410,1135039612953878729),(1411,9335169527061703000269),(1412,4908922547125590342974219367334092),(1413,1094477526137757862),(1414,7969948304129068834952),(1415,25032032300),(1416,121510733349021),(1417,76171182144862937690120394),(1418,1121502422705299632),(1419,1139544862318362829),(1420,20065976364),(1421,19647295337257334661529606),(1422,136905572950073),(1423,1121523315976560841),(1424,927847080649941007),(1425,136903761952921),(1426,1121523865061171353),(1427,8966117539901095518355),(1428,1765467132109578246),(1429,1089974476467519658),(1430,1090000867967975594),(1431,4722888963654916227154),(1432,132507124957369),(1433,136905372663991),(1434,136904701575351),(1435,136905372590225),(1436,86321394729099),(1437,124806986326186),(1438,1094498968963309715),(1439,1067475172176052429),(1440,1040432681274704047),(1441,1094478076094898330),(1442,1062978718233084003),(1443,1058467972115964102),(1444,73148203431966121018384589),(1445,13577348635934797389872),(1446,139104932790485),(1447,8191340768109532520602),(1448,129207314800782),(1449,1058470172145868939),(1450,8781690632659353026761),(1451,16980517099),(1452,1842034374364004401),(1453,1139516821147631786),(1454,136902151209143),(1455,36272091640008665385730100),(1456,121510599155912),(1457,8228076619823022727334),(1458,1878064824006098994),(1459,8966117537701804040339),(1460,1121529913046376658),(1461,1121529913046393045),(1462,8966117539350199099539),(1463,136354006221005),(1464,1094477525197996179),(1465,1089990971155439762),(1466,8523368657784717525126),(1467,136904701575321),(1468,15503941839),(1469,136905574113463),(1470,70730720759141332610760839),(1471,8892330556458223648903),(1472,127005405601962),(1473,8781704123664945242278),(1474,8965964399367460831366),(1475,1139547609419432119),(1476,136905372844225),(1478,139104932995265),(1479,15637946552),(1480,4722789854223926640666),(1481,1950089428668301334),(1482,71031291808897980798419078),(1484,1135044011537268920),(1485,4722776353871411855374),(1486,931005870027791523546487750760),(1487,116009685147786),(1488,8670811983992216232071),(1489,76473745663672971553325268),(1490,1058448728716075162),(1491,12953510033),(1492,986394433816969373),(1493,224854087524358),(1494,1747432393037717551),(1495,222657211752454),(1496,60487216347533177735584826015986638892),(1497,131957099831405),(1498,12953542813),(1499,133605831155925),(1500,8781442908838572466311),(1501,1094503917571219669),(1502,71939277553795349765021835),(1503,1071977121730609294),(1504,15973671119),(1505,71939720181062681064751242),(1506,999920078253801619),(1507,1071984270166999215),(1508,1085489019990057105),(1509,1139543209359646895),(1510,15772401766),(1511,66498447057536491931697290),(1512,1040448076048335047),(1513,4722789847626051567654),(1514,11437499272096421175334),(1515,1071952929991278631),(1516,999912930018713742),(1517,11585118260682304167978),(1518,71032730830600308289519770),(1519,118209782145162),(1520,71939609680763667063554191),(1521,1040453573606457486),(1522,1630433364417462314),(1523,1121523865061097589),(1524,8191327264457341853834),(1525,986391133134340230),(1526,932325396946477190),(1527,73148203427459771806474379),(1528,9335052420824926757018),(1529,1089992620221554834),(1530,923334691171475592),(1531,1035947225669755014),(1532,13651113095330943262770),(1533,4722830383870988599310),(1534,11437765008663691845682),(1535,1573008),(1536,105564928573576),(1537,8781496958631842013354),(1538,101167351849095),(1539,1135043461848514738),(1540,1085464278964977830),(1541,132506721845423),(1542,8191340768108727459987),(1543,131951059927069),(1544,71939609680763667063554182),(1545,8966189605742276296870),(1546,8966189605742343676070),(1547,130854300278954),(1548,76471457997153916479946886),(1549,995415378779332754),(1550,76473561178222231981219978),(1551,7018293144695921616952871096942618),(1552,132506722099376),(1553,968374537145409671),(1554,224308023312483),(1555,12953518247),(1556,601708380518645410685210747014),(1557,111225640025577860217970735),(1558,71032730812578761746538634),(1559,1089998668676251814),(1560,16175194339),(1561,1139547611231781052),(1562,9335174031211019190460),(1563,932341891634241681),(1564,8781708649256550097071),(1565,16107307087),(1566,16107815056),(1567,905307647472943244),(1568,16711688368),(1569,1139544862251368636),(1570,67103352950441142543122578),(1571,1071953480082661511),(1572,788210208870621318),(1573,96218677125255),(1574,138548935262332),(1575,1139543212849529032),(1576,136905573728423),(1577,8670969634721742692491),(1578,111829881547431942942285874),(1579,1071985366658392239),(1580,4908922549542408554641803662852134),(1581,16175055023),(1582,1071957328440713386),(1583,7969898747490334834833),(1584,1139531114798727325),(1585,1139516821147680944),(1586,1121528814205984944),(1587,1139547607875936432),(1588,136905372844208),(1589,1085498366308745391),(1590,8191345281055680061597),(1591,40213812376413816909377341111314006216),(1592,13355929156955920621615),(1593,1121527164602957999),(1595,918844285683703957),(1596,1121502422369714342),(1597,7416487435122425118868),(1598,136349643120727),(1599,12953510063),(1600,136353804386393),(1601,70428415494743934782554318),(1602,1094503367748239538),(1603,1071953480082833547),(1604,1089973376754573478),(1605,15772401839),(1606,972895729361297543),(1607,589330189051624733917454647434),(1608,15503966383),(1609,1121502422637977753),(1610,999919527893614667),(1611,8781650092013953073291),(1612,1117005966950203505),(1613,14430101679),(1614,9150639029324163661929),(1615,1071977121730117771),(1616,12618554848791562485782),(1617,133605830647955),(1618,84122371473548),(1619,109412029908202684592807978),(1620,981870491076845706),(1621,130302598029450),(1622,932331444797317259),(1623,67103463585864089290883211),(1624,968375087236792473),(1625,132506990764208),(1626,9298276039463032807607),(1627,16174997711),(1628,76171477315285562806436023),(1629,136903762043072),(1630,1094477526137757873),(1631,9298249016208954138736),(1632,106115490054319),(1633,136902151209135),(1634,108203325485551235583762502),(1635,1135044011537178840),(1636,113643749955257346237980728),(1637,1058449279075877039),(1638,1085481321395208337),(1639,986403781008244890),(1640,8781650092015765282961),(1641,8191345281055143190685),(1642,1085463728873414798),(1643,113259898847297),(1644,842270998262898835),(1645,1094477526137757831),(1646,8191349782456284315798),(1647,1837530776011923528),(1648,1071958427885158542),(1649,1040432681274720431),(1650,7121285486749288890539),(1651,8080624277618901082254),(1653,132507124949168),(1654,132507124949185),(1655,71939166783244619765596315),(1656,1135044011537260737),(1657,11437499272096421175318),(1658,1094498968694833299),(1659,100617059246230),(1660,119857236893723),(1661,287236849716500806075570118703),(1662,1139547611231748280),(1663,119860592730187),(1664,1630414672786972714),(1665,9150620988537844391975),(1666,1094495120403939478),(1667,3431472739662302363654),(1668,233104854622302),(1669,1094498968694874259),(1670,1396163716999208998),(1671,1071954029838680206),(1672,136901479833735),(1673,11437247068317056942099),(1674,222109201014828),(1675,118207768879242),(1676,3506304),(1677,13824811023),(1678,118209782341785),(1679,1245249),(1680,222654258888719),(1681,122610243788823),(1682,747786514375139103323181146126),(1683,109412398870107956040917039),(1684,9731948684),(1685,1099011913835569335),(1686,131406874632330),(1687,1071952928313557127),(1688,9335110967618539217053),(1689,8191345281055344517259),(1690,11142342363015744372750),(1691,1040432681274515591),(1692,837770698042949747),(1693,111225898279994892218802223),(1694,1914089222441812010),(1695,8670969634721743102099),(1696,213858971246598),(1697,562985691509047338),(1698,73148203427459772142018699),(1699,1085498363892588714),(1700,4722789852024635015195),(1701,8966135553199758000274),(1702,8782872671039066075995890319286315),(1703,12953444505),(1704,213858702778378),(1705,579423041886100380633890668748),(1706,64684246671374755394920582),(1707,7600743172038122463310),(1708,8892402627797164040390),(1709,1085498366308745392),(1710,921139219441970303187357696050),(1711,932347938948104331),(1712,224307486441571),(1713,1121528814339956912),(1714,1139547611231649980),(1715,38689869402176441069002778),(1716,13872496542763753201720),(1717,13873054991866326212664),(1718,1121530462131003576),(1719,8670987648569691291822),(1720,247726569760677898),(1721,1085495067438227601),(1722,12953264177),(1723,16711688380),(1724,767614100285683728870908674075),(1725,626470506440742849764356899020),(1726,316950432457173936011221524522),(1727,2176963526717933445159),(1729,7504798598752878648182125481050156),(1730,3383424),(1731,122609976402073),(1732,11142099159290017587238),(1733,4206317070396749398031),(1734,1139544311153205436),(1735,12952510521),(1736,601710798849972047855851192454),(1737,1085498367919120529),(1738,11585037196439035723823),(1739,8634004038394227417114),(1740,1139547611231355057),(1741,999917878961627271),(1742,38689869460746878073782314),(1744,1089973376754573487),(1745,8781582520977380917383),(1746,113813010628679),(1748,1558296054712647739),(1749,1121527164602728614),(1750,16107184253),(1751,1245328),(1752,1080943082922696719),(1753,14462706763836066160646),(1754,73148646009691107638010030),(1755,1053945679448522926),(1756,1121528814205919377),(1757,38689426680329117131735087),(1758,1573016),(1759,106112604012680),(1760,138553297944777),(1761,16712081601),(1762,569517707998579937309007175827),(1763,9335137998014812381329),(1764,132506990665904),(1765,17833685210873310849884166),(1766,16175128769),(1767,96718788444595699669467183),(1768,1085498367919587495),(1769,91276150149420264703877134),(1771,136905372827824),(1772,128102836584584),(1773,132506923540685),(1774,932331444260397192),(1775,792719855811911816),(1776,770195260269748360),(1777,905320292393558156),(1778,8117490716677812420753),(1779,79723989368881),(1780,1085498367919268016),(1781,8080633257327412322444),(1782,105561505374267),(1783,940872213253372989263485345852),(1784,1139547611231355047),(1786,7969961800084342595720),(1787,16711688367),(1788,131954281291901),(1789,972895729294188689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fea375caa70f31 0x61c3b3477f80f2 0x2fec3d547838ee6 0x33aa3cccb210fae) (w 0x1a1c5c2483f8aea 0x19f61d9867c910f 0x2ee244dc06b0f85 0xfcc2dc48cb8342)) (q (w 0x2e0464382b50016 0x26fc632898b032a 0x87c46589c7110e 0x12ec2ba889b17fe) (w 0x252643e8a5e9233 0x264a4cdc05903ad 0x22ea0d1c1a301e6 0x26e64358b4300a2))) (q (q (w 0x111c2dc84150bb9 0x1ab418a80ab0456 0x5ec0b483b10f16 0x1b2c1e984c300f2) (w 0x1d643ae874b1192 0x1f543d9865d06c2 0x228424e87e71012 0x26fe48c83b30f4e)) (q (w 0x6b45ff81b3008d 0x55452f82c31972 0x26fc12081a31372 0x1ac25d89190f86) (w 0x202248cc9ad0ff2 0x1d2c3e349bf8e96 0x26fc3f34a0d8f7e 0x127408f8a3f07a6)))) (q (q (q (w 0x28de48c84e1133e 0x15e425b82190ebd 0x28e648c84e1133e 0x192c493822b17f9) (w 0xf4c3ad8a130b76 0x1f5440387b3137e 0x1eca4dfc3b309c2 0x28f61d988071b76)) (q (w 0x2ffc6dc89bf0fcd 0x22846e08a39093a 0x267c51b84b70742 0x28ba4dfc91909c2) (w 0x26ac5998a2f94ee 0x28dc44d89bf0482 0x24663fc891909c2 0x12dc4cf8ced09c1))) (q (q (w 0x26fe10e85790ebe 0x2324452886708f9 0x1e9c2a087590eba 0xe843a48203044e) (w 0x28fc1e983c1096e 0xb846e684e1133e 0x24644df849d1136 0x36ba3a4c3b30976)) (q (w 0x1f0c25b8bc91926 0x1ac4d684e1133e 0x1fe448c84bb0e92 0x1a1c45d88868e93) (w 0x221e6948bfe90cf 0x204440484b91015 0x47c24e87e71177 0x23f44ac49198e92))))) (q (q (q (q (w 0x2044404880b0dd2 0xa7c016811691fb 0xcec0d08daa935b 0x30400549bf8b06) (w 0x16bc60b84450396 0x146c4bb85ff0a02 0x219c0aa815b032a 0x20224dfc583137e)) (q (w 0x16b44bb47178e2e 0x36aa4dfc9bf146f 0x10e451cc583032a 0x26fe3e18c91137e) (w 0x160c19d81a10a05 0x26fc2c18c728343 0x26fe25d891900d6 0x293e00581330839))) (q (q (w 0x11a4527812f15fd 0x2ffa527c4610746 0x113c529c0150136 0xe8c527833b154a) (w 0x24643e184f508c2 0x294a27ac06b0976 0x2042527caeb1b36 0xd842968a539766)) (q (w 0x11f437789391012 0x1c5a377c3b30232 0x1f9c37782c10376 0x1f0c27a83d30b66) (w 0x1274035874909aa 0x1bbe0558dbc89eb 0x23f227ac9bf09ea 0xb143f3849d09aa)))) (q (q (q (w 0x26e227ac74909ea 0x16c44bb41a38346 0x2ddc47ecc450e2f 0x1f0c4e38aff057a) (w 0x1f0c0d183a3149e 0x23f44d6808c8347 0x23f600482c300ae 0x252447e804d110d)) (q (w 0x146c27f48fd966a 0x23f4002833b17d2 0xe8c0d1815502b6 0x26aa0adc6590f86) (w 0x56a0d1c241145e 0x13d44cf84b71976 0x12ec0358919137e 0x1f220adc7f90706))) (q (q (w 0x1efc3e387cd0972 0x1ac3a48bb50c6a 0x1fe425d815b093a 0x12e61708d768707) (w 0x1ac0ad83830f86 0x1274506415b8976 0xa6456943838c6a 0x11f408c8215083a)) (q (w 0xb8431a87591192 0x35e43d6441d8766 0x2fec3da44f58fd2 0x13d43a580791026) (w 0xafc15e81bb0456 0x192c452847d0232 0x1d643ad875d1192 0xb8420e81cf0f4e)))))) (q (q (q (q (q (w 0xe0c25b83a31232 0x18d425d806b093a 0x28fc1f983d30e92 0xecc0ad84e1133e) (w 0x14d43f0415b8ff2 0x1c5c50943839bf2 0x1f9c1c188ba8747 0x1f0c25c849d0e92)) (q (w 0x1fe40ad84bb00d6 0xe0e26a892e82b7 0x10761d0839b117d 0x15fc25cc2191a8d) (w 0x285c525826289eb 0x192c40387b30cba 0xecc08f875b0e12 0x300a08fc80b101e))) (q (q (w 0x13d408f821505c2 0x34ac2dc84d50456 0x103c20d899f082a 0x15fc34d841d096e) (w 0x226c0ad84bb039a 0x13d6521815a823f 0x264229ac0791a69 0x105450947178502)) (q (w 0x1ebc1304749881e 0xecc3ad864b0d5a 0x244a3d6c7810f66 0x1eb43eb87ab122a) (w 0x1eb61d9875b0c96 0x103c20d85b90456 0x13d40558ddb096e 0x1a6c1e0811f0f4e)))) (q (q (q (w 0x226c25d8bb502b6 0xb0c29f8c0689eb 0xf4c29f8a3e8f5f 0x4640aa847d0576) (w 0x1efe1d9849d0f5e 0x32323e6c3b31a91 0x152c4fb87cd04ee 0x284c1e985b308fa)) (q (w 0x8ac3ac88c9093a 0x2ff440347cd8766 0x1d6c32587cd124e 0xecc3d3822b0f5a) (w 0x1d64464862b0f7e 0xecc3a483c10f66 0x6ec5a284ea8f7f 0x1eac3cc8507030e))) (q (q (w 0x1efc3ed87d70fbe 0x1e9c1e0875b0e12 0x12dc1d0839b0766 0x370444d84bb0e92) (w 0x47c27a815b0d36 0x2b41b1823c8f33 0x271c23e847f001a 0xb1416c82bd0232)) (q (w 0x8f61d9822b0b3a 0x8f417d820d1015 0x1aa440887d50f02 0x194c3f387ad1192) (w 0x2ac1d983c10eb2 0x1ac24e87a70f32 0x1a6c08f889b0976 0x226c5da84f502b6))))) (q (q (q (q (w 0x2f7c3e5411f8976 0x21aa11ec54903a2 0x8f43d7853f02aa 0x12dc0e783a10736) (w 0x1a6c6e084bb0e92 0x34aa0e7c24102b6 0x221a11ec40f0836 0x1f2a16cc9930036)) (q (w 0x34ac0e784f58882 0x226c08f823d0bba 0x16f441c8810823f 0x284c4bb83a307a6) (w 0x1eda0e7c3b31142 0x73a1d1c815030e 0x284a0e7c49d1976 0x73c08f4653946e))) (q (q (w 0x56c6e0869b1136 0x1f9c5558a3c839f 0x36b4408478185c2 0x290c3d387810f33) (w 0x12ec0e78c8b1136 0x25da0e7c15b0d36 0x12dc23087ab8836 0x1eb420e86ee8f5b)) (q (w 0x56c08f806b0f86 0x88c3af406b839e 0x1d7c3d584b68ebf 0x1d7c1118a908ebf) (w 0x1e043d3475f8c52 0x1d7c3cc87ad083a 0x12ec0e7806b1136 0x1ae0ad869b023e)))) (q (q (q (w 0x2d9c0798ad90a95 0x265a0e7c7cb0ca6 0x68c29f886b02aa 0x370425d862b039e) (w 0x8f425b839b0742 0x56c08f869b00d6 0x336c1478ad882ab 0x5543148549052a)) (q (w 0x8f425b83a10736 0x1ac0ad811f1136 0x371c055406b8ff2 0x5561d9875a823f) (w 0x16ec34a80cf15e1 0x1d2c1e9862719ba 0x1c5a0adc3b3093a 0x56c40441a38a0e))) (q (q (w 0x119c6de415b8ff2 0x1d2c1e9886f039f 0x1f9c24e87f91012 0x2ac446984b3096a) (w 0x56a11ec06b05aa 0x234c25a823d09c2 0x203c3d982810fce 0x215a0adc06b05aa)) (q (w 0x61c10680790346 0x1e9c43688071016 0x1ecc0ad891f1916 0x12d455887e7101e) (w 0x234c44d82e50966 0x56e3ea806b05aa 0x18a443380811a5d 0x2ac68f41a385ca))))))) (q (q (q (q (q (q (w 0x226c0ad8bff0346 0x2ffa0adc06b05aa 0x56c3ea41a3842e 0x8f6171898c82b7) (w 0x56e035889b02b6 0xa3e1718a5d16b5 0x366220ec3b31365 0x11844bb44b7835a)) (q (w 0x226c16a89430742 0xe86035815b0ba2 0x17441d089a71561 0x21aa0adc06b02b6) (w 0x2ffa028cb4300a2 0x3cc16c43a18132 0xb945a189b902a6 0x1ac0ad889b05aa))) (q (q (w 0x56c44d806b02f2 0x54e13b89de80d7 0x1ac509874918dd 0x5e61d9842a82b7) (w 0x11fa0b8c3b302e1 0xecc23e42d98766 0x11ee1d9847a8857 0x10c2217c3b3085d)) (q (w 0xecc21644318766 0x11f61d98480885b 0x26c21d8c3b30761 0xecc356447f8766) (w 0x12ee1d989fe8903 0x189a29fc3b3135d 0xecc3ac45498766 0x194e1d9875c8c4f)))) (q (q (q (w 0x212a34dc3b313f5 0xecc59746ad8766 0x1d661d988508e2f 0x1d3a3adc3b313cd) (w 0xecc4fc474f8766 0x1d7e1d98d088ebb 0x35f23c0c3b3129d 0xecc6ce47ab8766)) (q (w 0x1ebe1d98bd28f5b 0x2e4233bc3b30ced 0xecc6b347bf8766 0x1fa61d989028f9b) (w 0x3523b2c3b30ec9 0xecc62c40d58766 0x20561d98c1e9027 0x1e9a1d9c3b30fd9))) (q (q (w 0x1b8421747ed83fa 0x1a3e0c3868e9073 0x3022425c3611275 0xf6c37548518356) (w 0x1bae3f187f10fca 0x582244c0190911 0x134422447e380b2 0x12744ac48579b8a)) (q (w 0x21be2ba89c490db 0x66428b829315c1 0x1c5028752910f 0x22ee2688a589137) (w 0x60413c82c705f5 0x6140de81c30c8a 0x1aac33f81f303e2 0x88414c82fe917f))))) (q (q (q (q (w 0x53e14c814e91fb 0x240e0b8865f0a91 0x183c489cd850e99 0x36143a68b00922b) (w 0x28a48cc631059a 0x247e02f81610216 0x1a6a49dc151074d 0xd3c07c4943838a)) (q (w 0x20b6107882c869f 0x33624a7c76d0fa5 0x232423e4991847e 0x21b6162886c933f) (w 0x164a4d3c3db0839 0x18dc40588d30c52 0x2c8c12645938faa 0x202c2b48d1f049b))) (q (q (w 0x22842c987d50c6e 0x2cc42ff459391a6 0xf6c23e49ad88c2 0x1e3e0bd878e935f) (w 0x15dc4d8c5930c55 0x202c31b87d49367 0x1eca4d9c9b30c6f 0x201c404880d0d1a)) (q (w 0x14bc26b880c9373 0x1f0c40481c5100e 0x26e614a89b8937f 0x228423084b50595) (w 0x12743fc88d31366 0x27164d987e68597 0x1c400883df1535 0x21e40f781791482)))) (q (q (q (w 0x1c5433f86dd0e12 0x177c0e289bf0e32 0xa8c31b858911a6 0xc74404880d09ae) (w 0x239a4dfc9c5100e 0x1fe438d880d0ba2 0x271446984511142 0x1545f7471b8fea)) (q (w 0x2c224f3c1d711cf 0x91a4fcc5d10c22 0x231c2da80bf052a 0x9dc4dc88d31142) (w 0x162446985df0bf2 0x1e9c61885730aea 0x26e63e186370af2 0x2caa473c8e71839))) (q (q (w 0x2c2430b88e7052a 0x234c31b857313f2 0x185e2c988a11366 0x8ac1e986e302f1) (w 0x185c46385b5139e 0x27e42fc89b904ee 0x11444d988a10b26 0x15e4618857311a6)) (q (w 0x15d440387f5063a 0x234a30bc9c50c6e 0x27a4202448b8916 0x22842c9848b0ba2) (w 0x17444dc46e391a6 0x80c37187c3137e 0x1fd438d86170b36 0xd0c236835508ca)))))) (q (q (q (q (q (w 0x1144450830d061e 0x15d44038c3111a6 0x15e43d385731012 0x26e2232c6371362) (w 0x228445686190b1e 0xb2c58b458f8c6e 0x22842c7871b08c2 0x15d44038c3111a6)) (q (w 0x15e43d385731012 0x1eca165c7c30c6e 0x1cbc2cd822b1506 0xc4c406856919f6) (w 0x175c2e885ef0be6 0x22843e182cb0b7a 0x20242ba880711a6 0x26c42bc87a70ae6))) (q (q (w 0x1aba165c4650c6e 0x13bc0e380770632 0x19fc38481ef03e6 0x252c38c871507b2) (w 0x163e26b83610a5a 0x187c30bc2e505a9 0x8dc2c787f9115a 0xe342b98809138a)) (q (w 0x61c10188a10ad2 0x15e43d38575100e 0xebc296458f8c6e 0x212449c81f309de) (w 0x169c39987310cfe 0x2a0c3d981870b1e 0x135c2bc87a7138a 0x15cc4048575100e)))) (q (q (q (w 0x187a2c7c2030c6e 0xd843fc88ad056e 0x1cc449c852d06b6 0x166c2c7822b0b4e) (w 0xc4c406856909ae 0x175c2e885ef0be6 0x234c45085930b7a 0x20242ba8807138a)) (q (w 0x119431b89b10ae6 0x164424542b78596 0x375c46942cb8c6e 0x10546a9448b8c6e) (w 0x15a423083130e36 0x119415b82cb0916 0x234c4d988a10b26 0x20242ba88071862))) (q (q (w 0xade31b89b10ae6 0xade15b854f0915 0xb2e0c382350e59 0xade31b854d056d) (w 0x10560f281df0561 0x1382232c3150761 0x8d4133448b89e2 0x153663783f689e3)) (q (w 0x1f520eac9e703a9 0x7c6aa417b82f6 0x222c0dc8117022a 0x2ccc112829f005a) (w 0x2ffc16a8dbd0a3e 0xade4698637056e 0x34943e286770f51 0x163e0558dae8a3f))))) (q (q (q (q (w 0x10c2215c3db0855 0xdf4667459187b6 0x169c47b81548b27 0x18de0c88b628be7) (w 0xc6c27446e3852a 0x95e12b87ce8e2b 0x10c216bc4a305ad 0xc1c15b471b8dc2)) (q (w 0x1cbe489860a8e5b 0xec2398c2b71a31 0x10a636681710852 0x1fca399cb650c4d) (w 0x128424f847d098a 0x1d2c18f83171192 0xf6c1b084cb0c4e 0x1fce03c8170862f))) (q (q (w 0x11f40b883af0861 0x22861bd8cce875f 0x234e04080270141 0x194a32dc65b02e1) (w 0x3ac44948e792f6 0x6b405149138052 0x25ee2bc80909297 0xafa4d8cc3f0625)) (q (w 0x24e432949b385c2 0x1544317872e9373 0x2f424dfc5bd0e5f 0x27161e183c506de) (w 0x92a4f3c32d01f1 0x133c5a449e9817e 0x24960e6892493f3 0xd224fdc1ab1841)))) (q (q (q (w 0xa0c29f49ff84ba 0x239e1b088e6940b 0xaf42dd8ca3090d 0x28361b0847c890f) (w 0x132467985e31501 0x1b74379869501c6 0x178e1ed86ed11ee 0x3462376c3cb19bd)) (q (w 0x245241cc31d1072 0x16fc3ad4915859a 0x28de1c98560945f 0x189a51ec3170ffd) (w 0x26e42994a41856e 0x13043d8842e9497 0x1ffc09487c88983 0x293e50885488f63))) (q (q (w 0x296613b83010cb9 0x7ba52ec2350d35 0x22c41834a77841a 0x18bc68c48b18522) (w 0x10c420083e28c5f 0x102c2e54401885e 0x1d3416689150c16 0x154468045cb9b0a)) (q (w 0x4e453083869537 0x6944314aa78012 0x2aae0e6857f03fa 0x1f45c084e31859) (w 0x2aac0e68217010a 0x4441ab8964958b 0x4bc0af4965821a 0x2b4e03c83b0959f)))))))) (q (q (q (q (q (q (q (w 0x2ffa288c57d0a21 0x9cc63f80191892 0x2b9a56ccb990356 0x88441b808b0096) (w 0x22e00c88b118ce 0x22c10a8c6315b1 0x22e134823f0482 0x8fe045807d17fd)) (q (w 0x17ca41bc57f1871 0x276c6de4ad989ae 0x238440349db9b5e 0x2b861c483be91c3) (w 0xbf4075826913b5 0x85467281f895d7 0x164618e859095e3 0x3da3e8c94f0fa1))) (q (q (w 0x1ff2230c4611646 0x34ea400c80117f2 0xadc3ea880b14a6 0x16a41ed8800929f) (w 0x2bce20883fc9003 0x9ac0458af10f4d 0x6c40fc408b84d2 0x9a41208b99047e)) (q (w 0x8fe57581cb04d6 0x1e9c575868705a9 0x1e9c11f86170116 0xf6c3fc408b8116) (w 0x24342de85a9047f 0x57c0828a410bf6 0x1fd402c880d153e 0x2ffc07780ab0266)))) (q (q (q (w 0x8ac18189db05aa 0x9a457580050482 0x140a045c08b03ce 0x2bcc2fd426b888a) (w 0xde45964a9f96e6 0x276e05589da95e3 0xb52458c8b105a9 0x22c604588b105c6)) (q (w 0x6dc0d88ddf17fd 0x22c417082e51732 0x9041348aeb0116 0x2ffc09987e28117) (w 0x4ec57148b185aa 0x7442fa4ae3800a 0xa5420b4aeb8c52 0x276a20bc08b0482))) (q (q (w 0x85462e4aff851a 0xc0c15a89db0c52 0x309c13649db851a 0x1aa4edc28d13b6) (w 0x2b763148add1782 0xc1c0d284b71911 0x2bfe63f8afe896f 0x2c0606a82911551)) (q (w 0x309a584c1911705 0x248a58bc0d50522 0x248e3e182c51b2a 0x248c4088a530e89) (w 0x27cc1628c790456 0x17e467e85bd01aa 0x2d741838c890362 0x1e9c06a8291162e))))) (q (q (q (q (w 0x12da2fccb010fce 0x23442fc8799051a 0xf0406a428d8bf2 0x2bfc4f1828c896f) (w 0x16f447085f2851b 0x2a0c621880d0456 0x1f9c536857d197a 0xb8c06a8291162a)) (q (w 0x35614689db0c56 0xa44541808b1515 0x234414682e3162a 0x1cdc58a40d581aa) (w 0x26fc62845f38522 0x17cc162841704da 0x202440584b70522 0x1f9c40889db13e6))) (q (q (w 0x9ca06ac28d01aa 0x278c06a408b8116 0x18ac2bb87e681ab 0xfcc078844e851b) (w 0x844c94291866a 0x6c49a44178046 0x17ce341800a896f 0x264405c8d2d1355)) (q (w 0x352a2fcc7cb0012 0x28239bc9ab19ce 0x17e4005474580ca 0x352c36f84e09247) (w 0x18ac2fc89230276 0x4cc20246df8482 0x1f2c36f80ef01aa 0x1b7e31585f90016)))) (q (q (q (w 0x45a07bc99901ed 0x267446a84af08c2 0x2c2c57181a91316 0x3dc07782931a96) (w 0x13842c389ab0b6e 0x13402a89d70396 0x35436f89970016 0x18ac14687cb0bf2)) (q (w 0xa4c66b40558482 0x16043e781991616 0x15631580d500aa 0x16042708737150d) (w 0x17e412087e70afa 0x3de25b8417000a 0x79c2c28cd70281 0x3ac07980f70283))) (q (q (w 0x1f2c31580d500aa 0x18ac06a814080ab 0x15402885f301d6 0x121c30f40f78f96) (w 0x34b4603853714ce 0x14412082951b6e 0x336c07980f710d6 0x1f2c02a80510be6)) (q (w 0x2b643ee40518c56 0x15615b87d90fae 0x20fa079c4ad13f1 0x22c13640f78432) (w 0x5060cb82950117 0xb52146c08316fd 0xb94574441797e2 0x121e57f82b688c3)))))) (q (q (q (q (q (w 0x27d2256c5790cc5 0x13343e04537899e 0x17e62e885b48be7 0x2ef2331c57b1829) (w 0x160c46546df8b0a 0x1f0611288868e6f 0x35123eec583178d 0xc340bf4887899e)) (q (w 0x1d26187874882ff 0xc242bc0bf10ad 0x108c2604031861e 0x7342bf81fc8983) (w 0x18ce31987e89197 0x35ea3f4c2b71025 0x2dc42b48138ae6 0x18b63168a2e90af))) (q (q (w 0x226a318c6311229 0x2bc07e489b81e2 0x245618a8430815f 0x1492491c32f0625) (w 0x1c4c0fa4525861a 0x1a0410949358a62 0x6443d342138cca 0x3545d38c3a8ccb)) (q (w 0x1a0610e830681ab 0x236a06ac9e301a9 0x2006399890d1002 0xb5239fc73f0b71) (w 0x248455548db81aa 0x2bac6164921985a 0x26662b289689323 0x145c33181a5107d)))) (q (q (q (w 0x13345248ac90ae2 0x2676314831109a2 0x13345248ac90ae1 0x26fe314831109a2) (w 0x276e06a81e70ddd 0x2c134801d0895 0x64425681ff16c6 0xf9c4ed87a70432)) (q (w 0xc3c533899d10ae 0x12b631489bf176e 0xae4202c1630809 0x82c48d82be93b7) (w 0x28244ed49e38c52 0x18a449080ab13c6 0xcfc07a844a93eb 0x27d415a820b000a))) (q (q (w 0x12b434c89210156 0x18a44ce8857137e 0xc3c56e84cd09a2 0x16d420f8a67176e) (w 0x34c24044ad87ce 0x26763c5880f0506 0x338408949bf8f66 0x112c00b801d0046)) (q (w 0x694601401781da 0x27d60e586290cda 0x20124fcc2e11161 0x27e4478860d0d6a) (w 0x5c00589f5058a 0x215c26886290156 0x34643788d850e9a 0x1a644df83c1099a))))) (q (q (q (q (w 0x2dac1e0822b15ba 0xf9c2da841f0b7a 0x299c42b8ac9095a 0x1d72187cbb7061e) (w 0x1f0c3ea82cd0252 0x1ad61e088110ff2 0x2dac18780d50482 0x2b242668a670456)) (q (w 0x4fc0228166861f 0xbac0b140458286 0x1e741628162827f 0x1a6465182d70eba) (w 0xb5e3e1812901aa 0xb5c3ea82cd0eb9 0x20443fc87c30252 0xf04533822b15ba))) (q (q (w 0xf9c2da841f16d6 0x202a16bcac9099a 0x219c16280f70e5e 0x1bc40d08a750f3a) (w 0x1ecc4ce8d190156 0x204440487f90fce 0x2dac1e0822b09a2 0x12b41f385b50b7a)) (q (w 0xb5c120830f099a 0x219a0d0cac914ce 0x6c45c042d785ca 0x2c05581cb0fba) (w 0x8f451f430f848a 0x18a4514843f1162 0x32c32c81a115ba 0x9140d0800b061e)))) (q (q (q (w 0xcec0cd8502861f 0x28a2187c30f0c52 0xc3c19dc5bb087e 0x4a4506430f8c52) (w 0xcee314833a883f 0x10fc12381990a05 0xcec187862907e6 0x6641358272895b)) (q (w 0x26fa12fc62904be 0x6dc089826b91a2 0x13ec2e8822b0a2e 0x13ec2818439036a) (w 0x1a6405b80b30c52 0x16d419d830f04be 0x145c6e84113895a 0xc3e55f83130ad2))) (q (q (w 0xc3c0ca80ab04d5 0x68431485d10226 0x12b412f85b50456 0x196451f41138676) (w 0x44e0d084ad0226 0x1eca12fcc411b79 0x9ae3f388070efe 0xc3e05581b104bd)) (q (w 0xcee6d7821704bd 0x33652d8cf50199 0x321c19d8d170229 0xc3c0d881ab036e) (w 0x11c431485ef0be2 0x11c610b8dae861f 0xcea256c88b0675 0x9aa19dc4ad053e))))))) (q (q (q (q (q (q (w 0x18a42fa826b8376 0x1e9c3cc811309a2 0x1e9a187c30f0676 0x2bac4c8820b04d6) (w 0x134418785dd070a 0x1e6408981a1099a 0x2c0a085dc8417 0x1012135caeb139e)) (q (w 0x18a40e982eb1236 0x2ac06580d515ba 0x6841058d0b04d6 0x50a135c6290bea) (w 0x32c202430f9236 0x342c18781a115ba 0x13344c882eb0c52 0x82c06a826b09a2))) (q (q (w 0x82e105826b1a3a 0x9ae1f982450b75 0x1484219843f1ab1 0x82c4cc81a10626) (w 0x26b451f430f8c52 0x6841898521061e 0x82e10586291332 0x28fa187c1a51435)) (q (w 0x9cc077844104be 0x8ac35a425f8342 0x35414a8cb5180e 0x12b602284048677) (w 0x2ac56e84cd05d6 0x13d44d545ef81aa 0x64405580cb0bde 0x97a27ac1a11a16)))) (q (q (q (w 0x28fc13485ff0362 0x68421d84410b76 0xcec139425f89ea 0x97e26684f504be) (w 0x50a134c35910b5 0x134461e433b8096 0x17be027838a89eb 0x32e06580b319e9)) (q (w 0x11040d681af0229 0x19660d08a3f0866 0x19640d881ad1115 0x202452988e68cb3) (w 0x1ad63cc87f90fce 0x18a432c81fb0376 0x2ac266820b09a2 0x1d0c30285e88cb3))) (q (q (w 0xf4c0aa8a590e96 0xf0440788e7056a 0x14140dd8c07147e 0x8642cc81fb18d2) (w 0x1fe43f388111012 0x68426886290cb2 0x2ac12f84cd0416 0x1e645c483c08cb3)) (q (w 0x213a3bfc629056e 0x19643c5817b176a 0x64c62481fc8cb3 0x5ec5ff878b0156) (w 0x69c0d28629060e 0x6942cc86b50376 0x133426886290356 0x5ee105826b0cb2))))) (q (q (q (q (w 0xb343d38cc30fa9 0x239c39781c5058a 0x20243e18a531016 0x1e643fc87e71022) (w 0x163a0d5c4cd09a2 0x18a46348219044a 0xe142de85dd0356 0x684105825f02f6)) (q (w 0x6ae6a780aa82f7 0x76600481d90971 0xac42ca81bb10a1 0x290446182c50c26) (w 0x11f437988c90ca2 0x8640ec869907a6 0x196c0fa41d998ae 0x22a40e2807901a6))) (q (q (w 0x76405587a70f16 0x1ecc3e1812906c2 0x18a43fc87e71012 0x5ec1c284cd09a2) (w 0x15a46ad41d98226 0x5ec0d086291b92 0x97e3148d5a8417 0xc3c11280ef1b5d)) (q (w 0x1e2a0ecc1d90416 0x83440782fb050e 0x1f542a486ab0f1e 0x2c22105c0d5090e) (w 0x18a410587a708e2 0x82c16284ac8417 0x342c0ec84cd15ba 0x6846c380cb01aa)))) (q (q (q (w 0xa1e2198b868417 0x82e0bd820b0bf2 0x21d2158c16505a9 0x20d45ce44878882) (w 0x12b6468880b101e 0x234425cc1550e86 0xe142e881130b7a 0x16560ec817b0416)) (q (w 0x1d0c4038cc9101d 0x1776468880b02aa 0x277c52d8c7b10ad 0x1e2c2dd86990896) (w 0x1d6414183d308a2 0x20243d987c3083e 0x202c24387f9100e 0x189c46485dd04ee))) (q (q (w 0x13342de85d111a2 0x17440898595101e 0x5ec0ec820b070a 0x1e2a0ecc4d10fce) (w 0x12b413b82831462 0x203c0aa87431992 0x234440387b31016 0xe142de811302f6)) (q (w 0x121e4cc88128417 0x361c2cac0d51b79 0x5ec0ec84870416 0x82e31484d1099a) (w 0x82c2fc82870905 0x25da0ecc17b03b2 0x5ec2e885f90866 0x255430b861c8417)))))) (q (q (q (q (q (w 0xa1e0bd81d915ba 0x4f40258d0f1529 0xa408745dd8586 0x3342ee81cb0016) (w 0x9ac0d084cd0c52 0xa1c2d8844103b2 0x20443d45dd8156 0xa408c8025102a)) (q (w 0xb9443382bd0326 0x5ec52088c90bba 0x248421f844107a6 0x134426681d90156) (w 0x10fe14385b10c52 0x133421f86e7051d 0x16c40ec826b02f6 0xa3c16a443f850e))) (q (q (w 0x76413584cd02f6 0xc4c0188a98851f 0x26346de44418ad2 0x5ec21f828f05ca) (w 0xa1e14385b103b2 0xad41508c170155 0xa3e314861f14fe 0xc342b681d113c5)) (q (w 0x30f221fc005067e 0xc4c1d284d1013a 0x10fc43e8333003a 0x44c0d086290b32) (w 0x7642dd84d1099a 0x2762da817b0c26 0x3b4105898d0541 0x5ec30981d91356)))) (q (q (q (w 0x2c04e844b0b6a 0x3d221fc1d904d6 0x10fc002866d0156 0xa3c309809d0896) (w 0x6b40d381b50366 0x82c135817b15ba 0xa1c4d585b50b76 0x6bc586409d83b2)) (q (w 0x18a43368c8705ca 0x1954180428f8156 0x21f40ec4301842a 0xb94586443f8b76) (w 0x10fc14789f50352 0x5ec0d080ab01da 0xa3e04e81d9050e 0x32a422085250ad9))) (q (q (w 0x278a220c1d7057e 0x185c30f844113b6 0x18a463181ff0372 0x1344266817b15ba) (w 0x274089820b0b76 0x140d080cb088a 0x3d400a8019003e 0x9ac14389ab051e)) (q (w 0x34a4114444183b2 0xd641898c4f074a 0x5ec30f81a10c52 0x64222898d15ba) (w 0x26ac14780f5002a 0x11040d881d904d6 0xb8c30b4229850e 0x7640bd8229074b))))) (q (q (q (q (w 0x8a6147844108e2 0x26fa147c56918d5 0xe944c68441856e 0x26ac2dd822b02f6) (w 0x1116143820b03b2 0x2b7430f828f0971 0x18a408989ab0b7a 0x11140558301056e)) (q (w 0x82c14385b5013a 0xa3e0d0817b03b2 0x33463d8017067d 0x1114055828f05ca) (w 0x16d404e82290896 0x44c0d08629050e 0x5e0ec84d102f6 0x2760ec83a502f5))) (q (q (w 0x10fa089c9f50279 0x14fc407413d8866 0x4f4014810d04ee 0x16f421d8451056e) (w 0x6842da80cd0416 0x10cc08982bf0396 0x274266826b002e 0xa6466040cd83b2)) (q (w 0x940408bfe8227 0x1a1c09e80290326 0x10e421d8113019a 0x3360ec809d002e) (w 0xc342b6821911dd 0x18a449080cd08e6 0x7640d084cd09a2 0x27430f80170416)))) (q (q (q (w 0x1012066cadd02f6 0x278c15c898d0156 0x133431488ef0ada 0x27430f81d909a2) (w 0x10cc2dd8add02f6 0x2ac239830d0196 0x5c10581a1019a 0x23411084048227)) (q (w 0x278c4fb82b9004a 0x2360d280ab0ada 0x44c04682230881 0x32c239830d06ae) (w 0x27430f80cd0156 0x10e42dd89ab0456 0x2b7400b84330876 0x1344266817b0342))) (q (q (w 0x9d200bc20b03b2 0x18a40c8895b17be 0x85c3148c46811b 0x32e4ab833e813b) (w 0x32c225894d08e5 0x2102065c4d10542 0x3146fa80c11276 0x85c04e80cb005a)) (q (w 0x3a46de40cb8c3e 0xba42d785d50196 0x150c30f8a2b0c32 0x18a40fd81cd0a76) (w 0xfcc04684df15ba 0x19c400b809d0016 0x3a455c408d842e 0x2c6de82d50197))))))))) (q (q (q (q (q (q (q (q (w 0x2340d381a9013a 0x2dc2046c2170ce2 0x2102066c1cd138e 0xb40588df500be) (w 0xb5406682eb1b7a 0x19c404e800b15ba 0x2142046c08d042e 0x18a465985990a76)) (q (w 0x44e4208df4819b 0x332046c08d09e9 0x1bbc00b808d0432 0x4f66c38dbc811b) (w 0x146c51c84390bfd 0x321c065800a82f7 0x36f410b8737005a 0x6543148bff05aa))) (q (q (w 0x64600b808d09c2 0x10e40058df505a9 0xa84643850116fa 0x6440d681b50366) (w 0x13840ca813d0c52 0x36f209ec017011a 0x234270817b053e 0x2363778017027a)) (q (w 0x138209ec225107d 0x23400b8223107e 0x16e411589be82f7 0xf9c408860b0b7a) (w 0x36143a6822304be 0x3543148b890efe 0x5ec2b2854f011a 0x23431482231bd2)))) (q (q (q (w 0x18a41118a07058a 0x6460bd8b57011a 0x5ec0c880cd0155 0x33604680170446) (w 0x5ee268808d10e2 0x26340c8c2e7109d 0x7660bd808d0343 0x202c40889b90dd1)) (q (w 0x13543fc87e71012 0x5c06684d10efe 0x11f2105c1d9099a 0x4a411989b70daa) (w 0x1f0c22d84590642 0xb843aa8a170792 0xc1440789bf106a 0x1e7439482210e0e))) (q (q (w 0x554378870902e6 0x202c3c588111a32 0x1fe43f387b3100e 0x7643bf820b09be) (w 0x23406a80cd02f6 0x1674211801709aa 0x30200bc4cd09a2 0x1140b1408d81d2)) (q (w 0x33618e8178808b 0x5ee24b8bf30935 0x22aa0ecc37d1101 0x135427185ab0456) (w 0x353c5ff420b8b3a 0x97e00c83be8453 0x9ae5a58705142d 0x15dc195885901f5))))) (q (q (q (q (w 0x86610c863681f7 0x1292114c2291b5d 0x31456742758732 0xfcc1488c84850f) (w 0x2f02147c0170486 0xa5c27942918afa 0x38c32642a181de 0xc7466242b9863a)) (q (w 0xc0667c879485d3 0x1fb2190c64f0851 0xd5e314806500f2 0x1b421d2c1c50f7d) (w 0x2a02202c06f00ea 0x243444e870b1256 0xc7e18f84008853 0x29043988321133d))) (q (q (w 0x2dd2219c07906c2 0x20ec42a83c5009e 0x10ee14b8d368873 0x30a221fc95d00d5) (w 0x1902220c007002e 0x111613c8bad1b12 0x112e0e1807117f5 0x14b222cc0dd1a25)) (q (w 0x328a22dc38f072e 0x12cc6c6447189be 0x12e600b862a88e7 0xc4a279c1c510c9) (w 0xec21a7c845069e 0x15ec60944f58d9a 0x149600b8c8a8a03 0x14ee26683ef1549)))) (q (q (q (w 0x36a22d8c87d1749 0xc4a2eac3db0bc6 0x1f522eecbbb0d7a 0x3545ff461781aa) (w 0x15f42678a028c6f 0x1966206810e8cab 0x202c40488e10e55 0x19b62c28a6a8cb7)) (q (w 0x1dbc3bd87230ef9 0x1af640086268d0f 0x248a36ac0191209 0x23fc0128b6f0832) (w 0x3ac05081a51226 0x165431b8083004e 0x10b220cc5951a22 0x34442ca46e78dc2))) (q (q (w 0x21cc56a898e8dd3 0x9c041833709a2 0x324197846e866f 0x65c48988ff004a) (w 0x20c013833705aa 0x3ac37480d50c6e 0xcde2098658804b 0xae197802b06b1)) (q (w 0x1f2a012c0250b29 0x9044d58d4b0172 0x11be2be8a2c865f 0x15a32cc0871abd) (w 0x217c1b9805b1066 0x101c304405b80fe 0x29c435b85c70a7e 0x36143a686a905f6)))))) (q (q (q (q (q (w 0x3614390858d0a1a 0xa142f287a08a1b 0x21e44328d8a8bcb 0x2fec26d4609838a) (w 0x19040c086691a42 0x71469386090412 0x91c4c585b88c13 0x165c0fb81d28cd3)) (q (w 0x15dc57b83710aca 0x7de39f85fc83a7 0x203a377ca0b1815 0x1a2e3d9878b0d16) (w 0x167c2e5c73d0b95 0x2f6c2978d4316b2 0x19443af89390aa2 0x1bce166872f0a92))) (q (q (w 0x16322e5cb590b95 0x350c379859f0db2 0x24e43928bdb0a5e 0x102c2a486510ebe) (w 0x18c41ca82cd0e5e 0xd3453d459f8aa2 0x1c942c683950b3e 0xb34397840b0ebe)) (q (w 0x21aa2cfc5510c62 0xf543a5463185ca 0x6bc18346d9893e 0x2b02382c10d0de7) (w 0x12c4669472385c2 0x1cde3128ba48e57 0x218a377c21d0ddd 0xeba39fc01f0032)))) (q (q (q (w 0x33421d7c3dd01b6 0x1b6c20043dd8b0a 0x1c9e393862a8eab 0x36423afc12902e1) (w 0xd6c4e0476f8af6 0x125c43682be8eff 0x270c297835b0376 0x51c351478f8aa2)) (q (w 0x16fc39747958292 0x1f2e2bc87a68f43 0xcd62c083350871 0x1eba21cc5011019) (w 0x2032280c7bf05e6 0x12c444244838906 0x1eae0e287aa8fbb 0x8d411682330c11))) (q (q (w 0x194c3d5867f1272 0x21dc40646098a92 0x297454287328fdb 0x94c3204801846a) (w 0x202c283868a84a7 0x234440788a9100e 0x1e2422b88028d17 0x10be217843107b6)) (q (w 0xf0222bcdc3056d 0x1e2615b8457047a 0x23441718c351655 0x35449487890f32) (w 0xada3c4c1bb056e 0xa7415448159b9a 0xaa615b83c10f16 0x20c643288310d71))))) (q (q (q (q (w 0x20ee15b80d50f65 0xada422c9951061 0x21663cc88518446 0x30d415b80d51b69) (w 0x3544688c350492 0x216442881e7056e 0x216e18282b690b3 0x184c1c2485990b2)) (q (w 0x13843f385770b2e 0x924428883f00f2 0x216415b80d505c6 0x1f9c59b877090bf) (w 0x217c1e0807900d2 0x213c0a7898890bf 0xb9c12380b70166 0x216415b80d505c6))) (q (q (w 0x38c15487f490db 0x3734403868f01a6 0x20ec1158789056e 0x17e2154c85f10da) (w 0x92405f85d106fe 0x23443cc82e3048e 0x216415482b701aa 0xadc111885a817f)) (q (w 0xaa622b83c08493 0x203222bcc071019 0x214c49a45bb8b76 0x165c282854f09da) (w 0x19ec38488510b32 0x2054403818703ea 0x3543d988090f12 0x1a43f38577056e)))) (q (q (q (w 0x13b60f3858f0ee2 0x89c6b981b50e59 0x13b63f382b709da 0x163e15b82230c35) (w 0x2fc2db86130609 0xadc154858f0446 0x201a154c4e709c2 0xaa615b82a91b9a)) (q (w 0x14ba2fcc83f100d 0x61c26b81f50e26 0xaa440680790bf2 0x1e24111858f0a9e) (w 0x3543d9880909da 0x26f45ad42a9856e 0x1fe45f8879c89db 0x4641e986070236))) (q (q (w 0x1f0c11a82b30b52 0x23443d98c35101a 0x16f431480d51012 0x243444e82a91886) (w 0x1e2410181f10cf2 0x79c05f885b09da 0x163e1548799056e 0x16ea2fcc9870559)) (q (w 0x168e1e984d50b46 0x7c2347c2a90f31 0xadc34f88a5130a 0xaa446847138f12) (w 0x231c2458cfc8e5b 0x1c4c1568235101a 0x1cb414e87b30f86 0xb1405f878901aa))))))) (q (q (q (q (q (q (w 0xadc2c7868f05c6 0x163c0c8868e8917 0xe8a0c8c48b056e 0x7d40f88783041e) (w 0x1e2415b80d50917 0x1a43b8458f8552 0x1c4e11082b68d1f 0x1cb40c887070d1d)) (q (w 0x16f44224191856e 0x162c34682cb04ee 0x20c433c89410a5e 0xb2e2ef886509ae) (w 0x310c15b85f10605 0xb2c403882f0552 0x80c0c887890f86 0xaa461a84e5101a))) (q (q (w 0xadc0f380bf09da 0x20ec40482b7060a 0x231c2e8837e89db 0x344033890886ff) (w 0x7d4103827b001e 0x60c0f78bd504ce 0x6443c4851b09f6 0x9ec51b4067846a)) (q (w 0x1a34299852f040e 0x19c40384d70596 0x177c15487890eee 0x19c40340d19012) (w 0x34441587710596 0x19e404878903ce 0x1302068c68f0b1d 0x289c3fa831501e6)))) (q (q (q (w 0x11b42348b2309f2 0x344510851b08a2 0x1b8432580670f16 0x1a8434e88a51272) (w 0x1f0c11a82ad0d3e 0x3541bf880d09ca 0x180c0c880bf0f12 0xadc27682e3058a)) (q (w 0x27943c540679076 0x13b4173879d02e6 0x19e3968067056e 0x18d405fcc41056d) (w 0xaa4033879881a3 0xb3c11882ae80cf 0x7be1e986e68323 0x442103c49d0851))) (q (q (w 0x2234406427b91aa 0xb2e14d82b68553 0xadc03385731711 0xdfe03c875e859f) (w 0xc1c17387131311 0xb3c3cc82cb0606 0x286415b42cf856e 0x19c16783c111a2)) (q (w 0xb2c12488d080cf 0x2342124c2b70606 0x1e9c18380bf1796 0xadc12482e300ce) (w 0xadc03387a7042a 0x9266fb87a6817f 0x19c3d386810c69 0x87447c80bf056e))))) (q (q (q (q (w 0x2fc31a8579056e 0x2032165c0670f4e 0x310416542cf8b6e 0x19c3d382b7043a) (w 0xe161c2880c8597 0x34616580bf01a1 0x1e9c10e80bf0f31 0x19e06882b700ce)) (q (w 0x2fe4ac85131385 0x14b43a586050e2d 0x19c1b086531272 0xade5b8880c81a3) (w 0x1f6a165c4411019 0xf063f087d90f42 0x10a60db81b5022d 0xbec1428a9d0bc1))) (q (q (w 0xa1635b8b5900ce 0x68a000c001063d 0x22540b841a3842a 0x7f40fd80650306) (w 0x373a10ac6290376 0x28f4413431f80ce 0x2072220c067103a 0x16fc38b44c1993a)) (q (w 0xaba276c06707b6 0x1d6a27cc129059a 0x144e03384a10ab6 0xd8e093836308f9) (w 0x8621d7c123075d 0x1f44ea42198526 0x8d40f68a4e8ab7 0x20320f6c06714ba)))) (q (q (q (w 0x16d440643ef87de 0x163e2dc880c8b17 0x176a26fc4df1019 0x21f440645b58b3a) (w 0x13962ce84e48b6f 0x20322d7c5af1019 0x16b440645b38b66 0xbee03382fa8b5b)) (q (w 0xff2125c59d0495 0x174440643fd8b3a 0x174603385ea8b73 0x179a2edc0670bd9) (w 0x19c2f445e180ce 0xf9e1f3880c8bcf 0xfda1f5c3eb1019 0x16741fd43f78b3a))) (q (q (w 0xffe2ce83fe87f7 0x20321fac3f51019 0x19c30743f387e6 0x1636033858c8bd3) (w 0x18322f5c0670c15 0x90440645ed80ce 0x174e2e9880c8483 0x2032122c2451019)) (q (w 0x257440642438486 0x138e2ce84e28be3 0x2032305c9a11019 0x19c240460d93ae) (w 0x183e515880c8903 0x12ea31ac9931019 0x19c37c44bb80ce 0x1a362ce8aae8d03)))))) (q (q (q (q (q (w 0x132a347c59d1579 0x19c6c244cb80ce 0x14fe033853e8d3b 0x5522a4c0670a91) (w 0x19c313415580ce 0x1a7e0338d188c4f 0x2b1a329c0670ca5 0x19c34d46a180ce)) (q (w 0x1be6533880c8d37 0x2bea389c59d1605 0x1d84406472d8b3a 0x1d6e5b6880c8e97) (w 0x2c1a3a8c0670ea1 0x2edc406475f8b3a 0x1bfe2ce86fe8ec3 0x20323c1c59d14c9))) (q (q (w 0x238c4064789964e 0x20562ce89a28f33 0x2bb2415c59d12e1 0x16742fb482f8b3a) (w 0x18562ce86148bef 0x1c5a356c0670d59 0x231c406471780ce 0x1de62ce87789063)) (q (w 0x203241dccb51019 0x167465f44bf897e 0x214666d880c908b 0x2032429c86b1019) (w 0x30cc40648599616 0x217e2ce8cf090b7 0x2032435ccfd1019 0x19c3ae46998d32)))) (q (q (q (w 0x21b6682880c8ebb 0x1e02438c0671735 0x3594406478180ce 0x21d645a880c90e7) (w 0x203243bcd991019 0x19c2e6487b9a96 0x21f657a880c8b9b 0x1eba3d6c0670f59)) (q (w 0x19c33b47af80ce 0x1efe03387be8cef 0x1f32442c59d1655 0x167441147cd80ce) (w 0x22366f8880c9047 0x368245ac06714c5 0x16743f448c38b3a 0xece2ce83b28fd3))) (q (q (w 0x1222463cb3d1019 0x167440b44898b3a 0x2346499880c902f 0x2fba471c59d1445) (w 0x167444348e78b3a 0x23be651880c910f 0x2032035c06b1019 0x19c5fd486790ce)) (q (w 0x233e467880c91ff 0x10722f9c5f31019 0x1674663441d80ce 0x244e4a4880c920b) (w 0x30ba48dc067134d 0x265c40649218b3a 0x7562ce81d49247 0x147a45fc067117d))))) (q (q (q (q (w 0x16742a6451f80ce 0x24a65d1880c8a9b 0x2b12466c8cd1019 0x19c33e492b8b3a) (w 0x24ce0338a5c8cfb 0x20e2331c6631019 0x19c18b483980ce 0x24d60338962862f)) (q (w 0x240a49dc0671495 0x144406490380ce 0x25262ce8a9e80a3 0x3ca02ac59d00a9) (w 0x167457840f38b3a 0x1cce0338732929b 0x2bca25bc4b71019 0x2da440649578b3a))) (q (q (w 0x5ee2ce817a92bb 0x203216bc2d71019 0x10fc40643ab8756 0x250e0338942887f) (w 0x28124b1c0671575 0x19c4df497180ce 0x5e00b880c930b 0x112a147c28f1019)) (q (w 0x12e4406444b80ce 0x11ce239880c8973 0xe92318c6311019 0x11c440643a580ce) (w 0x17762ee880c88e3 0x365a334c6691019 0x19c2cf498b80ce 0x1496292880c8b3f)))) (q (q (q (w 0x1af62ce80670d79 0x20320fbc1f71019 0x19c28645b18b62 0x263e2ce89e88a1b) (w 0x20322e5c0670b95 0x19c36c432f865e 0x14ee29d880c8db3 0x2032393c7271019)) (q (w 0x19c280476f8ede 0x1eae03387aa8a03 0x2002304c0670c11 0x16742ec406780ce) (w 0x1ef430387d88b3b 0x192c0aa45d98fa6 0x73441785b09003 0x26462df85e6901b))) (q (q (w 0x34f24c9c2350901 0x1aa24cac65309ae 0x50c0b249978d3a 0x141c56f40b18162) (w 0x1f1435c87a88287 0x8d44a147a98f8e 0x267603a81709333 0x16fc35182750bd5)) (q (w 0x267e36e815484eb 0x42c04d49a18eda 0x259614c89648217 0x162a4d1c22b0b1d) (w 0x87c6b149a787a6 0x26b61ba8cd29357 0x161404289fb03fd 0x26f642486529373)))))))) (q (q (q (q (q (q (q (w 0x19da4dfccf30f85 0xf6c39949c180ca 0x273e03486769387 0x3572275c9bd09d5) (w 0x192439c870f13fe 0x2ffa387c2790cce 0x25ec2cc4947928e 0x251c11285210142)) (q (w 0x2ffc6de8ab1005e 0x2592290c009000e 0x184062815f016a 0x14841738ac31b5e) (w 0xc4a030c009096a 0x163a05ac2271bc6 0x15a430d45218baa 0x14843e14569844e))) (q (q (w 0x189407487f5047a 0x12a43fc880f12ca 0x2d4063840f0836 0x18c003849d109e) (w 0x2e3400489890ad2 0x18416a80d50f66 0x89c4fe884e80c3 0x283a05ac2d51312)) (q (w 0x31e05a82e70532 0x31e06382d30169 0x43c113c0190015 0x3004050815900b2) (w 0x2ffc6de802f044a 0x12cc25a80610626 0x1d2a030c0c7016a 0x201c03286110d92)))) (q (q (q (w 0x2842cd8c2109c2 0x2bbc1aa84510a2a 0x119c40487f5044a 0xc4c017806115de) (w 0x12cc0638bff1b7a 0x18605a84b50962 0x240a05ac1a11b79 0x4a420e40c783da)) (q (w 0x136468a85a682b3 0x2d44f282d48343 0x2dc43640b59312 0xb4e3cc87ed11de) (w 0x1c5a1aac5bd1345 0x1c521ebc3d70816 0x2f5c130441b869a 0x1c2c49982f10376))) (q (q (w 0x189c44e81550c96 0x2cc12544a9846a 0xfda28ac2bd02c6 0xa408643f7881a) (w 0x73427281888053 0x62631481fb03fe 0xbea0fdc71b0d3d 0xf043ef4521932e)) (q (w 0x15a645786268783 0x15444ca45d592b2 0x186e0ef81c88c23 0x1e9a312c49d027d) (w 0x83c4e746c99182 0x1c2e5f68bfe841f 0x25fa38ac99f0859 0x3ee26880fb10ba))))) (q (q (q (q (w 0x165238dc07f077d 0x133c36a474b81de 0x1fb6075800a8f33 0x217606a80b91b7a) (w 0x3541be870b077d 0x195c0b0486d800a 0x143858bff00b2 0x58232bc0d505aa)) (q (w 0x195a029c04900a6 0x21b460d83f90826 0x2e43a5885d0caf 0x21761e981fa8e97) (w 0x110c06787f5062a 0x1e6407e474b8e96 0x1dd23ccc74b0172 0x1d9e3b387730d72))) (q (q (w 0x2f3a0ebc1d7105d 0x1214267849706de 0xb9c4bc8456890b 0xfec4f68303048e) (w 0x2e40648103020a 0x40c67384848207 0x140478bff1312 0x64010891d09c2)) (q (w 0x1e642c080b901fa 0x6b408b41038e96 0x10362068413090b 0x33c24284510e29) (w 0x23c00a87f507a6 0xaa242c0b901fa 0xc4c24281050362 0xefc050836f081a)))) (q (q (q (w 0x8400a808f0206 0x1d2c05c80fd0032 0xc442be8ae08207 0x1cfc2a18384881b) (w 0xe2436a80ab0402 0x14047840d077e 0x3f400c8021003e 0x104418883ff0e96)) (q (w 0x6605c810307f2 0x2e4113401f8522 0x6422183bf0043 0x1c5c5f3877a811f) (w 0x1d9c26b81430a0a 0x554384820f0eea 0x1a540c388a7030e 0x202c40387b30a92))) (q (q (w 0x1c6c36f87a712fa 0xf4c067897f011e 0x110c21b84d10e96 0x7c00c83ef09ca) (w 0x17ec1418d02811f 0x9dc0c385bd0f1a 0x8d467982670b52 0x3b41ac85050f52)) (q (w 0x75c3d3800b002a 0x23dc01083c50b0a 0x5543d986950e12 0x2e41e980cf0a92) (w 0x123c221843709a2 0x259c1f2836f0626 0x1394047837d173e 0x641f7874b003e)))))) (q (q (q (q (q (w 0x8602982d4802b 0x5840298043077d 0x23e0f687c280a7 0x1ecc029830102e2) (w 0x5c404787b28207 0x1a7c32781030232 0xc44067866d0f4e 0x110c347840f0826)) (q (w 0x6400a84d1086e 0x2a047c74b003e 0x23c081c38904be 0x110c34783110172) (w 0x6400a84d1086e 0x2e4081408f803e 0x10dc221868f0622 0x7c00c801509a2))) (q (q (w 0x14e09980528207 0x23c403f8ab708f5 0x255402989890ff2 0x40c34f86f11162) (w 0x255c209840f011e 0x134405c83d30d1e 0x6400a8443086e 0x1dd4304877c80a7)) (q (w 0x21c5ec408f8ed2 0x9940a9808e8207 0x201c4058187041e 0x2ffc4c481030f4e) (w 0x26c2081c5490d2a 0x1fc38d83730092 0x33c19a81030093 0x3ec00f843709a2)))) (q (q (q (w 0x64221805307ce 0x1ecc05c800501ea 0x2ed44c440fb8e96 0x3d402480fb17fe) (w 0x110c3a580b9000a 0x14e00c805307ce 0x2e400580ed1b5d 0x27a07dc01900a6)) (q (w 0xe241cf8ad5035e 0x14c00a8443077e 0x89c00c80fb003e 0x7ea00ac0530172) (w 0x2ce45ff40199b4a 0x28042dd85b7176a 0x29542be84e1119e 0x134400a84470776))) (q (q (w 0x2c6568c44803f 0x14e00a84d11402 0x61c10786ad0ee9 0x14c403880b0f66) (w 0x111c3d38315003e 0x295426885850afa 0x325c49e401f802a 0x2e6268843c80a7)) (q (w 0x13442c2808700a5 0x99c11a87c280a7 0x192c40387b3030e 0x7c31540fb82aa) (w 0x3f465b84d101aa 0x19a200fc0d5000a 0x584170885501f6 0xdcc3d380d502be))))) (q (q (q (q (w 0x138434c410380ba 0x2e44b0857d01f6 0xdcc081804b0266 0x7c08284691082) (w 0x33c00a80530f4e 0x35400280f501fa 0x1746df8c3c803f 0x3d407e81091082)) (q (w 0x14e00f80d5000a 0x1407a81070de5 0xff4035405d81aa 0x3d402e88908173) (w 0x14e02980d5000a 0x3d400f88fd1879 0x30f202ec0d5000a 0x1740ab8dbf003e))) (q (q (w 0x1407a80530202 0x1504481401f81aa 0x3d43ab801e80a7 0x204200fc0d5000a) (w 0x2e202ec5e70b7e 0x162a05cc311095e 0x254442740f58b7a 0x261411a87c301f7)) (q (w 0x1ecc14c81ad1bee 0x6b407d410381aa 0x35ac16740fb8532 0x241c3a1822b100e) (w 0x315c0aa89850b06 0x9dc14c810301f6 0x37dc40780d51016 0xaf207dc6ef1552)))) (q (q (q (w 0x40e16282f112de 0xaa20a9c65d1449 0x1b84115842d07a6 0x55e06b869f0902) (w 0x2c420d7c0e30901 0x10d45fb41d793ce 0x295400a88ba83db 0x89e07181fa8403)) (q (w 0x10e212fc4b10169 0x2cec41d42918336 0x2b6c5f58b94866b 0x8f43ea4373833a) (w 0x16f458e43899022 0xe7e39984811342 0x14a1ddc01709a5 0x2640678bdf0832))) (q (q (w 0x6b40d987a70c6a 0x21440a08335032e 0x18c40a889c7096e 0x14e099811910a6) (w 0x290c5ee85710a95 0xb2a04cc1d10702 0x5061f9844f0656 0x30da0a8c6291179)) (q (w 0x2ac1dd8229042e 0x78c1068560832f 0x6ce2bd84b8835b 0x1c603b80710c71) (w 0x142c27483470bc1 0x11f401b8d0680ef 0x114c4db887108f6 0x230a0f1c3db08aa))))))) (q (q (q (q (q (w 0xf9605583358526 0xd6c2a185331039 0x24e42f6849d0932 0x135434e86530e9a) (w 0x62c32243e78376 0x38c51282671a2a 0xffe33e887887f3 0x3372206c065121d)) (q (w 0xb14156441181d2 0x1c0978c18886f 0x90c45944398012 0x90c137443d81ce) (w 0xfcc046426f81ce 0x110e5c98548811b 0x1202029c0531245 0x7a1aac53f06aa))) (q (q (w 0x354123401f8012 0x111e2c28da2848f 0xb52227c0d5105d 0x26a242c0d5026a) (w 0x1c2c0ec805906a6 0x145ff82d50cae 0x126c2f880d50012 0x1216242837d099e)) (q (w 0x205225bc577193d 0x24267849b002a 0x257a25cc48506fa 0xdf4043c4cf010e) (w 0x236c09a84b88a17 0x201c106826a8a67 0x202c529880f11c2 0xc540f689050faa)))) (q (q (q (w 0x1e9c06a86370e36 0x26439d8855000a 0x125c37d885509c6 0x221c267813b06fa) (w 0xdf404384850a66 0x133c39580b4810f 0x26625c808706fa 0x21c04c81350169)) (q (w 0x25140478776810f 0xefc1958a7903b2 0x5ec207850b0f4e 0x126c5a887b30012) (w 0x2efc2bb84cf092e 0x2112047c08706fa 0x20b44124099905a 0x1de43bd40998132))) (q (q (w 0x10d41df40998132 0x142c3d380991056 0x5ec24b840f0aee 0x2efc2a4867f0012) (w 0x22e41be84cf0936 0x238438b85ab0456 0x23dc047882f0376 0x2ffc5a8800902aa)) (q (w 0x21c5df858107a6 0x23e1be84cf0936 0x1fd43d980e30031 0x21c1e9808f07de) (w 0x661be84cf0936 0x20443ce88b50f85 0x127458888ad14a6 0x6429b869d0e9a))))) (q (q (w 0xdf4267849716a2 0xa6413d8302811f 0x7b416a884f0012 0x125c0ec8961077e) (w 0x164c00a808f110e 0x23e1be8005099e 0x23c38d832b02f5 0x641be8009099e)) (q (w 0x26607187b2811f 0xc543fa83d303f6 0x23c38d85f10936 0x21c1be84cf0032) (w 0x3f414c81148033 0x24002870b010e 0x23e00c807f1b5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(10,14161666199),(11,14967038066),(12,986402128183541899),(15,106113409409163),(16,990903531337842827),(18,13893034119),(20,828746454143238279),(21,8560262141533687586951),(24,8892303533211192443025),(34,66498963705999737037684882),(35,792727552393306248),(36,7822351841237635571851),(40,999901933895303246),(41,842273747042017394),(42,70730646814484620961644594),(45,8781650092016234799243),(46,13873086517063852032056),(48,16980517085),(51,549711876442984031727257051178),(53,995415378846400626),(56,1751943688910684175),(59,113652235457531251960594505),(61,23575750664013640577925126),(67,120410416275595),(69,1121499123901980838),(70,64986330538815023928729714),(71,66196658581224919888126088),(76,12214525975),(78,122607291736199),(85,14966702233),(87,963870385950072966),(88,66498963705999737037619338),(92,66801084584032741841150098),(95,63145672574341237362310819491322019900),(99,4243016879570935824406),(101,7932928700348475007112),(102,12618036865563303231567),(104,37783175096033157212422223),(106,1581239),(121,9335038907277064642675),(122,124258907758706),(123,16175128751),(124,129207314800838),(125,15705055407),(129,93698650796019504145473591),(133,8006576060656281305228),(137,7933018772341022417032),(143,9335137998014812201105),(150,27202970889757340920266758),(158,16175128721),(159,76170444067907463783071892),(160,69521425950594335457304690),(161,108203325485551235583762470),(167,869278850789572753),(168,8670974120176542671014),(169,93700901469985510829514802),(170,420),(171,626472919716927443170583044121),(172,50583642456123),(173,569519521608706322432867811528),(184,157231907782670),(188,1540279456911474758),(189,67103463626397585247453299),(191,999917328266371207),(192,27112407084),(196,4685788804386189397745348325458035),(199,34458149238030938830897191),(200,11585073224685896048666),(203,122610177482866),(208,8195009662498524297147389449748524),(209,1450159),(213,14966857881),(214,37480722140570882396266543),(215,47832514355250),(217,129208120172658),(231,119311441666240),(233,72846451601408981753872522),(234,70730351788230511577882739),(235,8671010167668145250461),(236,8191340770858311590027),(241,57491565274013368737156950738342133766),(245,130845172359183),(246,1035947225468428422),(247,1932160244524965910),(251,616567892599378012461369319538),(253,47834259308566),(256,127008090284239),(259,8458391237142673787398800298926106),(261,111834013960417611940257874),(263,508963386433069073),(265,4132358931477682290704),(266,6288255146238597554532786523955222),(268,1085490118025142425),(275,47834259308599),(276,1433744),(285,11585361481452877209647),(286,16980123835),(287,119854485659731),(288,102816619585650),(289,100617327632498),(290,102816350888050),(291,106115355795602),(292,16711688238),(293,100067571810419),(294,136905372565657),(297,213309349896236),(299,9150512907648506642489),(300,127243722429311588778786836),(303,16980353243),(308,4787223137138912663617736597930120),(311,828762947018973298),(312,828762948696719399),(314,7707625170971705306018316785516572),(322,4237642536536581450522740695042061408007585844),(323,6936818031167041331340),(324,2361439976303886696472),(325,4427506839406015512600),(326,8892330556458223673479),(327,8634044614227690414194),(328,1058472919313735794),(336,616564568016507608981965299865),(340,1139547609016713330),(341,91276076326414622486913038),(344,990897483755503756),(347,842266599142613106),(348,31435871731116144759070767),(357,8486470661086043594866),(359,134155586650226),(361,8338914727845095194738),(362,1573020),(363,9334894770645156020338),(364,1558296054712582170),(365,1071983716048068679),(366,4575067281746565627932),(372,886401642377635721902182555727),(374,76170997470230226033410202),(378,136905574113433),(380,9187437916593593720982),(381,1441187618913452080),(382,842273747645841542),(384,119859250954267),(388,12027736546106740891654),(389,216059672625224),(391,12282372246),(395,4612203991214515216463),(399,11806425149670160793647),(400,129660504260980009196535822),(402,15052930516600733884422),(404,111829881506892948957519927),(407,8338910223695779127410),(410,837770147750158451),(411,959382729375531144),(413,981886983751221391),(418,79723988656143),(420,108816532174566936611143718),(423,1058466323519627468),(424,1049465170840576134),(426,63473070155292609173970966),(427,1004399485336018959),(433,1558295504352829451),(437,32039633624114613744893962),(441,71032730817071915745009831),(447,10551947481162623344662),(449,71939757146614470372573283),(450,1099002566376079474),(451,70730351788228314701971594),(452,12550373440),(462,1071985919098724522),(463,616528899539132577154924429334),(464,864787895008985224),(465,8855473083357954695207),(466,481918149437284378),(469,139104932790386),(471,104584702257691367991533587),(472,1504245711217672206),(473,846820507706404471567714803734),(477,122610177917042),(480,623996742056138868812214173756),(486,1135020365459718257),(487,378345254753468432),(491,517967839459205205),(494,999912930018713745),(496,34458149440711615975153682),(498,1004404983767179379),(499,39881444522808717238306872550484738108),(500,999917329071677587),(501,120410819158130),(503,120410953375858),(505,118211661160562),(506,120410684416114),(507,981904030141407347),(508,6287836686234260446678971253407754),(509,963886882650996851),(510,981901281160478835),(511,481917598943272974),(512,846853145309220564801958363154),(514,27506272503543844068458511),(518,11142477494095115051046),(520,67103537417881881115041939),(522,1414190210337841178),(523,9335052420824927043738),(524,117661637206151),(525,1612345298024849481),(526,50583642456090),(527,12765628834200420999227),(528,73752592536779443454320793),(532,128107601404052),(533,12765664863547799822362),(534,1540279456911474710),(535,846825948315481241548315213846),(536,1540278906820018198),(537,58032387354609374378450970),(539,1414234190802993194),(540,1139513522344140947),(541,1121523313090437255),(542,1121496922798055538),(543,8154429267762761384050),(544,623994323983066610743913406543),(545,30790016876566),(546,960732746783178471124440047654),(547,932341891634348167),(549,3800385095994014294027),(551,7121285479051029528691),(555,1135043460707270770),(556,11437373171306787553299),(557,199018786078797),(559,17833574512392820748337158),(560,1139531114798792861),(562,1504311682250915854),(567,1062978719575564427),(568,1058472916428152946),(569,1139527816330846322),(573,1558296054712647754),(574,1558295504352788506),(575,563016481593032760),(576,30790016974870),(577,9335174026812032729202),(579,76473450493254742402875598),(580,8191336271652905345139),(581,747788327763868571996120236046),(594,3431499767861029175324),(596,589312354443842417507124568090),(598,113648177709826069652488308),(603,1085487920612229259),(605,544983387359035417),(606,9335110969269954388122),(607,986407080079450226),(608,9150666053128802877545),(609,12765628834750780792858),(610,1558304301049856011),(611,12322888959833657655343),(612,1540279456911474743),(613,3357699279667998572614),(623,129208120270962),(625,15436898419),(626,15705333875),(629,57181517660198),(630,4612231017210795745367),(632,11437499272096353927190),(633,91277847448039477437923375),(634,1932087675817869326),(635,616559730283776518244101374091),(636,11585118278275161350194),(640,2398342467801598705690),(645,120410416210059),(646,309521583996839002461234987056),(647,4427691511731091570732),(648,9335110971468507898056),(649,563013732679770189),(650,66497856896849515814010995),(654,9187564034979037544632),(655,747786514375157185341655736334),(656,35738154893360),(658,129207046103154),(666,11142342370713533800486),(669,986406525491798130),(670,130305953980587),(671,66528238829624),(672,113259361722383),(676,432),(678,4665503920111754023666188860063859),(685,61057211016662830317445259),(686,34759827421229969580310534),(687,33853944816845430664527916),(688,4575296993366718709804),(692,381),(709,134155586912370),(710,1657386792527921200),(711,134154512908402),(712,103367400792108542871592982),(714,1499288),(718,9335169525961721348211),(719,2535598340221989594370845293576240),(721,97863179329587),(726,134705409843314),(727,134705409581170),(728,71031291772857637833588850),(729,124808731189362),(730,138554908508275),(731,842271545871089778),(732,139104933027954),(733,124258908258418),(741,2535598340524442603861469882122289),(742,931043344219167655751412285492),(744,1693419988130136120),(745,136905641074802),(746,563012083009683516),(748,777497074875311477968066723887),(749,1693419987324829752),(750,1058472920589369458),(753,104878779481598909382877239),(754,517290344743233387603466977292448157933625),(755,1693419988130267192),(756,1711436585126035516),(757,1711436585663037500),(758,1711436585662906428),(759,1053962173398212751),(760,986406529451376754),(761,990912328974811250),(762,9298240007917839073450),(763,9298280537015010918515),(764,777444480735476554943577538566),(771,11585037213481465954351),(772,4612194984013112729647),(773,8338928240844812271730),(774,8670811988389457387634),(775,1139547610761887858),(776,4612203994514123972650),(778,134705007009907),(779,1499200),(781,10994750418568285085706),(784,76473708738656327737770163),(786,76169411023201795163979869),(787,416),(790,563016481593196636),(791,28723617905),(793,544997684231733304),(794,842273746773524594),(796,213856219643910),(797,103372345096015134195335223),(798,216055242899462),(799,218254266155014),(800,26038665260),(801,4206118886174890491922),(802,222652312666118),(803,224851335921670),(804,27447951404),(805,3449143),(806,31435871654542306642878486),(807,3514655),(808,3547451),(809,424),(810,129207314800775),(812,113812004266123),(813,109417084915129658790273098),(814,136352328237113),(815,3547423),(816,16711688344),(817,1058473471284396146),(818,12282290222),(819,26911080492),(821,3187015),(823,3186983),(824,1058442681200550027),(825,7637659195779690143878),(827,463901001410535438),(831,3547439),(832,48384350666807),(833,103366643605651),(834,213310893555784),(835,7505115550092362133623752429551632),(836,3252597),(837,74962256289190369471160367),(838,9335169523761758765171),(839,67103426741923787801411699),(842,3547447),(843,9298276032309361516649),(844,8338874179505261527154),(845,32438948806682),(846,413),(847,428),(848,931043344219167655751412547668),(849,14020088512500852293692),(850,21273935916),(851,136355885244595),(853,3547457),(854,517972787932479526),(855,3099395317538511470598),(856,218258695880776),(857,3285347),(858,9298240005717674803242),(859,224306009833544),(860,108203104088588605979025455),(862,70730646931578211273465906),(863,91281500304216125042147366),(864,1139547611365736648),(867,3383631),(868,14899863598),(869,3481935),(870,3514703),(872,27506272503542194532073478),(876,4612167953621134778447),(878,3449175),(880,3514711),(881,1121518915044114607),(883,1932092624492707862),(884,16711606407),(885,856730677555863171585989828686),(886,224307956056143),(888,3514715),(892,124259109585010),(894,1824024375511933004),(895,9187460451637516640371),(898,869295893421146260),(899,16711688337),(900,3449191),(901,932350685781024902),(903,4126125166683064173642484422395012804478689324),(904,3383659),(905,69823657419017042332819571),(907,63779392733266),(909,932356186828841099),(911,139104396099789),(913,1085473625619013777),(914,3481969),(915,76171477220684131839893618),(916,1179673),(917,9335052420824390131869),(918,67103500542410331765948531),(919,563013732679901244),(920,3506368),(923,71031291772857638706036870),(929,3449209),(930,96766755143695),(932,8486502194534135013582),(935,563016481593065532),(936,4243215057748501389391),(937,69521425950599287017750662),(938,1010262439420710375717817466898),(940,544999334170386520),(941,8191340768108660023410),(942,32989308665882),(943,9335169526510537777267),(944,124259378307186),(945,1040449725315375251),(946,846820508149126327687409426454),(949,1080969473349509184),(950,12618090910408166268950),(951,71032915262005098922950770),(959,7505387883296789250697935456788507),(960,481918149437308975),(961,623994324019996184869802205299),(963,117659959230487),(964,8191345281052122964082),(967,63145672581771598898732953907856498786),(968,136349912072312),(970,14020088512500851777563),(976,4612231017211802509372),(978,1697887849535553558),(980,7261682063565781206096727329161263),(981,4612167936026800963631),(982,517972787932512298),(983,26391433527334),(984,1080983769819512859),(991,32989308600346),(992,1085494516071473297),(997,16175194158),(998,517946946456313882),(1000,846816881224440323224990384150),(1006,9335038895728836690060),(1009,8117274542246028517515),(1012,70730646814484068185931814),(1014,824242854582960266),(1017,1288072927291588630),(1019,8486466127797655748697),(1024,311),(1030,581888342461598770553766887558),(1033,76473450479738995181469900),(1034,837770146072379507),(1035,4665503920111717103122904545017971),(1041,7505115550093174195750185911320626),(1047,6899902032168378056819),(1048,1139547610090455154),(1049,1071978770997797003),(1050,136354877808745),(1051,1058470170803527855),(1052,463919145969901590),(1054,12482994203),(1055,16175128752),(1056,119311441690777),(1057,13872496542763753201752),(1059,378344154973241388),(1060,3481959),(1061,267427390608980068933149515790),(1062,100617260687510),(1063,1278104),(1066,127008023109834),(1067,8486475169636828995731),(1068,842274297670320242),(1069,1139547610761625714),(1070,116004315774998),(1071,1135044010798751859),(1072,1058467972115964046),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,6936818041062914310258),(1076,828762948495417479),(1077,1139547610493157490),(1079,136905372786864),(1081,1139547609687883890),(1082,1139547609419415666),(1083,1139547607271874674),(1084,11142315338119512449038),(1085,8338910223695174844530),(1086,1058472919582457970),(1087,1058467972115472523),(1088,8191340768109532520587),(1089,139104396075240),(1090,846779546498056307),(1092,191870416814152),(1093,1121523864993988761),(1094,1139547607271792754),(1095,1139513522008596634),(1097,824242854515867784),(1098,93693927983656080322551830),(1099,16174817464),(1100,120407060603014),(1101,8486502191234995904659),(1102,3416379),(1103,103914385932346),(1104,1058466323049865370),(1105,1139531116141191322),(1106,3481903),(1108,126456051392551),(1109,1040432131183337622),(1110,139103053766856),(1111,3416445),(1112,990897483688345739),(1115,8191345281055142944907),(1119,1072075721242671580855396352014),(1122,34758831188952601950634006),(1123,1017933924591100018),(1124,3416411),(1125,1058448728581857422),(1126,1139547610493419634),(1128,842273747377414258),(1129,792729751953481863),(1130,121508719665298),(1131,8855473062466562695215),(1132,1040432130981970062),(1133,1499292),(1134,13208413754460270542886),(1135,747734221765796391422965989382),(1136,128658296430691),(1137,8781690634856966840435),(1138,927843781712404495),(1139,67103463626397587461988467),(1140,8781492448984833335435),(1141,1581212),(1142,842274297670213779),(1143,124255217016946),(1144,138553096110173),(1145,1040453573605990535),(1146,1040432681274695830),(1147,3449203),(1148,132507124572336),(1149,1071974922706862215),(1151,463901001343385614),(1152,972888033719689352),(1153,1745010702),(1154,1135044010127851635),(1155,16040878255),(1156,234211371087118342),(1157,3947837444795876392966),(1158,3416435),(1159,11142315338119445266446),(1160,9150639008432972570679),(1161,70729060313450380912541810),(1162,1540340479806816278),(1163,108202661326189092844003375),(1164,37783396483980339681173563),(1165,517964540790104090),(1166,1058466322848465038),(1167,544759209075239204665674637457),(1168,1044962120431878259),(1170,9335137998015013806255),(1171,977399328853729337),(1172,76473745587107379573063794),(1173,8670951602178338463859),(1174,132505044328593),(1175,71939757254709658328088714),(1176,114852565094406983399596124),(1177,517946396431958042),(1178,36574286156372784414244886),(1179,8191345281055680061587),(1180,3481963),(1181,58830449360938),(1183,109411771653779054783848495),(1184,3416427),(1185,481917599077490714),(1188,9187460449436949430387),(1189,101714557501576),(1190,8707921661414691922035),(1191,111230473644551600002105391),(1192,106115422879901),(1193,1612416766616289350),(1196,14020088508102268911676),(1197,1071957328373358734),(1198,1121520566325100658),(1201,14020088509751939129436),(1204,16175186156),(1205,16175055055),(1206,127008761307334),(1208,544999332492271641),(1209,1612398074918617126),(1210,8634112159971199967296),(1211,16712106200),(1212,16711876801),(1216,1914056233065988110),(1217,12282380438),(1219,2176963526717731848198),(1220,1278096),(1221,1053955568677117978),(1222,1581244),(1223,116010692010099),(1224,13872514559911175979064),(1225,517946396499173398),(1226,517973337956999210),(1228,4243233054552609906714),(1229,8633859946850014077069),(1230,1288072925882269703),(1232,517963990832963606),(1234,8781686127410928017613),(1235,134155586125907),(1236,999919527894032538),(1237,9187564047072927015057),(1238,71032583247640519358505117),(1239,12765664862997775466522),(1240,7822338305699204939916),(1241,869297543829495962),(1242,36573880323514957748928556),(1244,1085481321462358161),(1245,70730351792736862400528588),(1246,359),(1247,11437819058456290058262),(1248,644071375254192175),(1249,522480784801194034),(1250,71939609662752017736130702),(1251,102814874558598),(1252,32039412254177976394006534),(1253,9335124487216131956941),(1254,9335124487216131858637),(1256,1071970524055822351),(1257,139101174177936),(1260,132506655146167),(1262,707144865620779144),(1264,9297843626821280489496),(1266,12953264273),(1269,12282175623),(1270,106115422945437),(1271,106114684428430),(1272,1135026965348057115),(1273,15772401871),(1288,1950088878576943126),(1289,69521425955105635693084872),(1290,71939572769261121202372808),(1291,13208413754460270772294),(1294,9298240006267967332527),(1295,15772475614),(1298,1396163716999209010),(1300,130857387704518),(1305,1040451924875927691),(1306,8671005664617938149581),(1308,136904701427887),(1309,614085362801592058547415859383),(1312,3408064),(1313,16175161566),(1314,1121530461929537689),(1315,16175169771),(1316,71939794188743398680805580),(1318,106114683740217),(1320,869297544366366874),(1321,138554573144173),(1323,7969817682697042165905),(1327,8633918497494601515146),(1328,1053958323832209555),(1332,16175128798),(1334,15503966415),(1335,76171514199766512648708300),(1336,224858517020733),(1337,26297235985448724523532298),(1339,11142342363015744405542),(1342,896306371543924372040243961903),(1344,111829918476942290041921591),(1348,39549279527968023207775302343701651656),(1350,1819516375354712111),(1351,1139544860908806301),(1352,1085498366912831664),(1353,106115489988665),(1355,1071985915339841611),(1357,13356357008817132494890),(1360,9335151511563212128460),(1361,76473745650166570851860680),(1362,999917328870269063),(1363,70730351788226114403811475),(1364,12953518255),(1365,129205167054990),(1366,1085498367650685073),(1368,139103053611165),(1369,1121523314298642585),(1370,1049457472782409878),(1372,6789108968389319221384),(1381,8191327264457341984921),(1382,6789108968389319221393),(1384,1085496717980950733),(1385,1504245711217672239),(1386,923349533773119624),(1387,1630361895557636173),(1389,1058470171944280203),(1391,13208386729564038815782),(1394,1071983720075436198),(1395,1139516821147566234),(1404,63475173277808086433841299),(1406,225331384385924658206475477010),(1410,1135039612953878729),(1412,8781704123665415012527),(1415,25032032300),(1416,121510733349021),(1417,76171182144862937690120394),(1420,20065976364),(1421,19647295337257334661529606),(1423,1121523315976560841),(1424,927847080649941007),(1425,136903761952921),(1426,1121523865061171353),(1428,1765467132109578246),(1435,136905372590225),(1439,1067475172176052429),(1440,1040432681274704047),(1443,1058467972115964102),(1445,13577348635934797389872),(1446,139104932790485),(1447,8191340768109532520602),(1448,129207314800782),(1449,1058470172145868939),(1450,8781690632659353026761),(1451,16980517099),(1452,1842034374364004401),(1455,36272091640008665385730100),(1456,121510599155912),(1457,8228076619823022727334),(1463,136354006221005),(1467,136904701575321),(1468,15503941839),(1469,136905574113463),(1472,127005405601962),(1473,8781704123664945242278),(1479,15637946552),(1488,8670811983992216232071),(1490,1058448728716075162),(1492,986394433816969373),(1493,224854087524358),(1495,222657211752454),(1496,60487216347533177735584826015986638892),(1497,131957099831405),(1505,71939720181062681064751242),(1506,999920078253801619),(1510,15772401766),(1512,1040448076048335047),(1514,11437499272096421175334),(1516,999912930018713742),(1518,71032730830600308289519770),(1520,71939609680763667063554191),(1521,1040453573606457486),(1522,1630433364417462314),(1528,9335052420824926757018),(1530,923334691171475592),(1535,1573008),(1536,105564928573576),(1537,8781496958631842013354),(1538,101167351849095),(1542,8191340768108727459987),(1543,131951059927069),(1544,71939609680763667063554182),(1553,968374537145409671),(1554,224308023312483),(1557,111225640025577860217970735),(1560,16175194339),(1566,16107815056),(1569,1139544862251368636),(1573,96218677125255),(1574,138548935262332),(1576,136905573728423),(1577,8670969634721742692491),(1578,111829881547431942942285874),(1581,16175055023),(1583,7969898747490334834833),(1584,1139531114798727325),(1590,8191345281055680061597),(1592,13355929156955920621615),(1595,918844285683703957),(1598,136349643120727),(1600,136353804386393),(1601,70428415494743934782554318),(1605,15772401839),(1607,589330189051624733917454647434),(1608,15503966383),(1609,1121502422637977753),(1610,999919527893614667),(1612,1117005966950203505),(1613,14430101679),(1616,12618554848791562485782),(1618,84122371473548),(1619,109412029908202684592807978),(1621,130302598029450),(1622,932331444797317259),(1623,67103463585864089290883211),(1624,968375087236792473),(1637,1058449279075877039),(1638,1085481321395208337),(1642,1085463728873414798),(1648,1071958427885158542),(1649,1040432681274720431),(1655,71939166783244619765596315),(1657,11437499272096421175318),(1659,100617059246230),(1663,119860592730187),(1670,1396163716999208998),(1677,13824811023),(1680,222654258888719),(1681,122610243788823),(1683,109412398870107956040917039),(1684,9731948684),(1688,9335110967618539217053),(1689,8191345281055344517259),(1692,837770698042949747),(1695,8670969634721743102099),(1696,213858971246598),(1697,562985691509047338),(1702,8782872671039066075995890319286315),(1703,12953444505),(1704,213858702778378),(1707,7600743172038122463310),(1710,921139219441970303187357696050),(1712,224307486441571),(1716,13872496542763753201720),(1718,1121530462131003576),(1719,8670987648569691291822),(1720,247726569760677898),(1722,12953264177),(1727,2176963526717933445159),(1729,7504798598752878648182125481050156),(1731,122609976402073),(1735,12952510521),(1737,1085498367919120529),(1738,11585037196439035723823),(1741,999917878961627271),(1751,1245328),(1752,1080943082922696719),(1753,14462706763836066160646),(1755,1053945679448522926),(1758,1573016),(1765,17833685210873310849884166),(1769,91276150149420264703877134),(1772,128102836584584),(1774,932331444260397192),(1776,770195260269748360),(1778,8117490716677812420753),(1779,79723989368881),(1781,8080633257327412322444),(1782,105561505374267),(1783,940872213253372989263485345852),(1786,7969961800084342595720),(1787,16711688367),(1789,972895729294188689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a05ac4cf03b1 0x13840bd89b3048e 0xcc047834f1646 0x26243ee80b5061a) (w 0x14267870b1b5e 0x13403f837d0012 0x2d2019c0190086 0xcc2c0898916aa)) (q (w 0x6403f837d099e 0x19fc6ba851e8067 0x28cc2718d6f0a92 0x143858daf089e) (w 0x19428587a70012 0x17c400c804d00fe 0x66043837d0066 0xce00c804b16a1))) (q (q (w 0x10e00c804b096d 0x191c28483250d59 0x1f243e287a9030e 0x1c6c4c4408f9332) (w 0x1a641e981fb062a 0x2416987f501c6 0x1ecc270813506fa 0x21c00c813b0066)) (q (w 0x38c06387c2816b 0x1e9c08c87b30fea 0x4ec05a80870a16 0x8dc13341d98032) (w 0x1f1c0398187011e 0x1a5406389030f8a 0x91e0aa87090a92 0x1e7c10481911ae1)))) (q (q (q (w 0x5b4047851f0f8e 0x108c12380d901be 0x19fc328870903b2 0x202c05a854902aa) (w 0xea401980430f66 0x142c3d38087006a 0x6409d81350232 0xdf400c804b17c6)) (q (w 0x34fc0054019899e 0x1252019c019099e 0x9c56a404387de 0x21e11580c08097) (w 0x74a047c9bd15bd 0x5e00b856508de 0x120434f85a10dcd 0x2d614180d712e2))) (q (q (w 0xa042e885a104c5 0x37e272850281b3 0x210c06685bd134d 0xab401e82ae8277) (w 0x74e32a80328323 0x1a62060c3f70181 0x2c8c08b41d989be 0xbc41564247853e)) (q (w 0x1524325865119e6 0x24ca135c23502aa 0x1b3c1e8427b8232 0x13d434f43258616) (w 0xe403d432b863a 0xefe10b81fe86fb 0xfde3e981290f79 0xd8449d819511c1))))) (q (q (q (q (w 0x7fc46581bb1012 0x1fe4314806506ae 0x140c1b0846486af 0x6540a884e51012) (w 0x4a4462440f8c52 0xc1c16287c304ee 0x34c110830512a2 0x1e2c6d780d50f66)) (q (w 0x24ca182cdbd109e 0x1f3417885491a9a 0x1f5405586290252 0xeec3fc83050356) (w 0x238221ac4cd09a2 0xd5c49d86cd081e 0x6ec40483610d3e 0x1f9c3148c031996))) (q (q (w 0xeec3fc83050156 0x103c47c865a889f 0x24e41b080e91572 0xd5c404800b0d9a) (w 0xb404e869f0ca6 0x23a422782e51256 0xb545ff84350f86 0x2ac3f386290356)) (q (w 0x13341dd87f9060a 0x361c3d9435789a2 0xeec3fc830506ae 0x2ac0d184d1099a) (w 0x13441dd87f9060a 0x1d3c4074305899a 0xeee016811286af 0x1202207cc3108ad)))) (q (q (q (w 0x10d611a87cd1b1e 0x372a227c1bd08bd 0x194415787bf037a 0x128c3ce42af8a92) (w 0xb84665445f8e9e 0x11be29280fa88cb 0x264c242c2771551 0x11943e1846f0947)) (q (w 0x213c07d821b01a6 0x1e2c06a87b31b5e 0x202c207859888cb 0x264c3d586090456) (w 0xb8417387c31022 0x9dc0da829b131a 0x20243c580d30f4e 0x119406a87b3060e))) (q (q (w 0x22a45088548881f 0x198c454844288df 0x1f0a221c0d51326 0x6d40d3844312a2) (w 0x34c207830704ee 0x1e9c3c580d50f66 0x36bc427822108ca 0x31c472890281a7)) (q (w 0x7e00f800a881f 0x2fd4420444381da 0x35444814465805a 0x12e64f280d2896f) (w 0x12da266c3d30b75 0x6f40c286411a82 0x19fc0f881f30386 0xa6401444b78a92)))))) (q (q (q (q (q (w 0x3a400f402981da 0x7e25c898901a6 0xa400f82990e09 0x110c55a401f81a6) (w 0x3142348b25053a 0x12e44c480d3003e 0x172416882588053 0x12dc0aa827d045a)) (q (w 0x80c3b880690f86 0x3543d98307101e 0x27b400f80c30052 0x353c3d384b91312) (w 0x7e069829901a6 0xa640483ff0f85 0x2042061c49d02b1 0x34c25c801f13a6))) (q (q (w 0x19dc5e68028803f 0x2102069c3050f66 0x17cc6de8bff0096 0x12e29d84bf003e) (w 0x12fc02581cf1621 0x2c42025c01f05aa 0xc146de82d502fe 0x2d2c4034159803e)) (q (w 0x248424783a70a9e 0x7400d8305154a 0x5fc112880a82ff 0x11a4407869d0e42) (w 0x56404d82030096 0xb54420805f0146 0x7c5ff8dbd004e 0x210402f80a30362)))) (q (q (q (w 0x2ffc6de802705aa 0x1e84408417f803e 0x26b4172880b1012 0xb1400f82d5060a) (w 0xbac25e8028839f 0x5fc0b28225039e 0x19404082030f4e 0x203c02f809b0146)) (q (w 0x12c18284691082 0x2ffc01382d502b2 0x2402025c01f1b7a 0x56602f83130666) (w 0x5640bfcd9b0135 0x12c08781150192 0xb545ff80ed004e 0x12e00f83051b7a))) (q (q (w 0x2ffc182802702fd 0x5fe00f8dbd003e 0x5620e7c01f1b79 0x9c08a810f0192) (w 0x5fc0e780ed17fe 0x3b600f82d5003e 0x9c0acc2250145 0x2ffc16a884100be)) (q (w 0x30120bfc01f01da 0xb5402f809b1296 0x2a3c3e1425997fe 0xe9c33f856b10f2) (w 0x20241c585490b5a 0x270440381b309fe 0x5fc0d882590f66 0xc1455284890172))))) (q (q (q (q (w 0x1940258007000a 0x28c101801d0036 0x26c04180810f4e 0xb54420805f004e) (w 0x36f4076801f17fe 0xbdc3ea4005803e 0x59416287a08037 0x16462981351012)) (q (w 0x124a00ecbff05aa 0x12e18283f10262 0xc1402588b70015 0x12e00f82d5000a) (w 0x95417b84b70f4d 0x6ec2f689930ab6 0x350c3a6816b02d2 0xb3411a869d0eba))) (q (q (w 0x2ffc3e182d50faa 0x2e6002800b003e 0x127405c8dfb0f65 0x2ffc6de84af1082) (w 0x4d40258019087e 0x7c16a80050016 0x2c444208c5e8173 0x2e4076c0e9018a)) (q (w 0xb546de804b095e 0x2042025c01f17fe 0xc141f88131082e 0x125a05cc01f05aa) (w 0x2c09a88110962 0x14182804b0172 0x26c2025c01f05aa 0x8402783770192)))) (q (q (q (w 0x204400584b100b2 0xb546de80050172 0x86025801f17fe 0x2e602c82eb02c9) (w 0x13c1bb8deb1361 0x2ffc16a8dbd00b2 0x12bc076417f803e 0x5fc00580c5027e)) (q (w 0x2ffc16a8dbd000a 0x8444c8603003e 0x1400f82d50096 0x19fc6f381f28043) (w 0xbc44c9404b8a92 0xb46fa40ed8f9a 0x5fe06487e2827f 0x1aa4390874d0509))) (q (q (w 0x1a741e585c90b8e 0x203c22882810a7e 0xb3400f8dbd08d2 0x9661828aca8367) (w 0x197213ec01f17fd 0x1e9a142c2771962 0x215c4c1429d810a 0x1409f870a8667)) (q (w 0xdde00f827d05aa 0x2f541f8c3f30891 0x4443d98277030e 0xc1407480c50666) (w 0x8ec4c141118f4e 0x80c27987b301de 0x16443f809f1012 0x1e9c1bb81110016))))))) (q (q (q (q (q (q (w 0x227433f86951936 0x141828a410a92 0x1fe43e182d504fa 0x44600f88070042) (w 0xbc6ee81130015 0x7c16a8111061a 0x9ca088c27d000a 0x50c3d9818301de)) (q (w 0x9dc2de858b0d72 0x1c2428386331086 0x13843d3880b0e82 0x15dc34e81551012) (w 0x8ee403857d0b0a 0xb241668a170ac1 0xe9426b899504a2 0x202414781c50c0e))) (q (q (w 0x1c2400f8a41113a 0x202a128c12902aa 0x13542718a17002e 0xc541288371125e) (w 0x1fe43e18a3b0faa 0x16c005838d0042 0x9f418284510476 0x1423384630626)) (q (w 0x203c3d381550e12 0x5e00f8111100e 0x13bc0dd84d50739 0x2d1c032831511fe) (w 0x61c0aa870910c2 0x13cc1a2890e84a3 0x1ecc0c382511012 0x1e9c2a4867f002e)))) (q (q (q (w 0x17c40387c3060a 0x9f423384630626 0x7c407823b05aa 0x329200bc11108a2) (w 0xc4c02f8017010a 0xb5413e846708c6 0x58200bc01f0222 0x2c06280bd0186)) (q (w 0x5c1e981ed0092 0x1f0c3fc831300be 0x444231846705aa 0x9f40108005003e) (w 0x205200bc01f1b7a 0x1ecc07780499136 0x7c18287d50502 0x1a743a081cf1ad2))) (q (q (w 0x203c2df8017100e 0x16fc6f685ea8187 0x30c523880a8223 0x1d3440881110a9e) (w 0x7c3e1880f0d3a 0x26d414285e68187 0x169c1ec822b0462 0x135c2ab855901a2)) (q (w 0x16fc520890d1012 0x444061801f101e 0x1d04408880f0e9a 0x5c3f388070d3a) (w 0x7c3e180210ff2 0x170442340c3839e 0x1ecc11a85a70b86 0x285c18a831904b2))))) (q (q (q (q (w 0x1c2426b85530aaa 0x4fc00540d182aa 0x142a28a4906f2 0x44600f8bff05aa) (w 0x135c1b080d10a59 0x33c02480d281a3 0x1f5468d837f041a 0x843fc87c3060a)) (q (w 0x7c3f3869f0c9e 0x1262bf87a7002e 0x102422e830b0dc9 0xf241e586330bce) (w 0x153c5a587d505ee 0x34440480490222 0x138c07f84230a0e 0x1d04390880f0ff2))) (q (q (w 0x290448689410d3a 0x7c3e187e7100e 0x202c0108017039e 0x1e9c2bc89688093) (w 0x329c29681c50a9e 0x204c40484d706c2 0x1fe427180610ebe 0x1f9c4038a411282)) (q (w 0x17bc10b809e81a3 0x7142a787a7074e 0x135c1b08ca70a5a 0x1f9c3fc87c31012) (w 0x34e16a8bff00be 0x2ac406985670d19 0x12423184671082 0x29044a080c301a2)))) (q (q (q (w 0x7c16a87c3100e 0x1260e780170042 0x2d2a061c0e90595 0x159440586330036) (w 0x1c841bc83a70a9e 0x202200dc80f0d3a 0x1144420801b083e 0x164403869f0de2)) (q (w 0x45200dc01f17fe 0xcfc1a980d19296 0x1d4c1e9801b089a 0x1fe43e1806b060a) (w 0x2c02c87e70042 0x1400b81cf0186 0x7c5ff804905aa 0x19433b87a68037))) (q (q (w 0x28c04d8203042e 0x240a069c0590202 0x1fe41e9847d075a 0x284a088c69f0de2) (w 0x26c01781110212 0x34c0b081190676 0x6c06780ef0f66 0x1f9c403800b00b2)) (q (w 0xb54002830517fe 0x30c010806b003e 0x5e00b81cf0092 0x2ffc16a8cad1b79) (w 0x2c07483f08037 0x14182806b0036 0x6e00f8dbd08d2 0xb5437f8ab11209)))))) (q (q (q (q (q (w 0x6c00f8dbd08d2 0x9dc4c987b28093 0x205c2ff80cf01de 0xbc347811306a2) (w 0x1240ad8749061a 0xb5400283050036 0x7c6de846917fe 0x2524641888a8037)) (q (w 0x3bc3d9899304ee 0x141828817019e 0x317c2a6404988d2 0x3a406283e90ea6) (w 0xb5400283050092 0x7c6de846917fe 0xc4c05e8de48093 0x3a406283e90892))) (q (q (w 0x1bfc33980bd860a 0x2ffc16a80050092 0x1f0c00d8dbd08d2 0x1260108017003e) (w 0xb54061c6731b79 0x50405e410997fe 0x11205ec30501d2 0x34c3d9404585d6)) (q (w 0xcec05c411181de 0x113419f83530136 0x42402c80450222 0x1241d580bd0016) (w 0x8400283050036 0x201c3e18bff05aa 0x5c00f8dbd08d2 0x114413b853e802f)))) (q (q (q (w 0x6cc3ea401b901e 0x87c5484045803e 0x23d43d980451016 0x204442a87e70b06) (w 0x2c8425b8288808b 0x80c0f282d1059a 0x27c23f862d0e9e 0x6c02287a70122)) (q (w 0x1144234880f0b7e 0xe6c42a806b027e 0x1f0c408838d00be 0x1400f8ab10626) (w 0x3a400480ff0042 0x1274182801707d2 0x1162338c5e8037 0x11f4296840307c1))) (q (q (w 0x2904378894105b2 0xd841d3854f0d3e 0x139c23888090716 0x1fe408c80a50012) (w 0x24469440498fce 0x143e687b31156 0x1f343d940bd858a 0x1f0c05e80488213)) (q (w 0x59c08c80bb0ec6 0xc4c00d805f02c2 0x8400f8423008a 0x5c1f480e90012) (w 0x7c5ff80c5060a 0x42200dc01f05aa 0xd5c18285f70542 0xb3424e87f90252))))) (q (q (q (q (w 0x1c4c55888110f86 0xc14010820100d6 0x11600f82d5002e 0x114024c01f0fa9) (w 0x2ee10b87a6808b 0x59c22480c907f9 0x1f3407682c5019e 0x1ecc0248129060a)) (q (w 0x6c00580590f86 0x1145ff82d5000a 0x12600f80210ff2 0x12400f8dfb17fd) (w 0x2f610f87a68093 0x840b0833b1949 0x1400d800b00b2 0x11400f8bff05aa))) (q (q (w 0x1e9c43e8028808b 0x85c032804f009a 0x404051809b0406 0x6c0058059002e) (w 0x1140248bff000a 0x342022c01f05aa 0x1640228049805a 0x2ffc002801b0016)) (q (w 0x42a022c01f05aa 0xb5415881670676 0x37b43a740d197fe 0x2ac442a881100d6) (w 0x5c068849d16c2 0x203c01087c308ce 0x6c005805908d2 0x1145ff82d5000a)))) (q (q (q (w 0x1a8c40840d1803e 0x3a616a849d1562 0x153c2b3893f1011 0x22bc07483a70172) (w 0x1643e18a411282 0x212a05ccbff05aa 0x247c404854f0406 0x2e4035887d074e)) (q (w 0x1f419d87e70f4e 0x194385804f009a 0x843fc87c3002e 0x203c23184670626) (w 0x6c005805908d2 0x1145ff82d5000a 0x329406882c5003e 0xb545ff800b00b2))) (q (q (w 0x36f4002801f0036 0x13c4ee4017803e 0x1044588800b005e 0xfbc02185f11352) (w 0x36f40028305026e 0x5c00f8bff05aa 0x4bc062808c8037 0x5c002800b0b6e)) (q (w 0x8600f82d51b7a 0x10e40380d30091 0x19440381870095 0x156c02b887d0f4e) (w 0x1165ff82d500b2 0xb4022804f0135 0x7445ff80591b7a 0x84099860d0f66)))))))) (q (q (q (q (q (q (q (w 0x11600b801f05aa 0x19dc1348331100d 0x80c0d888410626 0x14c3d980a3074e) (w 0x324032855b0f4e 0x1c2c035802d1162 0x6c004800500ae 0xb5401080590266)) (q (w 0x7c5ff8dbd002e 0xac417280450ad6 0x1402b870b00d6 0x164099801b0012) (w 0xb5400b8bff0042 0x36f40168159003e 0x2ffc16a802100b2 0x134652401b803e))) (q (q (w 0xb540108bff00b2 0x3292022c01f1b7a 0x164022801b009e 0x2ffc16a8dbd0042) (w 0xafc00b401b803e 0x3bc18784648043 0x7c6de82d517fe 0x1261128bf4808b)) (q (w 0x114423f89270fa9 0x6c234880f008a 0x5c17288111b7a 0x17aa022c01f05aa) (w 0x20244a6854f0ad2 0x203a025c5bf0f42 0x202c00d804b12ee 0x2ffc6de802d0092)))) (q (q (q (w 0xc442da801f05aa 0x22c2024c01b1022 0x36f430a85b50192 0xd5a025c2d505ca) (w 0xb44588247093a 0x10a026cbff1b7a 0x32418987b30662 0x1244088dfb009a)) (q (w 0x8416282e5008a 0xb540998bff0036 0x10e00f80171b7a 0x16fc00e87130959) (w 0x202c00d83050bbe 0xa7c6b6401d803e 0x1a743a0801d101e 0x235418980430062))) (q (q (w 0x124025804d0192 0xb9440880451bf6 0x6c5ff8021058a 0x36f416a81330012) (w 0xb46f08017003e 0x5e00f8bff1b7a 0x2c016894b0195 0xb546de8005002e)) (q (w 0x2a00bc01f17fe 0x5c02c805f0776 0x7c6de82d517fe 0x159c3074005800a) (w 0x6f412e82ac802f 0x22fc0388641088a 0x19fc17b827905e2 0x1a1433583268037))))) (q (q (q (q (w 0x4400986ac803b 0xf401f893a803f 0x11444bc8dbc8043 0x254a018c3051902) (w 0x8ac2d1403d89aa 0xfe0c3891704ce 0x203a021c76d1005 0x36f406a87b3016a)) (q (w 0x11618280310fea 0xd52024c4b10f39 0xa0c025c69f03de 0x35c0228031101e) (w 0xc142ca87f50f66 0x36421640318f16 0x1163a1864b0dba 0x2aaa026c3eb12b9))) (q (q (w 0x17aa027c837076e 0x20e43f3405794a6 0x36f4330803080d7 0x1c641e87f88063) (w 0x622046c3e50061 0x2ac0cf808d042e 0x9d2046c3050062 0x118409b88110206)) (q (w 0x8ac3e1845508a6 0x38c2408cf3008a 0x1f5404687b30cba 0x55416a814517fe) (w 0x152434a869d0e9a 0xc1426984750fea 0x68c10a40a3901e 0x193c01880ab04d6)))) (q (q (q (w 0x38c2a486950d3e 0xc205ac3050fea 0xc5451c40b996ee 0x1ecc05c84510d02) (w 0x1fd401880ab011a 0x236051830517fe 0x28e042862912b5 0x60c18a886301bd)) (q (w 0x343467981fb0f86 0x28c3d9865d01c6 0x2142a486950c52 0xf6c5ff80310156) (w 0x1fd404684cf0ff2 0x1c434d40a3860a 0x22c0dd822b0f86 0xa5c0cf88d919c6))) (q (q (w 0x1eca05cc0310156 0x1b8405180b90c76 0xc405580850d3e 0x133c3fc83db17fe) (w 0x23618287f5011a 0x10a051c0f71879 0x1f44021c6dd008a 0x69c56640458dba)) (q (w 0x2e94176880d016e 0x544677808106e6 0x18a40e689251196 0x20610f8adb0062) (w 0x13c205cc2190061 0x2e8439b40c981c6 0x20dc1b98cf7091a 0xc2065cadb0062)))))) (q (q (q (q (q (w 0xcd401840d1849a 0x34e2027c04f01a7 0x203c0c180d7852e 0xc418e82e90d5a) (w 0x22a06cc3050fea 0x1ab44078183052e 0x2e0a06fc31d05d2 0x34a074c629043e)) (q (w 0x138c01880ab0196 0x134a065cbff011a 0x2ac18280cb009e 0x13e04684e30062) (w 0x2ac06c80e91015 0x202a065c8090062 0x60c06580df0172 0x2ac3f3831d0d5a))) (q (q (w 0x202418287f50062 0x31440a1880e8197 0x234403826d0306 0x34e405804f1012) (w 0x338440781830285 0x18a440580d3052e 0x23440380310156 0x16f405c804f1012)) (q (w 0xf6c62a87170456 0x32c26780850ff2 0x1fd401880ab17fe 0x13c4708809100e) (w 0x5543848627121a 0x2ab2027c305011a 0x19744df40cb8c52 0x2ac56880d10102)))) (q (q (q (w 0x134c5ff84e30062 0x23402787b301c6 0x1f52040c3050fea 0x2d602787b3016a) (w 0x2ac0408d311439 0xb5404684e30062 0x1452040c30509a6 0x2fc408889f0962)) (q (w 0x13a428280cb1016 0x204081880911c2 0xf4c05a87c3026e 0x1f9c269831d03f6) (w 0x201c3ea80310156 0x189c4a0869d0e9a 0x55438485490d2a 0x38c5ff82d5011a))) (q (q (w 0x13c3d983050fea 0x1f0c03884a88103 0x1f5402787b30c52 0x2ac0408085099e) (w 0x2aaa05acbff0062 0x2b5c23d40bf810a 0x18e4204868506be 0x31542628717046e)) (q (w 0x2d405f880911c2 0xf6c0fd831b0646 0x20426787f91942 0xc40558bff01c6) (w 0x201c02787b30fea 0x250434f86f10dc2 0xc140468627121a 0x20631e8db2809f))))) (q (q (q (q (w 0x2ac0278d4f0061 0x6ac018404f8062 0xc40278196811b 0x2fe14b8b40816b) (w 0x85c04e876f1705 0x13c1828629032a 0x2d426780310156 0x3462e5859e8197)) (q (w 0x28a069c4b10c31 0x133c01880ab0196 0x19c400540a3816a 0x30f401880ab042e) (w 0x33dc4f580b901ce 0x32e0988af88173 0x133c01880b90155 0x2d5c61e40b9816a))) (q (q (w 0xc206cc0b5099e 0x14e41c240df823e 0xec2074c04f0c26 0x1aac36382fb03d6) (w 0x1d0404c831d126a 0x1ecc32e88350e8e 0x1f5440387e7101e 0x3a406985bd095a)) (q (w 0x58c24c82c506b6 0xb542588131018a 0x19c4405800b07ea 0x36406f8217013a) (w 0x133c01880ab0c52 0x28c18287f5016a 0x2eaa069c04f0172 0x99436d87bf0316)))) (q (q (q (w 0x80c22983e3042a 0x7ec119864f0d2a 0x1a7c2a485210096 0xb3404c831d0902) (w 0x1f9c40787b30cba 0x20443ea87c3100e 0x2ac02780b901a6 0x2d426784750062)) (q (w 0x12e05183050fea 0xc405582170dc5 0x45a05cc04b17fe 0x19c4069c00b018a) (w 0x85c04e802d053e 0x20e416a8bff08a2 0x2e440387e70132 0x133c01880ab0096))) (q (q (w 0x28c18287f5016a 0x18a410f8b088097 0x9dc10b8b628133 0x202c46e8d690306) (w 0x2ac2c585bd0132 0xc7402784e10062 0x1aba04cc3050fea 0x11541958365071e)) (q (w 0x5b406d80e108a6 0x2641e981fb019a 0x55437087410e12 0x202418e869f0d3a) (w 0x2ffc40787e7100e 0x2d4267804b0fea 0x133204cc0a3060a 0x348c24081fb0456))))))) (q (q (q (q (q (q (w 0x1f9c403831d0cba 0x1fd402780990f66 0x133c02584e1060a 0x256a04cc0a3016a) (w 0x21a4005862900fa 0x2ac0278297118e 0xe1205cc0b50062 0x37e02780d98b72)) (q (w 0x23bc06286250bd9 0xf4c1c286990b7a 0x1f5469182cd03f6 0x2e43d980df1022) (w 0x201c18e869d0e9a 0xb545ff87c30fce 0x28c02584e10132 0x13c01883050fea))) (q (q (w 0xf9a025c0b5099e 0x20fc16285bd0e5e 0x20241fa858f1022 0x30442db82d710ce) (w 0x23a40a88b810016 0x18a40ca8217013a 0x4dc5ff8305099e 0x12c02780b505aa)) (q (w 0x16ea04cc0310156 0x16dc2d883f509c2 0x85c04e88e90016 0xb545ff81370132) (w 0x2ac02786290096 0x3432018c0b50062 0x234018404b9002 0x137432387028063)))) (q (q (q (w 0x23616683a4809f 0x29a204cc6090ff9 0xc4645409d8062 0x18f459482648147) (w 0x240c4ce806f0cba 0x1a5409487b301c6 0x290446483af0a92 0x1fd434f86e10c9e)) (q (w 0xc462d40ab800a 0x287a05cc7a7016b 0xc44f940df8062 0xf140c1840c81d3) (w 0x2022077c0310a06 0x3de3d38811011a 0x29b2080c21f1371 0x27440541038062))) (q (q (w 0x7cc06782708213 0x338c3d38d1b0fe6 0xbc417b875d0456 0x152432f867f04ee) (w 0x33c53981fa8217 0x238c26a820b07ae 0x16aa088c0050fea 0x38415286471ac2)) (q (w 0x8343f9831f03e2 0x42c08887a71a36 0x19fc35587f509ce 0x42e00285490cbe) (w 0x42c3d980e301d9 0xd8c1ae88090af6 0x24341d7847d083e 0x246c32f86e10de2))))) (q (q (q (q (w 0xf6c2a4869f1482 0x1f9c3e187f900e2 0x42608480050fea 0x1bd4009803b0c71) (w 0x129c11c81fb02e2 0x13b41eb85ab019e 0x160c47184d50416 0x11f41c885490cbe)) (q (w 0x246c1ed869f0de2 0x114c00e403b8252 0x26840b883470026 0x152432f87f303f6) (w 0x1a7c378847d0722 0x2722009c91b07b6 0x36c43c81f10082 0x834009816d01c2))) (q (q (w 0x11f401d83910f4e 0x246c33f86f1121a 0x139c2a4869f1482 0x143fa83db02ee) (w 0x202c40787c30752 0x21448a83c68027 0x1a4c3d3835b0dc2 0x178c67980c708fa)) (q (w 0x4c3d9865d01c6 0x1fe45ff807107b6 0x1fd404e87c3101e 0xc40848581000a) (w 0xc464840138faa 0x67c03283be803b 0x107c3d383210b06 0x2ffc40483610866)))) (q (q (q (w 0x4a400287f50fce 0xefa01dc69f0de2 0xea084c19f0b06 0xee3fc87c301be) (w 0x1f9c3e1837f0155 0x197c3fa87b301c6 0xec27380050a92 0x31dc214403b8ff2)) (q (w 0x177426f866315ca 0x42604281088157 0x140416482c7031d 0x1e9c0e28943074a) (w 0x2ffc03888090212 0x96c00984e70f86 0x2aa085c0df0076 0x1a544308d0d0306))) (q (q (w 0x1604481854900ca 0x1c432e803101c6 0xec00982d51b7a 0x143fa810b0f66) (w 0x1ec01a8bc28027 0x2c6a01ac06503ce 0xd43d3831f00da 0x8cc68681830022)) (q (w 0x152424086ab0d2a 0x202c038865d1206 0x1ecc071817d0f86 0xea42c080050fea) (w 0x27401d810b0026 0x191433a40138faa 0xee018862a806b 0x762055c0a30f4d)))))) (q (q (q (q (q (w 0x137c30583eb08e2 0xb34351410b8062 0x44624e80611022 0x12c41a189191021) (w 0x44e16a849d1622 0x1ecc32e80e31325 0x4be0188b54823f 0x238a09fc027066d)) (q (w 0x13944ec41418b06 0x1f0c08f87f482a3 0x834014411f800a 0x5043d3807902b3) (w 0x1f9c08f81511016 0x5063ea80df09ca 0x21a0a8c1c10559 0x17c189878107da))) (q (q (w 0x58c0b0832d058a 0x1d3433f811101de 0x39c3d3869d0a92 0x1f0c2c084e50212) (w 0x4c46de80c51012 0x645ff88f30016 0x4c08f803105aa 0x21e06f880f0282)) (q (w 0x21e4162816b0749 0x314098820d02c6 0x94084800b0f4e 0x152408f81130cfe) (w 0x2ffc40480871016 0x36f43e1880f05aa 0x4c0a0801901be 0x3be16283a4810f)))) (q (q (q (w 0x4a043c0870fa9 0x743d3410996f2 0x1e9c68d81588283 0x2ffc3e0880b003a) (w 0x261a0acc0df1b7a 0xa9c481899d00de 0x120434f864f0592 0x418f818c82b7)) (q (w 0x2d6432086db0cde 0x1a7435485210422 0x202c0ad869f0dc2 0x192c1168d0d013a) (w 0x38c32e81550902 0x1fd43e187e70f66 0x11d42738159000a 0x1f5408480870026))) (q (q (w 0x4e2b984868003 0x7e2043c98b0ff1 0x1dfa084c7a70376 0x5bc195415987a6) (w 0x125c1e9835b03f6 0x46c3ce84b117e2 0x56e018831d0232 0xf720b3c03117b1)) (q (w 0x1564297416f8062 0x2ec46ae41898382 0xb24324871d0e7a 0x6360aa88f7058e) (w 0xfda0c7c0311485 0x5640188119092e 0x46c3cb84b117e2 0x23dc3de811907ee))))) (q (q (q (q (w 0xc4520894102aa 0x1d3c201827482b3 0x656094811b054e 0x25aa0cbc0310789) (w 0xf4441419f8062 0x364c3d340138026 0x164407081e2807b 0x193c3a8831d075e)) (q (w 0x68e34f86f10dc2 0x21fc1e18085125d 0x6ae0188bff0afa 0x18e400f80e102e1) (w 0xf5c11c84a70dea 0x238462a84c509da 0x68c3f381ab1012 0x23dc4d7835b0722))) (q (q (w 0x55448d864f0de2 0x201c27181770d3e 0xf6c40787c30002 0x1fe403880050fea) (w 0x20642c88802803f 0x115422985e48357 0x1941b0832a8363 0x1c2400980a11012)) (q (w 0xb43f3831d02aa 0x1fe400287f5044a 0x17a2009cbff1b7a 0x1b42050c2d9152e) (w 0x1d4037883908aa 0x1fd423e832b02da 0x115457e4075800a 0x1d423b80cd03f6)))) (q (q (q (w 0x1b841d784a1093e 0xc7434f86f10c9e 0x2820d9c0050fea 0x6ec0d980870ae6) (w 0x4c40882cd0f7e 0x1bc434e874d0ff2 0x1a82009c7e70d3e 0xb641ea835d0dfa)) (q (w 0x1bc434e8741083a 0x1acc39c87010d3e 0x1bf423b80cc810f 0x1c04043839500ea) (w 0x1fd434f86f10dc2 0xe5403a4087800a 0x37ba03ac4c306c2 0x137404382cd0366))) (q (q (w 0x202c2838a1700ea 0x1fd43f3831d0026 0x1a743a687f9000a 0x554384869f0de2) (w 0x2d5c5448a148027 0x15dc002871f125a 0x10542af40758062 0x16f426a85eb00ee)) (q (w 0x1d041e9858f0b76 0x152432881550e12 0x28424f84a10a4e 0x1a7c37887bf0376) (w 0xdaa043c69d0e9a 0xd6c0208a150686 0x128424f808708fa 0x1d3400285270142))))))))) (q (q (q (q (q (q (q (q (w 0xea434f86f10d3a 0x21e01887bf0376 0x6ec0438ccd01ed 0xb3427c87bf0456) (w 0x16242bb80751022 0x15243288bff0ff2 0x1d6403880f0026 0x1a2435884550d41)) (q (w 0x100c1ca84a70dee 0x141c043c47d05b2 0x285c0428382819b 0x15f41de83c3062a) (w 0x21fc066835b0062 0x1d040bb80050fea 0x1c2434f86f10d3a 0x129a042c03102aa))) (q (q (w 0x1d0404340cd9112 0x21e34f86f10d3a 0x5c4368801111b9 0x462138455084a) (w 0xf4c00880f51085 0x115422980cc8023 0x102c18d80cc81eb 0x107407a884302f2)) (q (w 0x21c1af83670022 0x1fd404284e11012 0x1a743a08bff02ee 0x1c2434f86e10c9e) (w 0x203c283800502aa 0x2d2a008c001100e 0x210c319860505ee 0x21422a83ce810b)))) (q (q (q (w 0x20242be80a0810f 0x127c04340a18baa 0x1efc0dd80a10942 0x1d44058011059a) (w 0x1d3437880130752 0x1a7434f87210e82 0x7c0be80050fea 0x1f0c00088070ff2)) (q (w 0x212008c071101e 0xf2448c84a5080e 0x1a743a087210796 0xc4c015800a8027) (w 0x45419b80c5036a 0x6400a8451021e 0x1f9c1b7842d005a 0x105c0ad849707a6))) (q (q (w 0x1b8400287f50092 0x2ffc16a8dbd0d3e 0x7e01881690232 0x1154229838f0649) (w 0x1fd400988390656 0x1dc0ca4075800a 0x74c47087170b4e 0x1d343a085bf0222)) (q (w 0x55447b87090d3a 0x7c40880750fce 0x11d4403816902d6 0x162a03bc17d02ee) (w 0xc4a042c8a109c2 0xfd41f5800b051a 0x21e018801917fe 0x1d342f685bd0109))))) (q (q (q (q (w 0x125424e82cd0d3a 0x15dc4d28077010e 0x204403a87e70232 0x203c0b4816b003e) (w 0x5f40bb8475100e 0x202203bc031000a 0x1427187a10f06 0xe5435b40859022)) (q (w 0x2eac22a845312b2 0xdec006842d1012 0x125424b800b07a6 0x202c08980850f12) (w 0x1d43f3801900ee 0x5ac00f8811059a 0x5f43fa811902d2 0x1a743a6847502ee))) (q (q (w 0x201c002869f0dc2 0x7e01882d5101e 0x1d6327874502e1 0x300424b814d0219) (w 0xcac3d9835b0526 0x1d4067816d01c6 0x36f434f802d044a 0x1f0c00f8bff05aa)) (q (w 0x1f9c00881770092 0x143fa8001100e 0xf242ae40758062 0x5c44ce843100de) (w 0x1b8432780050fea 0x2a03bc3cb0d3e 0x2f142488085827e 0x5b4195835b0e5a)))) (q (q (q (w 0x23846298077019e 0x1245ff82d51b7a 0x5543848a1702ee 0x143fa8807063a) (w 0x149c26e40778062 0x2b5437e89bb0e02 0x4d400580270792 0x1941e984170922)) (q (w 0x193c0b888390862 0x2ffc6de869f0dc2 0xc740aa8709142e 0xb543c480050fea) (w 0xd9426e40f58062 0x1bf437687010c8e 0xcac1e4813b08a6 0x3d40b680e101b6))) (q (q (w 0x202c50b84d500ee 0x1fd43f3831d00ea 0x1a7c370869d0e82 0x201c00281550e12) (w 0x43e1801f101e 0x1d600881770092 0x31401680e71125 0xb546de80250016)) (q (w 0x1a6203bc01917fe 0x1c7c0e984e1010e 0xb543c480770aee 0xb2458740f58062) (w 0xe428387bf0b9a 0x8cc07a807b1016 0x5c4454818b045a 0x19740718d0d04c6)))))) (q (q (q (q (q (w 0xea403b811f0f66 0x1fd4408804900ea 0x1a743a0817702fa 0x554325869f0c9e) (w 0x7c4078807000a 0x12600080110f86 0x10c403784550ab9 0xc740b88839133a)) (q (w 0x14a42a5880880eb 0x1d40b6832b06b6 0x1d3c2f583990a9e 0x143fa84e30b7e) (w 0x1b84327869d0e9a 0x1d60dd88070d3e 0x1bc05686470ea9 0x193c0b8899d0862))) (q (q (w 0x14ac20d406f8dc2 0x1b14369836d07a2 0xcac1c780410c8e 0x1bc0b680e101b6) (w 0x1fd418e801300ea 0x1a7c0bb817d000a 0x1d7440381550e12 0x294a009c2cd0f7e)) (q (w 0x2c69f80f7199a 0x1d3c01285eb093a 0x1a743a6811f0b7e 0x1efc0dd860317fe) (w 0x4c3f38019059a 0x1f0c407801f0092 0xc4008800108ea 0x2d4466a80f68083)))) (q (q (q (w 0x33c065406f97fe 0x19404181710016 0x15dc4d2808700de 0x2ffc16a8dbd000a) (w 0xdf40b8406f8032 0x38c68682331afe 0x3401287b30cba 0x202c08987890016)) (q (w 0x1f9c00c804100de 0x1efc11581bb0026 0x12430182cd0eba 0x1f0c40782d5003e) (w 0x4423a817d0fea 0x554325869f0c9e 0x1f540188001000a 0x360b787a68003))) (q (q (w 0x125a008c0f10595 0x4d465740139626 0x2cfc30c401f8062 0x16ac2de83d31542) (w 0x3ec3d340418b4e 0x20445d98c708093 0x174c522406f8f86 0x24ec3238c2480eb)) (q (w 0x353c63e4077838a 0x21e6ab87ee80f7 0xa2056cb6f0bb9 0xc1c21a820302d6) (w 0x192c0718cf304ee 0x1ecc00287f502aa 0x7ea065c7c301aa 0x36e0718315047e))))) (q (q (q (q (w 0x9ea065c0cb0f4d 0xf7c12a88a1089e 0x16ac2d3818507a6 0x120432588f70192) (w 0x1f0c071823502aa 0x13543d980050fea 0x32c3d380d51ade 0x60c5c784fc8197)) (q (w 0x192c67982770192 0x143fa80e302aa 0x1fe2070c0d50f66 0x23dc07084d50652) (w 0x1ecc00287f502aa 0x1ecc06d87c301aa 0x160400287f501aa 0x38c25140cb8196))) (q (q (w 0x143fa80d50f66 0x33ca065c7c30196 0x55432587c3090a 0x1fd406a87b301c6) (w 0x113c0f840db800a 0xbfa070c5490cfe 0x3c610181e9086e 0x38426c82550b4d)) (q (w 0x2eac38180f110f2 0x194413b80c9030a 0x48432588f70cfe 0x5542a4848102d6) (w 0x38c2738235081e 0x143fa80d50f66 0x1e9a065c7c30196 0x682065c0cb01b6)))) (q (q (q (w 0x2eac0de86450e06 0x36540c882ad0242 0x55447b82350f9a 0x36e0c285490ca2) (w 0x31c070c16b1ba5 0x194433f80f101b6 0x38c24082770a92 0x55432580c9046a)) (q (w 0x3543d980050fea 0x35041298a24818f 0x8240c289870bf2 0x5ac09281f1121e) (w 0x194433f81550c96 0x71400287f50a92 0x1ec404c89f081b7 0x9dc51240998252))) (q (q (w 0x8240c282ff130e 0xa448782e70406 0x5ac09287b10132 0x152433f81550c96) (w 0x3543d980050fea 0x36c40540999012 0x3c668d890281b7 0x1e9c08180e301b6)) (q (w 0x1ecc00287f51012 0x26418040f581aa 0x4e01880128133 0x2b940c182ab04cd) (w 0x5ac00983750626 0x192c2bd80e30232 0x1fd42a4867f02aa 0x1e9c07180f1000a))))))) (q (q (q (q (q (q (w 0x4e00287f509be 0xf4c0fd83151451 0x60c133822b0b76 0x4c4e5831315ca) (w 0x1ecc07181550c96 0x15ec26f80050fea 0x32c07a81030216 0x1c4078401381aa)) (q (w 0x1fd406a87b301c6 0x4c3d38103000a 0x4e3e1809d003a 0x31c00ec1870191) (w 0x35400287f50f66 0x3260aa864b018f 0x992065c209130d 0x13cc0c382031526))) (q (q (w 0x1004184836881eb 0x1b5c36186bb00ee 0xc31f863d01ea 0x1cc0368233058a) (w 0x1fcc4818943074a 0x19fc3d980e301b6 0x152432786e10c96 0xb4c3fa869f02aa)) (q (w 0x4c27080d508ea 0xe3d380c91012 0x192c33f80f5100d 0xe940aa8549058a) (w 0x1fd43d9809901c6 0x3543d38003000a 0xe07d88090026 0x1de0c3889511fd)))) (q (q (q (w 0x31c67984850f4d 0x192c3d987f501c6 0x26606a800502aa 0x1fd4071816b00ed) (w 0x25cc48e4077800a 0x1cc0368d1b009e 0x8cc03b890300ca 0x28c3d3846f1152)) (q (w 0x55432587090132 0x4c0018527100e 0x1ecc00287f501c6 0x2934132409981aa) (w 0x7fc0dd81830f7e 0x28e0aa864b03fa 0x1dc2063c1e111bd 0x15fc051821b012a))) (q (q (w 0x25603280d50f66 0x32c3d781bd130d 0x11bc454807300da 0x1c448180950f4e) (w 0x4c00180991016 0x1ecc00287f501c6 0x20e43c2400381aa 0x8a414c89b91902)) (q (w 0x8745548df7100e 0x1ecc00287f501c6 0x31c157407181aa 0x99c1168d210302) (w 0x1cc403818708b2 0x1524481864b0cfe 0x143fa80e302aa 0x1da04ac0d50f66))))) (q (q (q (q (w 0xc05a87a71002 0x4c40380d50f66 0x1ec4dc806a8133 0x2aa4038829b0e52) (w 0x143fa80e3043a 0x1ae40380d50f66 0x26403580950f4d 0x242a001c0030026)) (q (w 0x1f0a009c237045e 0xc436440038006 0x39401f81fa80d7 0x245c2258459009e) (w 0x1a542938187063a 0x13e0aa87090a92 0x24ea020c0310081 0x23dc2d583d3192a))) (q (q (w 0x125a038c03102aa 0xc424d407b8062 0x26601883c2812b 0x2d4a051c0311351) (w 0xc451a40b58062 0x326018875a818f 0x24da065c031167d 0xc43c440db8062)) (q (w 0x3de0188bdc81eb 0x31b207dc0310ea5 0xc41c341038062 0x4360188c0c8217) (w 0x23ca087c031191d 0xc45a741118062 0x47e0188bf08227 0x34ca090c0311065)))) (q (q (q (w 0xc4473413b8062 0x53601881d4827f 0x1420adc031154d 0xc414640518062) (w 0x5b6018817a82d3 0x16a0b7c0311389 0xc43c7405b8062 0x5e6018872682e3)) (q (w 0x34fa033c03100cd 0xc4395417b8062 0xc6018888082fb 0x1e9a0c0c2071235) (w 0x6743d3418b8afe 0x22604487a68323 0x1e9a0c9c1930f4d 0x79c04841958396))) (q (q (w 0x1f603e87a68123 0x1e9a0cec1e70b0d 0x241c3d341a18b0a 0x6d60f38a608367) (w 0x1e9a0e5c1e7125d 0x308c3d341cd9896 0x74e0f38d6e839f 0x244a0eac1e714bd)) (q (w 0x79c4cd41d983ce 0x5360f3814c83c3 0x1e9a0b3c1670f4d 0x79c6db41e391a6) (w 0x56e0f3815a83d7 0x1e9a0f3c6590f4d 0x5e43d341ed888e 0x7be46887a682f3)))))) (q (q (q (q (q (w 0x1e9a0f8c9ab0f4d 0x4043d340bf817e 0x7e600287f48203 0x17ea0fec3db073d) (w 0x20ffc5190d82 0xc3ea40018006 0x81e18a81968403 0x5a00dc4590035)) (q (w 0x5e1d58b23096a 0x39431c87350b9d 0x4ac23d840b04aa 0x2a04130826708b2) (w 0x8d40c3818107b6 0xc3de87d70fa6 0x152434a86270c06 0x55447b869f0de2))) (q (q (w 0x60607286388257 0x7740e480a70069 0x9841328039001e 0x61c33b886517aa) (w 0xb241638d82801f 0xc7c00787c5046a 0x34c6554035841a 0xc4c694802f0056)) (q (w 0x141430085d717fe 0x6ec2a3854f0b1a 0x83433b886500ca 0xae2be89cd1646) (w 0x29e15681bd1b05 0x1e2c01587c5046a 0x9dc13f82f104f2 0x180c2938003006a)))) (q (q (q (w 0x19fc34e87210d52 0x23dc2a486510d2a 0x72c1ad812b02aa 0x74c0fc857d016a) (w 0x42ef80ab09c6 0x55c3c5402b9016 0x21ac2288b2304ee 0x13aa069c1f9119a)) (q (w 0x34c2828807030e 0xac24180c709aa 0x14055800104b6 0x834007831e8057) (w 0x99c0c08640801f 0x1f0c11a8459037a 0x219401c800f04f2 0x83429381870cee))) (q (q (w 0xbc413c80a6801f 0x3c3e28235006a 0x180c00085df0a4e 0x6c5ea400f83f2) (w 0x3c3e483a30fd6 0x1a74354825b0402 0x152432886950cfe 0x7e4055815511ee)) (q (w 0x245c3f3400f8056 0x201c0fc81550e12 0x412d848309aa 0x3e055802b001e) (w 0xdec32a8b130065 0x350c0dd85f48037 0x8d4408818b0faa 0x138c00780030f86))))) (q (q (q (q (w 0x201c00e87c28057 0xac2a4869503f2 0x13544b980f8803b 0x1cc4c3402b83a6) (w 0x13e433b81c3037a 0x1f54405820d14ee 0x13c3f3802b0ff2 0x201c3e18811030e)) (q (w 0x7e400e800f0006 0x1c242a486510cfe 0x1472007c0ab02aa 0x3a00ecb2300ea) (w 0x5ea007c0df031e 0xdec0b6402b83ae 0x3940c282668067 0x6dc0d48662806b))) (q (q (w 0x13e0d381148073 0x29e59181ff0bfd 0x3b2063c20d0b19 0x28941fc828b024a) (w 0x7e42a4869501c6 0x6242e280d3846a 0x169c31389410b7e 0x23dc26b85ab07be)) (q (w 0x3960fc823502aa 0x394408825f0081 0x8d407f83290ff2 0x201c3e18dbd09ae) (w 0x23dc00181f91012 0x2a8a020c00f02aa 0x102072c0f3115a 0x16f403340418282)))) (q (q (q (w 0xb143cb84b10c3a 0x1e0408d85d90fc2 0x8d430481c51332 0xc3de87db0fb2) (w 0x3c02085490ca2 0x104c06283fa80cf 0x3b6258811f02c6 0xb1c16480dd1211)) (q (w 0x26643c0803704d6 0xd44048029038a 0x3c2a48695046a 0x38201ac20d03f2) (w 0x20744cc878105e6 0x19c3e18235006a 0x3c02085490cfe 0xd412d80d8806b))) (q (q (w 0xdc0d9803a806f 0x16e417a40418002 0xbec12e87ae80cf 0x365411687d5035a) (w 0x153c1c9885b058a 0x1aa4328894118e2 0x1a742a486271276 0x13540208809038a)) (q (w 0xc3018001006e 0xde3e18035001e 0x1082006c00d17fd 0x174c255846b07d6) (w 0x9e41168a248083 0x202c529881101a2 0x7e440485490d2a 0x1604020816e81a3)))))))) (q (q (q (q (w 0x42ef80d08083 0x3c01a87c3006e 0x81443240358402 0x5443874037837e) (w 0x152432884d7031a 0x8d431389410e12 0xab2068c15511ee 0x199c0e0899503ca)) (q (w 0x25d412a8d5d0e72 0x19443ec80550fae 0x1560aa88f70a92 0x1f0c11a81af03f1) (w 0x154068880681bb 0xc3e1823501ba 0x177c30180350b12 0x36400788090002))) (q (q (w 0x4007825b09c2 0x34a02ac035013a 0x16ac2df85c507be 0x135c07f81890b4e) (w 0xc40888071b7a 0x55447b880903f2 0x3c02a86271282 0x29ba068c7c3046a)) (q (w 0x2a069c577134a 0x15bc065801f07ea 0x1f2c01e81f103c6 0x2ffc05e8dbd05aa) (w 0x27c02f856e807b 0xd84195859700ca 0x2f43f3803d0ff2 0xb545ff88070202)))) (q (q (q (w 0xc3e5880903f2 0x3c02a80d1006a 0x1dc1d2403d8002 0x1a544088807059a) (w 0x8043e1803d0a92 0x3e00780551012 0x3e007809d0069 0xd0201acb1101e9)) (q (w 0xf60d08167021e 0x29a02ac00f0f65 0x1d845a64077852e 0x90c1fa82a8814f) (w 0x2f637480190016 0x16040cb805b17a1 0x8c435282de8197 0xc0ac8943074a))) (w 0x26542aa84d70c06 0x68c06b038a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(1,1581242),(2,215),(6,113812742602798),(7,1523767),(8,8486470661088258187378),(9,34760565164878382823202822),(10,14161666199),(11,9335174026807401980018),(12,14698537099),(13,76171182144862937690104015),(14,9187564028380088311922),(15,986401031759044747),(16,58830448975883),(18,13893034119),(20,1053944570607689742),(21,8671010166567827906707),(24,986399382491603083),(25,71032472540147878844317811),(26,986398280094212210),(27,91277847448042775972798509),(28,129208119533682),(29,238),(30,4746653365566915461914145561034798),(31,7261870192064704909931283600498710),(32,616563963110808357464184045682),(33,8539508527287539113596986302324758),(34,69955653855569445169670854628402978838),(35,792727552393306248),(36,15705055278),(37,47832514355238),(38,1121520566727778418),(39,972869339001831560),(40,102816619053134),(41,842273747042017394),(42,1523894),(43,114857251103395483030028348),(45,1071970524526157963),(46,13873086517063852032056),(48,16980517085),(51,1139547610425794674),(53,1695790),(55,896344759624742140620124733487),(56,66194370739048437453832234),(58,1121513417552896114),(59,9335174024611533086873),(61,120960977551514),(62,79724190720046),(64,30830486416546749686562822),(66,64383085109611325142737034),(67,9150512885652033036366),(68,113809051148334),(69,1121499123901980838),(70,4612167939325604257818),(71,517972787999858726),(72,927820147581829167),(74,120410617757850),(76,130855776895118),(78,1974503),(80,63145348026064927664573552429346816026),(81,120410617782426),(83,1139547610090741874),(85,1925166),(86,9150643533480527052914),(87,963870385950072966),(88,66498963705999737037619338),(90,129207784562827),(92,1974318),(93,11879456814),(94,9335174018014664646770),(95,9187518980838405644334),(96,4422102624257213091369524367876211),(97,7637816823965671366790),(99,13577312604388730609711),(100,986399381619105906),(101,8523350638984000815243),(102,4575211411229903487004),(104,42041034286034375777282140661260705820),(105,5111783787106199810167836115632335),(106,1581239),(107,9187316318854502883443),(109,990912328639144083),(111,1925351),(114,5132066196407619976145780923236467),(116,1925327),(118,626463856463079546645904564339),(119,851239157404917786),(120,113252851990550),(123,8670987648569556943002),(125,8486470663288824971398),(129,990912328639144093),(132,792724803412148267),(133,8634062630277010899082),(134,986399381686542483),(136,127007485730951),(137,986399382491603098),(143,1139531116342124698),(144,130855776641163),(150,27202970889757340920266758),(151,1071983718800376009),(157,990912328303599755),(158,16175128721),(159,8080637785668265795699),(160,1892398),(161,108203325485551235583762470),(166,8634062632473685024815),(167,869278850789572753),(169,93700901469985510829514802),(170,420),(173,8634062628076712517679),(179,113812742193198),(180,1085481323139833991),(182,8080637785666051260531),(184,7708211984171665776226566818062434),(188,9298276008673820950574),(190,1139531115805499549),(191,66498779098929819039178891),(199,1974507),(200,100616522227758),(201,11208286254),(202,102815813951534),(206,8855513644349823500335),(207,1974479),(208,16040714286),(209,4464630036425815547983),(213,6937198172229634782358807857717270),(216,63145794036039231885188840001720819769),(218,1053958323831988271),(230,93468220252206),(231,968374537145081902),(234,8633918497493259206703),(236,70729060223369592003510319),(240,8633846428353745231919),(243,113812003971118),(245,1053945679448522799),(246,932341891030114350),(247,842273744961290286),(251,616567892599378012461369319538),(252,86),(253,47834259308566),(254,75259875432023017860251670),(256,1523776),(259,130855776403527),(263,508963386433069073),(265,4132358931477682290704),(275,47834259308599),(286,16980123835),(288,102816619585650),(290,102816350888050),(292,16711688238),(293,100067571810419),(299,9150512907648506642489),(311,828762947018973298),(323,6936818031167041331340),(328,1058472919313735794),(334,113809185431598),(344,990897483755503756),(347,842266599142613106),(348,31435871731116144759070767),(359,134155586650226),(362,1573020),(365,1071983716048068679),(366,4575067281746565627932),(372,886401642377635721902182555727),(380,9187437916593593720982),(381,1441187618913452080),(382,842273747645841542),(395,4612203991214515216463),(399,11806425149670160793647),(405,463918595677175822),(407,8338910223695779127410),(420,108816532174566936611143718),(423,1058466323519627468),(433,1558295504352829451),(437,32039633624114613744893962),(452,12550373440),(464,864787895008985224),(466,481918149437284378),(471,104584702257691367991533587),(473,846820507706404471567714803734),(480,623996742056138868812214173756),(486,1135020365459718257),(487,378345254753468432),(514,27506272503543844068458511),(524,117661637206151),(526,50583642456090),(533,12765664863547799822362),(535,846825948315481241548315213846),(536,1540278906820018198),(537,58032387354609374378450970),(540,1139513522344140947),(541,1121523313090437255),(542,1121496922798055538),(544,623994323983066610743913406543),(555,1135043460707270770),(557,199018786078797),(559,5755947167478973161532),(560,1139531114798792861),(567,8486321959278500765718),(569,1139527816330846322),(574,1558295504352788506),(576,30790016974870),(581,747788327763868571996120236046),(605,544983387359035417),(608,9150666053128802877545),(611,12322888959833657655343),(612,1540279456911474743),(613,3357699279667998572614),(623,129208120270962),(625,15436898419),(626,15705333875),(630,4612231017210795745367),(635,616559730283776518244101374091),(646,309521583996839002461234987056),(647,4427691511731091570732),(648,9335110971468507898056),(649,563013732679770189),(666,11142342370713533800486),(670,130305953980587),(672,113259361722383),(676,432),(712,103367400792108542871592982),(718,9335169525961721348211),(727,134705409581170),(729,124808731189362),(731,842271545871089778),(732,139104933027954),(746,563012083009683516),(748,777497074875311477968066723887),(749,1693419987324829752),(757,1711436585663037500),(762,9298240007917839073450),(776,4612203994514123972650),(779,1499200),(781,10994750418568285085706),(784,76473708738656327737770163),(791,28723617905),(794,842273746773524594),(801,4206118886174890491922),(805,3449143),(806,31435871654542306642878486),(807,3514655),(808,3547451),(809,424),(814,136352328237113),(817,1058473471284396146),(818,12282290222),(827,463901001410535438),(831,3547439),(833,103366643605651),(835,7505115550092362133623752429551632),(837,74962256289190369471160367),(842,3547447),(843,9298276032309361516649),(846,413),(847,428),(851,136355885244595),(853,3547457),(854,517972787932479526),(858,9298240005717674803242),(860,108203104088588605979025455),(862,70730646931578211273465906),(863,91281500304216125042147366),(869,3481935),(876,4612167953621134778447),(878,3449175),(880,3514711),(884,16711606407),(885,856730677555863171585989828686),(888,3514715),(892,124259109585010),(899,16711688337),(900,3449191),(901,932350685781024902),(904,3383659),(913,1085473625619013777),(914,3481969),(919,563013732679901244),(920,3506368),(935,563016481593065532),(936,4243215057748501389391),(940,544999334170386520),(942,32989308665882),(946,846820508149126327687409426454),(949,1080969473349509184),(963,117659959230487),(968,136349912072312),(970,14020088512500851777563),(976,4612231017211802509372),(978,1697887849535553558),(982,517972787932512298),(983,26391433527334),(992,1085494516071473297),(1012,70730646814484068185931814),(1014,824242854582960266),(1017,1288072927291588630),(1019,8486466127797655748697),(1034,837770146072379507),(1041,7505115550093174195750185911320626),(1047,6899902032168378056819),(1048,1139547610090455154),(1050,136354877808745),(1052,463919145969901590),(1060,3481959),(1062,100617260687510),(1063,1278104),(1068,842274297670320242),(1070,116004315774998),(1071,1135044010798751859),(1079,136905372786864),(1081,1139547609687883890),(1082,1139547609419415666),(1083,1139547607271874674),(1085,8338910223695174844530),(1090,846779546498056307),(1094,1139547607271792754),(1095,1139513522008596634),(1099,16174817464),(1103,103914385932346),(1105,1139531116141191322),(1106,3481903),(1108,126456051392551),(1111,3416445),(1123,1017933924591100018),(1124,3416411),(1131,8855473062466562695215),(1133,1499292),(1136,128658296430691),(1141,1581212),(1142,842274297670213779),(1144,138553096110173),(1147,3449203),(1149,1071974922706862215),(1151,463901001343385614),(1153,1745010702),(1157,3947837444795876392966),(1160,9150639008432972570679),(1165,517964540790104090),(1172,76473745587107379573063794),(1176,114852565094406983399596124),(1180,3481963),(1184,3416427),(1191,111230473644551600002105391),(1192,106115422879901),(1196,14020088508102268911676),(1201,14020088509751939129436),(1206,127008761307334),(1216,1914056233065988110),(1217,12282380438),(1220,1278096),(1222,1581244),(1223,116010692010099),(1224,13872514559911175979064),(1232,517963990832963606),(1234,8781686127410928017613),(1239,12765664862997775466522),(1241,869297543829495962),(1249,522480784801194034),(1251,102814874558598),(1256,1071970524055822351),(1264,9297843626821280489496),(1266,12953264273),(1269,12282175623),(1271,106114684428430),(1291,13208413754460270772294),(1298,1396163716999209010),(1300,130857387704518),(1312,3408064),(1320,869297544366366874),(1321,138554573144173),(1323,7969817682697042165905),(1336,224858517020733),(1337,26297235985448724523532298),(1339,11142342363015744405542),(1342,896306371543924372040243961903),(1350,1819516375354712111),(1357,13356357008817132494890),(1368,139103053611165),(1369,1121523314298642585),(1372,6789108968389319221384),(1385,1504245711217672239),(1395,1139516821147566234),(1410,1135039612953878729),(1416,121510733349021),(1420,20065976364),(1423,1121523315976560841),(1425,136903761952921),(1435,136905372590225),(1448,129207314800782),(1455,36272091640008665385730100),(1468,15503941839),(1469,136905574113463),(1492,986394433816969373),(1495,222657211752454),(1520,71939609680763667063554191),(1522,1630433364417462314),(1530,923334691171475592),(1535,1573008),(1543,131951059927069),(1554,224308023312483),(1557,111225640025577860217970735),(1569,1139544862251368636),(1574,138548935262332),(1576,136905573728423),(1578,111829881547431942942285874),(1583,7969898747490334834833),(1584,1139531114798727325),(1592,13355929156955920621615),(1609,1121502422637977753),(1612,1117005966950203505),(1663,119860592730187),(1670,1396163716999208998),(1677,13824811023),(1680,222654258888719),(1683,109412398870107956040917039),(1692,837770698042949747),(1697,562985691509047338),(1738,11585037196439035723823),(1751,1245328),(1752,1080943082922696719),(1758,1573016),(1772,128102836584584),(1782,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x29dc06cc1831a71 0x236c0a2880701a2 0x71402a8dbd052e 0x152433f87c31012) (w 0x4405806b01d2 0x3bc05840d18006 0x17c3fc805b0252 0x2c7c03b80e51562)) (q (w 0x1ac00080d10b02 0x36f402a88db000a 0xc40487c317fe 0x1ba02dc0e909ca) (w 0x29044a0880909ae 0x1be001806b01d2 0x2ae40b080970131 0x2c07380c50262))) (q (q (w 0x2ffc37480191622 0x23203bcdbd052e 0x1ac3fc82010252 0x204407488090f86) (w 0x2a6c405408d80b6 0x160458f808d00ee 0x16c408806f100e 0x42728a411282)) (q (w 0x20240e2805511b6 0xc3e1806b01d2 0x2f4053892880b7 0x64463800a80df) (w 0x4a46f683a480ef 0x1bc40880770ff2 0x202400286e909c2 0x1de2dc8b7a80df)))) (q (q (q (w 0x1ba46de843d0015 0x23600180550002 0x23403f80750195 0x46de829717fe) (w 0x16c037800300aa 0x403580030f86 0x1560cf805501d2 0x16e3f280870765)) (q (w 0xc740d587f70ec9 0x1ab202dc42f00b6 0x2ac037c80901b2 0x1f9c18e8dbd052e) (w 0x1540fc8003100e 0x1fe00787b30002 0x21e075819104e5 0x21d444684f704e5))) (q (q (w 0x3c3d9829710ee 0x350c05d8108811b 0x314403e826d0456 0x2044166872f0b7a) (w 0x1f0c005807d011a 0x20246de8297010e 0xc00787b30156 0xa5c100807f04de)) (q (w 0x3c3d980031b7a 0x4d404a407d8002 0x7ec3fc83d30702 0x205400580cf0b22) (w 0xc7416a800f0f66 0x1a7c37080550fce 0x1fe0fc8003100e 0x21e00789eb0f65))))) (q (q (q (q (w 0x36f414b807f00dd 0x1f9c18e800f0f66 0x7e4001880700aa 0x39c0d48ab880df) (w 0xb54043806f1a72 0x1ecc0018dbd052e 0x1fe2037c001001e 0x1d7408c8479012a)) (q (w 0xf4c43a8811059a 0x8ac41c81fb08a2 0xa5c139826d019e 0xd6c0fc831d1b7a) (w 0x15468d81f280ff 0x60c03f4087841a 0x1bc10084c7010e 0x194c45286cb00fa))) (q (q (w 0xc3f387c3100e 0x400787b303f2 0xc5ff407d80aa 0x1f405d80be80ff) (w 0xc6de807f1016 0x21e000800f0f66 0x1ecc00180d71b79 0x14d4100408d801e)) (q (w 0x194c452808d0306 0x154000880b0fce 0x37c03e408d810e 0x7da04bc07f1016) (w 0x17640828b110a32 0xb14166815f0562 0x19441598d950232 0x16cc2d78c710e32)))) (q (q (q (w 0xb5403b881109aa 0x71400787b31b7a 0x8ac00187c31012 0x1c44390894e8133) (w 0x7c28287f914fa 0x1d419e831309fe 0x2c02c80991566 0x14139826d01ce)) (q (w 0xa5c02a87e70f86 0x20242a8843b010e 0x23403b8811012e 0x1fc405807d05aa) (w 0x400787b31b7a 0x16f44b1401f8006 0x1464236849d0bfa 0x2c09a803100f6))) (q (q (w 0x13543fc835b118e 0x22bc6938a7d0a62 0x60c35f86791282 0x20240e28551003e) (w 0x1f9c3e1843b012e 0x2044043829700aa 0x1f416a808d00ee 0x1ecc6de807f1016)) (q (w 0x7e0018001001e 0x1be00f813d00dd 0x27c01880270121 0xd8410187f917ea) (w 0xd6c0c788090052 0x1b2c05c8079098e 0x1f9c0fc88070ca6 0x7402f830d00aa)))))) (q (q (q (q (q (w 0xc16a8dbd052e 0x7c037800f0f66 0x36f43e0800100fe 0x3c00187b300fe) (w 0xe1518001803e 0x1672007c23d0001 0x188a00ec00105c6 0x47c45186a70ada)) (q (w 0x4dc17284610962 0x14f4310401f8002 0x5f423084b1023e 0x7c000813705ca) (w 0x7e055801d05aa 0x9e0008c6105a9 0x76055801d003e 0x208426089111321))) (q (q (w 0x1a743a087b5103e 0xa65d48000803f 0x201a018c0ab0091 0x21240fc87e705d2) (w 0x202c407801f0ca6 0x2ac00e803100d6 0x744000401d8492 0x1562db8000803f)) (q (w 0x202fc1390001 0x4cc000406f826e 0x1de170800080eb 0x203ec2bb0001) (w 0xb04000407f857e 0x23615e8000810f 0x204bc2e50001 0x90400040998586)))) (q (q (q (w 0x2c60ca8000814f 0x205ec2450001 0xc44f40bf856a 0x35e476800081a3) (w 0x206cc6350001 0x32400040dd836a 0x36e06d80008193 0x2070c2b70001)) (q (w 0x40c00040e595ce 0x3ae630800081d3 0x2077c6830001 0x216400040f39926) (w 0x3e6086800081eb 0x4b207fc00305b9 0x271c00041018006 0x41609d80008207))) (q (q (w 0x2084c13f0001 0x764000410d83aa 0x46e4428000821f 0x208fc9b30001) (w 0x7ac000412594a2 0x4ae0ad80008253 0x2028c0510001 0x22c000412d88c2)) (q (w 0x4c641780008117 0x2099c0030c85 0x79c00041358e46 0x4e61978000826f) (w 0x209dc1710001 0x7bc000413d82f2 0xe001861a827f 0x20a8c9510001))))) (q (q (q (q (w 0xe24000415785fa 0x14e029800082b3 0x20adc17d0001 0x223c000415f8872) (w 0x6143800082c3 0x18441ad815b1021 0x202416a88070f5a 0x7405581bb1016)) (q (w 0x1bc26b813a82b7 0x202416a88071022 0x740ad80271016 0x1a74329874d1272) (w 0x2fc621401d8156 0x2172013c5b91062 0x1bc18e810b01c6 0xc416a88070fce))) (q (q (w 0x2ac3d981f90162 0xa04240403180d6 0x264071822b0faa 0x12440782d500de) (w 0x2ac3d981f90062 0x148c0c981b88063 0xd6c06481130016 0x154432989390a62)) (q (w 0x1bc14f80bb005a 0xb546de8bff1016 0x2c401382491022 0x452013c8090376) (w 0x15407e81051646 0xa7c01681cd093a 0x26407082c50baa 0x1bc075881100fe)))) (q (q (q (w 0xb546de8bff1016 0x202401880270492 0x2ac270801d000a 0x106404488fa803b) (w 0x17c04c40278342 0x6401381570016 0xa54332808a804f 0xb143d0813c805b)) (q (w 0x202c096808d1022 0x35440782d500de 0x1f9c0dd80268063 0x29c26b82e900e2) (w 0x202c40780310456 0x212416a806f1012 0x35440381f90ca6 0x7401680ab003a))) (q (q (w 0x8c0b3401d8172 0xf405d808903da 0x8e0028137053a 0x132c1a583c90809) (w 0x33fc18e88390656 0x1245ff80230fce 0x7e407180ab1012 0x1ecc40588070ff2)) (q (w 0x32011c0b9003a 0x194c4248a17062a 0x2e4405400d81aa 0x201c40788e1001a) (w 0x7e2006c0230156 0x1fe440787e70346 0x3600e800d100e 0x73c008813f0015))))))) (q (q (q (q (q (q (w 0x14405381390752 0x7405584e1001a 0x36011802d0046 0x1fec40286110ff9) (w 0x18443b940118ffe 0x1eda00ec7770eea 0x1ee43da87bb0f42 0x360a0800c8047)) (q (w 0x1fe43d983db044d 0x54c3d940278fea 0x1f4c18b87ce805b 0x150424540318fb2) (w 0x27ba01ec653114a 0x49442740498122 0x15f401e89e50496 0x17e01d800d0376))) (q (q (w 0x88402f80070091 0x3400f857d007a 0x1e4a01ec03b0376 0x3132024c79108be) (w 0x5d402489e5003a 0x1e7400c801102e6 0x234092810d058a 0x4405f898c8023)) (q (w 0x3401d803d033a 0x36ba008c00f0376 0x76383898901e6 0x1a446b86110ef9) (w 0x22a40fa87af1b62 0x3432988a51012 0x3c0dd80110e0e 0x18c04f4011807a)))) (q (q (q (w 0x1a7c370805b01ee 0x8843c3811f09c6 0x34004809113ca 0x26405b80fb0fea) (w 0x17d42be8131000e 0xf3201ec0e509c6 0x36c64c849d0e9e 0x5d434340499016)) (q (w 0x1e740aa88f70092 0x2dc07d87f5007a 0xb14003822b131e 0x47c09880990afa) (w 0x39427185f50236 0xee404f403d8022 0x24051809500c6 0x1af425d89e08013))) (q (q (w 0x243c880050fea 0x47c110814f0076 0x4c405b80b301ba 0x8ac08d82c50046) (w 0xf400880e50132 0x117c3fe4009801a 0x83c3bd403b8f42 0x1a5c35c40499032)) (q (w 0x36a02dc81b1042 0x16c01d874f093a 0x8c41180090092 0x26416280dd0456) (w 0x39408f811b0262 0x23dc32988490022 0x26006803d02aa 0x12401dc03b00b5))))) (q (q (q (q (w 0x1dc011879d181e 0x1263298849058a 0x8c411803b0f21 0x8ac05980b7029e) (w 0x4c404c82c50256 0x2124072811f0236 0x8e0aa88f70ca6 0x46c098812b0091)) (q (w 0xf4004802301ca 0x2622004c011001a 0x44004811f0e0e 0x462be801a8013) (w 0xa00dc22b010d 0x982001c1df1632 0x2a32011c22f04f2 0x61c47f87af1a42))) (q (q (w 0xf60dd80988077 0x8ac11b822f0076 0x192c3eb818704ce 0x3201dc0e302aa) (w 0x8ac01e40499152 0xec024826714ee 0x22943d981f901c6 0x340aa864b0ca6)) (q (w 0xc8c009403b9016 0x61c30886ad04ce 0x4e3eb87e10fb2 0x8dc039890b1011) (w 0x8c53b826703e6 0x38c009820d0092 0x22943d981f9001a 0x4e0aa864b0ca6)))) (q (q (q (w 0x3b2004c0090075 0x6ec00d4023812e 0xee0c780088037 0x15dc14082070fd1) (w 0xbdc0ed8212807b 0x2ffc049867711fe 0x162433b8203060e 0xf41a4404984ee)) (q (w 0x1624488825709ae 0x225c5ff87e7166e 0x19403c8d210e1a 0x9dc11b822f0092) (w 0x38c0c3826504ce 0x194c42481f90f66 0x201c00681550c96 0x1eba004c0090076))) (q (q (w 0x2604329403b830e 0xfe01f8430807b 0x1e740b281e100fd 0x24c4162849d0296) (w 0x1f643ed876b0782 0x22a024c1190fbe 0x43202dc2950332 0x17e006801902ae)) (q (w 0x55c00580ef1305 0xf408c801a80c7 0x34468d87f303fa 0x180c16a87e70ff2) (w 0x7e434f864f01c6 0x8e03780228037 0x1fca032c0771319 0x1e7440787e70f2a)))))) (q (q (q (q (q (w 0x144c53940699022 0x1c61e48a7280d7 0xf6c1d7812703f6 0x1143e987f308a6) (w 0x38c3e787df0fb6 0x1a7c37886e10c9e 0x114c038404582aa 0x26841d781fb06c6)) (q (w 0x209c41487f107b6 0x1bc4370864f100a 0x8c6de40718d3e 0x3fa011c00505aa) (w 0x1ce117803d03ba 0x346c016820d063e 0x1ecc301865d1016 0x1a54355817705de))) (q (q (w 0x1aa044c1f90a92 0x114c3f983af024e 0x1f9c40587f90b7e 0x193c002880f004e) (w 0x1c434f86f10dc2 0x38c0aa80430112 0x217a021c1f90f66 0x1c63ea806b801e)) (q (w 0x8c3f980490fc1 0x193c3d980e30f9e 0x7e434e874d0d3e 0x5340144049801a) (w 0x1c4024800f00d2 0x193c3d980e3000a 0x37c34e874d0d3e 0x562014c00d03f2)))) (q (q (q (w 0x1e8a018c1f90062 0x1e6a024c805023a 0x1ff2034c79f062e 0x4740a3814912b2) (w 0x11043f9804900d2 0x1bc432780050dd6 0x7e434e874d0d3e 0x37c03580308093)) (q (w 0x8ac09440318052 0x1dc18182770902 0xc4022800f0092 0x1ecc07180050052) (w 0xa606f800d03f2 0xf40dd812b0261 0x83416a8d1b00de 0x37c01482ef1016))) (q (q (w 0xc5c3fc4031801a 0x83400d88110fce 0x340fc880b1012 0xa4018804305de) (w 0x2743d9800d01be 0x23ac11181508037 0xc603782d48053 0x7e43d980e301e1)) (q (w 0x6c0048119001a 0x2022021c6170037 0x203c3d0804581be 0x6ec03f805b058a) (w 0x204468d820d007a 0x8c02180311016 0xc6006801b01aa 0x332024c2970115))))) (q (q (q (q (w 0x10744e1835d0816 0x1f408c822b08fa 0x1bc4301809700fe 0x112034c3db0d3e) (w 0xf2c0348811062e 0x346c106803d0376 0xb543f387f91016 0x10c0bb81f901aa)) (q (w 0x27400d800d0062 0x1240d481148063 0x203c0678451052e 0x1fe40d185910ea2) (w 0x35440387e71b7a 0x10e0fc869f0dc2 0xbc048815d0135 0x424089800701f2))) (q (q (w 0xcac1ad807b02da 0x1416a8dbd00de 0x201c006807903f2 0x3543f38bff0062) (w 0x6c01880430036 0x1bc0978112800f 0x54042401b8b02 0x2c4418980e907da)) (q (w 0x36f416a8bff0032 0xc65bc8006802b 0x24008802500bd 0xb54037803109c6) (w 0xca021c023000e 0xae03780050056 0x22a44078143100d 0x35440489890e0e)))) (q (q (q (w 0x1bc40581550e12 0xc427180090022 0x3402180d5001e 0x146c2fe4011800e) (w 0x13542d285bd053e 0xc540aa88f712da 0xc60fc83db03f6 0x1bc448189d108f9)) (q (w 0x114401840438d3e 0x1c3d980e30992 0x1b843fc83db1b7a 0x16c00881f90d3e) (w 0xc7c0b580728063 0x8341408043005a 0x1a543ea83151016 0x142a480270d56))) (q (q (w 0x1fe41ed82d5028a 0x7e43d980e3101e 0x16fc28983ce808b 0x2684022834708a6) (w 0xea43d980e3004e 0x203c3fc8bff0126 0x11600281f91016 0x32c03a84b302fd)) (q (w 0x2ffc0af870b0016 0x16e0128dbd05aa 0x1f5410682f10a19 0x16fc2a887a10a26) (w 0x37c404805b1022 0xc4407880b008a 0x1604008800d0ff2 0x47448d4031800e)))))))) (q (q (q (q (q (q (w 0x7e43fc88f10f3a 0xc4008800f00ca 0x7ec18a80428063 0x101c1c880cc808b) (w 0x7ec21589af068e 0x2407184c90232 0x1a7c37886e10f66 0x16e0fc83db0062)) (q (w 0x69438580590741 0x57c03180598352 0x25c02d80250092 0x36f45ff80070c06) (w 0xb540a280110ff2 0x15f408c804480c7 0x1ecc009800901c6 0xf6c4058031000e))) (q (q (w 0x18c0fc80110ff2 0x35c02c800a8027 0x4c01282970092 0x36f416a8bff000e) (w 0x940af80c28027 0x2ffc003860300b6 0xb540a280110ff2 0x1d640d887d48093)) (q (w 0x124408805d0b7e 0x202c009880f0a0e 0x1d343a08721100e 0x4e0fc80310d3a) (w 0x201c41a88a9011d 0xd1c20384a106d6 0x268421589af1016 0x7401388110ff2)))) (q (q (q (w 0x14007869f0de2 0x1ecc071890300da 0x2408c81f901aa 0x44018801301aa) (w 0x3e00383a9001a 0xac1b78b050029 0x3c00380230036 0x614040401185aa)) (q (w 0x10c68681270246 0x1f5418a83470502 0x152401389a10d2a 0xf6c40783a9000a) (w 0x340fc87b301c6 0x2ffc59b84e70aee 0x3c00887f9000e 0x36f40078bff0f82))) (q (q (w 0x1fe41ed80448023 0x24071811900de 0x1c2bb81f90f66 0x26007801105aa) (w 0xd3c07380c518bd 0x269402f8033002a 0x36f40818577000a 0xb54008800f17fe)) (q (w 0x4e0038009004a 0x39c06280c114ad 0x138c05a800b02ae 0x58440840238206) (w 0x238462a84ed0456 0x4c3fc80231012 0x23dc59b880f0206 0x201c004802502aa))))) (q (q (q (q (w 0x1416a8dbd0022 0x3c5ff800703f2 0xfa003c00f0052 0x136c22d4009863a) (w 0x28a2007c70114e6 0x137c37c8511065a 0xa42008c57d000e 0x4405a80550672)) (q (w 0x32008c00709be 0x37c34540098012 0x4d406a81f9001a 0x36f44278daf003a) (w 0xc1c13b84808027 0x4c094822b0442 0x143c387b3001a 0x213c6d7807701aa))) (q (q (w 0x1c00b40139b7a 0x1e942ed40178026 0x158c030861e803b 0x198c5f08dd88047) (w 0x962bd800709be 0x69c02780af022d 0x2b401c80250336 0x2ffc00280130022)) (q (w 0x4600382d5002e 0x1c946158397079d 0xae418d869108a6 0x20d43268265003a) (w 0xa0400888071152 0x2ffc04980e30faa 0x5c40781f90f66 0xb5404b80231016)))) (q (q (q (w 0x1c2401f4011801a 0x63c40540178dba 0x19ec3258016803b 0x1f9c68d831d03e6) (w 0x1c2a00bc00d03f2 0xdec5a880c90106 0x2d7a011cbff000e 0x31c24f84a10a12)) (q (w 0xbc400180a10bd6 0x5ac0dd8d0d04f2 0x22bc390864b00da 0x55433b803b0de2) (w 0x1fe43178a410d3a 0x1c10680170046 0x38c00888110a4e 0x1f5445487b303f2))) (q (q (w 0x177c00680df100e 0x19740254003803a 0x3406f88a90006 0x1fb2001c1f90f66) (w 0x362008c01301ce 0x14c00f8011109a 0xb540018007014e 0x5e112886e8007)) (q (w 0x7604b84b110e5 0x11cc03384e11251 0x4c003801d012e 0x9dc17c401d800a) (w 0x289438580fd0196 0x7e11580bd00aa 0x40413c80a90901 0x6fc0e381850a1e)))))) (q (q (q (q (q (w 0x346c3f9803d03e6 0x194c45280e30fce 0x8e0fc87310c9e 0xd4591802f06b1) (w 0x444005836f076a 0x8c00c801b0082 0x253c1068505069a 0x4c27380171016)) (q (w 0x1c842ef814517fe 0xb543ea801d0d3a 0x1ecc0018809000e 0x15a011c475001a) (w 0xbc416780d30b7a 0x24686822b0fce 0x201c454846f009a 0x38c002802309c2))) (q (q (w 0x192c408869d0e9a 0x740aa87090dba 0x3400382d50faa 0x260fc87b30006) (w 0xf2456981c714e5 0x33fc35a86d9075e 0x232440888090fce 0x1b2c0aa86dd1482)) (q (w 0x7e4398864f0ca6 0x1752011c80b0ff2 0xf3c043849f058a 0x96297845b0376) (w 0x60c0528d2103e5 0x136c27d887b0e02 0x1c006802509aa 0x7c2738653114a)))) (q (q (q (w 0xea42c081110206 0x834282834d0046 0x5c4058a53129e 0x2ffc04980050026) (w 0x2024408869d0e42 0x5543258a411282 0x1c16a87d5003a 0x7e43d98003001a)) (q (w 0x4ca00bc0090ff2 0x8ac127887b014a 0x22a423780371a1a 0x2400b84e1100e) (w 0x554329864b114a 0x202400280e30faa 0x7e43d98003001a 0x7840754005800e))) (q (q (w 0x3404b84b10562 0xb540378bff0006 0x29c4612845a8013 0x294c106831f0a1a) (w 0x250440480071016 0x3434e86a91482 0x203c14088110006 0x2b4a00bc7b3000a)) (q (w 0x4041b2802105b6 0x194c36587f30152 0x540b4810e803b 0x1f9c00c801b06de) (w 0x22a400b8575003a 0x34340c18185030e 0x243ea8281005a 0x2ffc404847500de))))) (q (q (q (q (w 0x203c00382d5028a 0x55432580e3000a 0xc00687310c9e 0x32004c1f90f66) (w 0x25c016822b0252 0x554325800505aa 0x3a00ac1f90006 0xebc5698127175e)) (q (w 0x1f9c67f84330db2 0x232440481f9000e 0x55436e8a411282 0x1cc432786530d96) (w 0x3e3fc8003001a 0x78409080010015 0x6009800d010e 0x135428b8be50b35))) (q (q (w 0xbec22b820303d2 0x4440818001058a 0x22a400b8575001e 0x34341158185030e) (w 0x20443ea8281005a 0x1aa43258009002a 0x290434e81551282 0x2ffc404800705aa)) (q (w 0x7e43d98003001a 0x42000c005101e 0x36407a8107008e 0x7d401e81830406) (w 0x6ec0098007001a 0x14c03c8653114a 0xb545ff800100a2 0x2794000c007001a)))) (w 0x1944c440038026 0x10006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h48 h55 h59 h61 h79 h84 h86 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1181 u95 95),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨Z332,Z1401,(R Z2302 u61 61),Z3547⟩,⟨Z593,(R (R Z1654 u95 95) u128 128),(R Z2645 u123 123),Z3773⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z1898,(R u127 Z2849 127),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1225 84),Z2166,(R Z3228 u125 125)⟩,⟨(R (R Z404 u80 80) u104 104),(R Z1443 u90 90),Z2337,Z3595⟩,⟨(R u15 Z630 15),Z1765,(R u84 Z2692 84),Z3826⟩,⟨Z962,(R u98 Z1948 98),Z2922,Z3959⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2209,Z3323⟩,⟨Z455,(R Z1498 u125 125),(R u63 Z2394 63),Z3661⟩,⟨(R Z668 u79 79),(R Z1796 u97 97),Z2742,Z3858⟩,⟨Z1032,(R Z2007 u104 104),Z2968,Z4055⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1363 u31 31) u59 59),Z2252,Z3472⟩,⟨(R u15 Z530 15),Z1529,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨(R Z719 u80 80),Z1866,(R Z2779 u50 50),Z3886⟩,⟨(R u18 Z1087 18),(R Z2088 u33 33),Z3086,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4136 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,(R u34 Z2131 34),(R Z3198 u61 61)⟩,⟨Z345,(R Z1415 u20 20),Z2311,Z3566⟩,⟨Z600,(R u34 Z1719 34),Z2653,Z3787⟩,⟨Z936,(R Z1903 u97 97),Z2859,Z3930⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4167,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1232 u86 86),Z2185,(R u127 Z3260 127)⟩,⟨(R u1 Z423 1),Z1455,Z2361,Z3614⟩,⟨(R u15 Z634 15),(R Z1770 u33 33),Z2710,Z3832⟩,⟨(R u84 (R u82 Z999 82) 84),Z1958,(R (R Z2935 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1283 u81 81) u90 90),(R Z2219 u123 123),Z3328⟩,⟨Z498,Z1502,(R u63 (R u15 Z2401 15) 63),Z3683⟩,⟨(R u16 Z675 16),(R u34 Z1802 34),(R Z2750 u125 125),Z3866⟩,⟨(R Z1048 u17 17),(R u40 Z2014 40),Z2978,Z4061⟩⟩,⟨⟨(R u15 Z308 15),Z1370,Z2259,Z3493⟩,⟨Z542,(R (R Z1547 u86 86) u90 90),(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z1874 u33 33),Z2793,Z3902⟩,⟨Z1130,Z2094,(R Z3093 u59 59),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4140 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1197,(R u98 Z2151 98),Z3220⟩,⟨(R Z352 u79 79),Z1427,(R Z2323 u125 125),Z3577⟩,⟨(R Z614 u80 80),(R u98 Z1739 98),(R (R Z2673 u20 20) u50 50),Z3801⟩,⟨(R u84 Z948 84),(R u34 Z1910 34),Z2892,Z3938⟩⟩,⟨⟨(R u84 Z186 84),Z1242,(R Z2196 u59 59),(R u63 Z3268 63)⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),Z2365,Z3633⟩,⟨Z651,Z1780,(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z1984 u55 55),Z2948,Z4040⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),Z2223,Z3339⟩,⟨Z515,Z1507,(R u127 Z2425 127),Z3691⟩,⟨Z705,(R u98 Z1828 98),Z2755,Z3875⟩,⟨Z1069,(R (R u40 Z2037 40) u48 48),Z2992,Z4068⟩⟩,⟨⟨Z316,(R Z1391 u123 123),(R Z2271 u112 112),Z3500⟩,⟨Z554,(R u16 Z1618 16),Z2621,Z3739⟩,⟨(R (R u15 Z750 15) u31 31),Z1881,(R (R Z2805 u86 86) u114 114),(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2103,Z3112,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1215 84),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z400 u80 80),(R u84 Z1437 84),(R Z2327 u125 125),Z3589⟩,⟨Z618,Z1752,Z2681,Z3809⟩,⟨(R u84 Z952 84),(R u34 Z1922 34),(R (R Z2910 u104 104) u128 128),Z3949⟩⟩,⟨⟨(R u1 Z206 1),Z1254,Z2201,Z3317⟩,⟨(R u65 Z447 65),Z1490,(R Z2377 u112 112),Z3642⟩,⟨Z663,Z1791,Z2732,Z3847⟩,⟨(R u84 Z1021 84),Z2000,(R (R Z2961 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z275,Z1311,Z2239,Z3462⟩,⟨(R u15 Z524 15),Z1513,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3704⟩,⟨Z715,(R Z1850 u104 104),Z2762,Z3882⟩,⟨(R (R Z1074 u81 81) u86 86),Z2070,(R (R Z3015 u90 90) u114 114),Z4074⟩⟩,⟨⟨(R u15 Z320 15),Z1395,Z2294,Z3538⟩,⟨(R Z561 u79 79),(R u16 Z1625 16),(R Z2641 u123 123),Z3756⟩,⟨(R u16 (R u15 Z782 15) 16),Z1888,(R u127 Z2841 127),Z3915⟩,⟨(R Z1176 u95 95),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128),(R (R Z4124 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,(R u34 Z2122 34),Z3177⟩,⟨Z333,Z1404,Z2303,Z3553⟩,⟨Z594,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2646 u123 123),Z3774⟩,⟨Z917,(R Z1899 u97 97),(R u127 Z2850 127),Z3925⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1226 84),Z2170,(R Z3229 u128 128)⟩,⟨(R (R Z405 u80 80) u104 104),Z1447,Z2339,Z3596⟩,⟨(R u15 Z631 15),Z1766,(R u84 Z2693 84),Z3827⟩,⟨Z963,(R u98 Z1949 98),Z2932,Z3960⟩⟩,⟨⟨(R u65 Z221 65),Z1277,Z2211,Z3324⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3665⟩,⟨(R Z670 u79 79),Z1799,Z2745,Z3860⟩,⟨Z1037,(R Z2008 u104 104),Z2969,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1364 u31 31) u59 59),Z2253,Z3488⟩,⟨(R u15 Z531 15),Z1530,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨(R Z720 u80 80),Z1867,Z2781,Z3895⟩,⟨(R u18 Z1089 18),(R Z2089 u33 33),Z3087,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4137 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1190,(R u34 Z2134 34),(R Z3199 u61 61)⟩,⟨(R Z347 u79 79),(R Z1420 u20 20),Z2313,Z3572⟩,⟨Z606,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3789⟩,⟨Z937,(R Z1904 u97 97),Z2870,(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨Z176,Z1235,(R Z2191 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z424 1),Z1464,Z2362,Z3619⟩,⟨Z638,Z1777,Z2719,Z3833⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u40 Z1959 40),(R (R Z2938 u59 59) u61 61),Z4035⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1285 u81 81) u90 90),(R Z2220 u123 123),Z3333⟩,⟨(R (R Z509 u66 66) u90 90),Z1503,(R u63 (R u15 Z2402 15) 63),Z3684⟩,⟨Z681,(R u40 (R u34 Z1810 34) 40),(R Z2751 u125 125),Z3868⟩,⟨Z1063,(R u40 Z2017 40),(R Z2989 u50 50),Z4063⟩⟩,⟨⟨(R u15 Z309 15),Z1381,Z2265,Z3495⟩,⟨Z546,(R (R Z1548 u86 86) u90 90),(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨(R u16 (R u15 Z726 15) 16),(R Z1875 u33 33),(R (R Z2801 u86 86) u114 114),Z3903⟩,⟨Z1135,Z2096,(R Z3094 u59 59),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1208 u20 20),(R u98 Z2152 98),Z3221⟩,⟨Z353,(R u84 Z1428 84),Z2324,Z3578⟩,⟨Z615,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3803⟩,⟨(R u84 Z949 84),(R u34 Z1911 34),(R (R Z2906 u104 104) u128 128),Z3939⟩⟩,⟨⟨(R u84 Z187 84),Z1247,Z2197,(R u63 Z3269 63)⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),Z2374,Z3635⟩,⟨Z652,Z1781,(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨(R u84 (R u82 Z1010 82) 84),Z1996,Z2958,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2226,Z3341⟩,⟨(R u15 Z518 15),Z1508,(R (R Z2430 u79 79) u112 112),Z3696⟩,⟨Z706,(R u98 Z1829 98),Z2756,Z3877⟩,⟨(R (R Z1070 u81 81) u86 86),Z2064,Z2994,Z4069⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),(R Z2275 u112 112),Z3517⟩,⟨Z558,(R u16 Z1620 16),Z2630,Z3741⟩,⟨(R u16 (R u15 Z778 15) 16),Z1882,(R u127 Z2834 127),Z3912⟩,⟨(R (R Z1154 u31 31) u55 55),Z2106,Z3113,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R (R Z401 u80 80) u104 104),(R u84 Z1438 84),(R Z2328 u125 125),Z3591⟩,⟨(R u15 Z621 15),Z1754,(R u84 Z2682 84),Z3816⟩,⟨(R u84 Z953 84),(R u98 Z1936 98),(R (R Z2911 u104 104) u128 128),Z3951⟩⟩,⟨⟨(R u1 Z207 1),(R Z1259 u17 17),Z2203,Z3318⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3644⟩,⟨Z664,Z1792,Z2733,Z3848⟩,⟨Z1023,Z2003,(R (R Z2964 u123 123) u125 125),Z4049⟩⟩,⟨⟨Z277,Z1341,Z2243,Z3464⟩,⟨(R u15 Z525 15),Z1515,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3706⟩,⟨Z716,Z1852,Z2767,Z3883⟩,⟨(R u18 Z1077 18),Z2076,(R (R Z3016 u90 90) u114 114),Z4075⟩⟩,⟨⟨Z323,Z1397,(R Z2297 u61 61),Z3539⟩,⟨(R Z563 u79 79),(R Z1628 u31 31),(R Z2642 u123 123),Z3763⟩,⟨(R u16 (R u15 Z783 15) 16),Z1892,(R u127 Z2843 127),Z3916⟩,⟨(R Z1177 u95 95),(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1184,(R u34 Z2125 34),Z3194⟩,⟨Z336,Z1407,Z2307,Z3559⟩,⟨Z595,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2647,Z3784⟩,⟨Z934,(R Z1900 u97 97),(R u127 Z2852 127),Z3928⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,(R u84 Z1227 84),Z2172,(R u63 Z3235 63)⟩,⟨Z406,Z1452,(R Z2351 u48 48),Z3602⟩,⟨(R u15 Z632 15),(R Z1768 u33 33),(R Z2694 u114 114),Z3829⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z4019⟩⟩,⟨⟨(R u65 Z225 65),Z1280,Z2214,Z3325⟩,⟨Z486,Z1500,(R u63 (R u15 Z2398 15) 63),Z3670⟩,⟨Z671,(R u40 (R u34 Z1800 34) 40),(R Z2747 u125 125),Z3861⟩,⟨Z1038,(R Z2009 u104 104),Z2972,Z4059⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),Z2257,Z3489⟩,⟨Z532,Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨(R Z721 u80 80),Z1868,Z2782,Z3896⟩,⟨(R u18 Z1094 18),Z2091,Z3091,Z4104⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4138 u48 48) u112 112),Z88,Z88⟩,Z1191,(R u98 Z2145 98),(R Z3200 u61 61)⟩,⟨(R Z350 u79 79),(R u84 Z1425 84),Z2317,Z3574⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),Z2664,Z3799⟩,⟨(R (R Z940 u17 17) u20 20),Z1905,(R Z2881 u55 55),Z3934⟩⟩,⟨⟨(R u84 Z184 84),Z1236,(R Z2193 u59 59),(R u63 Z3265 63)⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2363,Z3620⟩,⟨Z643,Z1778,(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u40 Z1962 40),Z2946,Z4038⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1286 u81 81) u90 90),(R Z2221 u123 123),Z3335⟩,⟨(R (R Z510 u66 66) u90 90),Z1504,(R u127 Z2420 127),Z3686⟩,⟨Z702,(R u40 (R u34 Z1811 34) 40),(R Z2752 u125 125),Z3873⟩,⟨Z1064,(R u40 Z2021 40),(R Z2990 u50 50),Z4064⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),Z2269,Z3496⟩,⟨Z547,(R (R Z1552 u86 86) u90 90),(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨(R u16 (R u15 Z729 15) 16),(R Z1877 u33 33),(R (R Z2802 u86 86) u114 114),Z3906⟩,⟨Z1141,Z2097,(R Z3096 u59 59),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4154,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1213 84),(R u98 Z2154 98),Z3222⟩,⟨(R u40 (R u16 Z362 16) 40),(R u84 Z1429 84),(R Z2325 u125 125),Z3579⟩,⟨(R Z616 u80 80),Z1746,Z2679,Z3805⟩,⟨(R u84 Z950 84),(R u40 (R u34 Z1916 34) 40),(R Z2907 u128 128),Z3945⟩⟩,⟨⟨Z194,Z1248,Z2198,(R u63 Z3271 63)⟩,⟨(R u65 Z443 65),Z1478,Z2375,Z3639⟩,⟨Z653,Z1789,Z2729,Z3842⟩,⟨(R u84 (R u82 Z1011 82) 84),Z1997,(R (R Z2959 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2231,Z3385⟩,⟨(R u15 Z519 15),Z1509,Z2488,Z3697⟩,⟨Z707,(R u98 Z1839 98),Z2757,Z3880⟩,⟨(R (R Z1071 u81 81) u86 86),Z2065,Z2997,(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1393 u95 95) u123 123),Z2276,Z3524⟩,⟨(R Z559 u79 79),(R u16 Z1622 16),Z2632,Z3742⟩,⟨(R u16 (R u15 Z779 15) 16),Z1886,(R u127 Z2837 127),Z3913⟩,⟨(R (R Z1155 u31 31) u55 55),Z2109,Z3117,(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z402 u104 104),Z1439,Z2329,Z3593⟩,⟨(R u15 Z622 15),Z1763,Z2690,Z3817⟩,⟨Z960,(R u98 Z1937 98),Z2912,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),Z2205,Z3319⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3649⟩,⟨(R Z666 u79 79),(R Z1794 u97 97),Z2736,Z3849⟩,⟨Z1025,(R Z2005 u104 104),Z2965,Z4050⟩⟩,⟨⟨Z282,Z1343,(R Z2245 u48 48),Z3465⟩,⟨Z528,Z1525,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨Z717,Z1854,Z2768,Z3884⟩,⟨(R u18 Z1081 18),Z2077,(R (R Z3017 u90 90) u114 114),Z4076⟩⟩,⟨⟨Z329,Z1398,(R Z2299 u61 61),Z3540⟩,⟨(R Z564 u79 79),Z1643,Z2643,Z3765⟩,⟨(R u16 (R u15 Z785 15) 16),Z1893,(R u127 Z2846 127),Z3917⟩,⟨(R Z1179 u95 95),(R Z2115 u97 97),(R Z3121 u123 123),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4135 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1185,(R u34 Z2128 34),Z3195⟩,⟨Z342,Z1413,Z2309,Z3560⟩,⟨Z599,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2652,Z3786⟩,⟨Z935,(R Z1901 u97 97),Z2855,Z3929⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,Z1228,Z2174,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z420 1),Z1453,(R Z2355 u48 48),Z3613⟩,⟨(R u15 Z633 15),(R Z1769 u33 33),Z2700,Z3830⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z1955 u104 104),(R (R Z2934 u59 59) u61 61),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1282 u81 81) u90 90),(R Z2217 u123 123),Z3327⟩,⟨Z489,Z1501,(R u63 Z2399 63),Z3680⟩,⟨(R u16 Z674 16),(R u34 Z1801 34),(R Z2748 u125 125),Z3864⟩,⟨Z1039,Z2010,Z2977,Z4060⟩⟩,⟨⟨Z303,(R (R Z1367 u31 31) u59 59),Z2258,Z3491⟩,⟨Z541,Z1542,Z2594,Z3730⟩,⟨(R Z723 u80 80),Z1872,Z2787,Z3901⟩,⟨Z1129,Z2093,(R Z3092 u59 59),(R (R Z4105 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4139 u48 48) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R u98 Z2148 98),(R Z3201 u61 61)⟩,⟨(R Z351 u79 79),Z1426,Z2320,Z3575⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),(R (R Z2671 u20 20) u50 50),Z3800⟩,⟨(R (R Z941 u17 17) u20 20),(R u40 (R u34 Z1906 34) 40),Z2886,Z3936⟩⟩,⟨⟨Z185,Z1239,(R Z2195 u59 59),(R u63 Z3266 63)⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),Z2364,Z3632⟩,⟨Z650,Z1779,(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u84 (R u82 Z1008 82) 84),Z1971,Z2947,Z4039⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1290 18),(R Z2222 u123 123),Z3337⟩,⟨Z512,Z1506,(R u127 Z2422 127),Z3690⟩,⟨Z703,(R u98 Z1827 98),Z2753,Z3874⟩,⟨Z1065,(R (R u40 Z2033 40) u48 48),(R Z2991 u50 50),Z4067⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1390 u95 95) u123 123),(R Z2270 u112 112),Z3498⟩,⟨Z548,Z1606,(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨(R u15 Z735 15),Z1880,(R (R Z2804 u86 86) u114 114),Z3908⟩,⟨(R (R Z1151 u31 31) u55 55),Z2102,Z3111,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1214 84),(R u98 Z2157 98),Z3223⟩,⟨Z380,Z1430,(R Z2326 u125 125),Z3582⟩,⟨(R Z617 u80 80),Z1751,(R u84 Z2680 84),Z3806⟩,⟨(R u84 Z951 84),(R u40 (R u34 Z1917 34) 40),(R (R Z2909 u104 104) u128 128),Z3946⟩⟩,⟨⟨(R u1 Z205 1),Z1251,Z2200,(R u63 Z3273 63)⟩,⟨(R u65 Z446 65),Z1479,(R Z2376 u112 112),Z3641⟩,⟨Z654,Z1790,Z2730,Z3845⟩,⟨(R u84 (R u82 Z1012 82) 84),Z1999,(R (R Z2960 u123 123) u125 125),Z4046⟩⟩,⟨⟨Z244,(R u18 Z1306 18),Z2233,Z3445⟩,⟨Z522,Z1510,Z2499,Z3703⟩,⟨Z714,(R u98 Z1840 98),Z2761,Z3881⟩,⟨(R (R Z1072 u81 81) u86 86),Z2067,Z3003,Z4073⟩⟩,⟨⟨Z319,Z1394,Z2281,Z3536⟩,⟨(R Z560 u79 79),(R u16 Z1623 16),Z2636,Z3745⟩,⟨(R u16 (R u15 Z780 15) 16),Z1887,(R u127 Z2840 127),Z3914⟩,⟨Z1158,(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R (R Z403 u80 80) u104 104),(R u84 Z1440 84),Z2335,Z3594⟩,⟨Z628,Z1764,(R u84 Z2691 84),Z3823⟩,⟨Z961,(R u98 Z1938 98),Z2921,Z3956⟩⟩,⟨⟨(R u1 Z212 1),Z1273,Z2207,Z3321⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2382,Z3651⟩,⟨(R Z667 u79 79),(R Z1795 u97 97),Z2739,Z3854⟩,⟨Z1027,(R Z2006 u104 104),Z2966,Z4053⟩⟩,⟨⟨Z288,Z1349,(R Z2249 u48 48),Z3467⟩,⟨(R u15 Z529 15),Z1526,Z2525,Z3721⟩,⟨(R Z718 u80 80),Z1860,(R Z2776 u50 50),Z3885⟩,⟨(R u18 Z1083 18),Z2080,Z3071,Z4077⟩⟩,⟨⟨Z330,Z1400,(R Z2300 u61 61),Z3543⟩,⟨Z565,(R (R Z1653 u80 80) u95 95),(R Z2644 u123 123),Z3771⟩,⟨(R (R u16 Z803 16) u48 48),Z1894,(R u127 Z2847 127),Z3918⟩,⟨(R Z1180 u95 95),(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128),Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
