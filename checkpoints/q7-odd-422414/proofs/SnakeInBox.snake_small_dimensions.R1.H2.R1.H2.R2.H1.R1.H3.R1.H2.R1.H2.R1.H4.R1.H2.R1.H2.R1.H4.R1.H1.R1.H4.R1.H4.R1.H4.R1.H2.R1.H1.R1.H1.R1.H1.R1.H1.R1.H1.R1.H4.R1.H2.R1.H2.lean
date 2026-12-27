import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2573160 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138555109113976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878470707) (lf 1794139) (lf 3522863)) (node (lf 96216999387275) (lf 1548445) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 7969822186296669536392) (lf 58829979607051) (lf 68727060930637) (lf 95667980976156)) (node (lf 126455515504774) (lf 118211795902611) (lf 138554908754132) (lf 786499))) (node (node (lf 13355786375) (lf 1499191) (lf 999920078253867210) (lf 3506491)) (node (lf 96766755192972) (lf 1728707) (lf 1612345298024710182) (lf 3449251)) (node (lf 102814874558603) (lf 6241755211) (lf 16175194287) (lf 12214255651)) (node (lf 12550758539) (lf 14295916693) (lf 2072701) (lf 128656685744206))) (node (node (lf 2885804043) (lf 66524279136281) (lf 68725718491165) (lf 3490127)) (node (lf 116558434312338) (lf 47834057990151) (lf 66527500754985) (lf 9663963152)) (node (lf 221207) (lf 113813078204559) (lf 132507124957360) (lf 102266795671606)) (node (lf 1062952877965000844) (lf 122610110881943) (lf 8658067577) (lf 126458467762266))) (node (node (lf 112710479093899) (lf 103366643826858) (lf 6376087639) (lf 3162467)) (node (lf 118207768879239) (lf 598087) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 417827) (lf 7583948817) (lf 2007157) (lf 113262180548666)) (node (lf 62125695688745) (lf 53332287348761) (lf 3514795) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 133603213631667) (lf 12765570287955625000986) (lf 3359031)) (node (lf 113811198697611) (lf 12617973936) (lf 133056343859394) (lf 3482023)) (node (lf 3959660571) (lf 113813212455051) (lf 132507057873101) (lf 13087506460)) (node (lf 3825541159) (lf 133605092909203) (lf 13872528070710125199448) (lf 15704342595))) (node (node (lf 11208417415) (lf 1396146674501828630) (lf 999919527894007962) (lf 3309885)) (node (lf 5570224147) (lf 1646787) (lf 128108608413863) (lf 3391869)) (node (lf 120409073868939) (lf 14832738507) (lf 16040911055) (lf 786467)) (node (lf 129205167055019) (lf 16443416725) (lf 14020102025498287898684) (lf 138552290541646))) (node (node (lf 9597722763) (lf 136901614297241) (lf 121510733389981) (lf 3342675)) (node (lf 47830433718291) (lf 118211393167559) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 1288081172219478030) (lf 1071978770998051014) (lf 1666395641519816786) (lf 117659958689846)) (node (lf 25841409253391) (lf 118211661586583) (lf 8658034785) (lf 136354072559706))) (node (node (lf 13758603405) (lf 1548349) (lf 778319) (lf 3424615)) (node (lf 963870386017198226) (lf 15638012103) (lf 131407546245323) (lf 10201096216)) (node (lf 30239724216359) (lf 1728595) (lf 68727329415221) (lf 12483076154)) (node (lf 11879702673) (lf 66526426865689) (lf 3440927) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 133053122240658) (lf 122610379350219) (lf 3506487)) (node (lf 927837190414786698) (lf 1507504) (lf 893029) (lf 3424627)) (node (lf 50031738724379) (lf 129206509461643) (lf 15906726093) (lf 10469769244)) (node (lf 7046897705) (lf 8929206032956583854226) (lf 136905641238745) (lf 16643981379))) (node (node (lf 84122371432583) (lf 101717107859607) (lf 68725987057755) (lf 3293509)) (node (lf 10403111059) (lf 1745097) (lf 1071984270166999206) (lf 3383707)) (node (lf 1286173) (lf 14832738445) (lf 70926084186217) (lf 16643981347)) (node (lf 1400973) (lf 12617996333166656897094) (lf 139104597410012) (lf 126458199326806))) (node (node (lf 11476787339) (lf 33539064487979) (lf 1135028616763703500) (lf 3539287)) (node (lf 47832447000599) (lf 127008023109831) (lf 136904835915977) (lf 119856431841296)) (node (lf 204817) (lf 1071978770998018190) (lf 134706483716307) (lf 126456051843126)) (node (lf 1360112928808026126) (lf 999917878962176150) (lf 3195139) (lf 15704342624))) (node (node (lf 43433863553039) (lf 68723570810909) (lf 122610177982670) (lf 3309929)) (node (lf 5972893719) (lf 15638012041) (lf 1071986469458690218) (lf 10201333784)) (node (lf 56628540203047) (lf 63228026216531) (lf 112434676543674628493180980) (lf 133053390143546)) (node (lf 1450129) (lf 136903762043093) (lf 3178789) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 7852171315) (lf 121510733373595) (lf 3309881)) (node (lf 139279) (lf 680003) (lf 56631493189671) (lf 3342709)) (node (lf 6107389979) (lf 8634058123378647646346) (lf 16980484301) (lf 131951865233436)) (node (lf 58827026554891) (lf 7852499029) (lf 136905574121656) (lf 119860592590926))) (node (node (lf 109961364447366) (lf 100617260679318) (lf 68725718605853) (lf 3342663)) (node (lf 14161240211) (lf 47834058006599) (lf 66528037642343) (lf 3506559)) (node (lf 990895282651873428) (lf 5302214671) (lf 13577380161132188991536) (lf 117659421818926)) (node (lf 1941681) (lf 122610110882003) (lf 1056863) (lf 136353804124246))) (node (node (lf 13624500363) (lf 1414163272303001642) (lf 1135028616360984732) (lf 3490139)) (node (lf 3691175943) (lf 7896134315035445444742) (lf 136355080093896) (lf 128652524994576)) (node (lf 6509764625) (lf 6510207049) (lf 134156727894194) (lf 136351656640566)) (node (lf 1071953480082866318) (lf 1777753) (lf 3326211) (lf 16912449632))) (node (node (lf 3154239495) (lf 16980091067) (lf 794713) (lf 3457387)) (node (lf 101715094446217) (lf 58829174317131) (lf 1071985919098699946) (lf 133051108442136)) (node (lf 127005338427527) (lf 102157552558725185994768402) (lf 139104664576213) (lf 13826023502)) (node (lf 32439284441139) (lf 136903762043033) (lf 3359023) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 51133398278219) (lf 3178801)) (node (lf 113809185431691) (lf 2072765) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 972878684850667656) (lf 99739700883462732043010058) (lf 13429788191944845590604) (lf 100066027552796)) (node (lf 126456052375686) (lf 133605361361107) (lf 138555110105300) (lf 1597536))) (node (node (lf 10134610055) (lf 31339772796967) (lf 999920078253867162) (lf 3522875)) (node (lf 96766755192968) (lf 1859779) (lf 131407277777123) (lf 3187075)) (node (lf 120407060603019) (lf 7315497035) (lf 16040943847) (lf 12482723875)) (node (lf 15772115115) (lf 14832836821) (lf 14020102025498824900700) (lf 131955220676686))) (node (node (lf 5033287691) (lf 11511308765289616048152) (lf 139103053766869) (lf 3162451)) (node (lf 116558702747794) (lf 56630151012359) (lf 57731273269289) (lf 95667175669776)) (node (lf 221199) (lf 122609439694991) (lf 132506990739632) (lf 12214362166)) (node (lf 1433647) (lf 119311441649815) (lf 8658067569) (lf 128657491050586))) (node (node (lf 13758472331) (lf 103366643826842) (lf 6376087631) (lf 3309923)) (node (lf 118209782145171) (lf 7047028807) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 811043) (lf 7584096333) (lf 68727597867123) (lf 117660227125306)) (node (lf 62125695688721) (lf 66526426882121) (lf 3547567) (lf 16912449637)))) (node (node (node (lf 1597579) (lf 133603213598867) (lf 12765570287955624935450) (lf 3408183)) (node (lf 113811198697607) (lf 12617973936) (lf 133056612294850) (lf 3539313)) (node (lf 6107144219) (lf 129207314784459) (lf 16175177963) (lf 113260167282716)) (node (lf 7046766631) (lf 133605361344659) (lf 13872528070710125199416) (lf 15705071722))) (node (node (lf 13355901063) (lf 1396146674501730326) (lf 1810525) (lf 3350935)) (node (lf 3422773267) (lf 1679555) (lf 131407143526567) (lf 3416479)) (node (lf 837755303000948874) (lf 15906480331) (lf 16040911023) (lf 15435874339)) (node (lf 129205167022219) (lf 1761367) (lf 139104664527069) (lf 119861129461846))) (node (node (lf 10403029131) (lf 16711622809) (lf 139103053766813) (lf 3424599)) (node (lf 3691192343) (lf 127007486189767) (lf 108807751488355205353373736) (lf 13087408144)) (node (lf 237593) (lf 999912930287337614) (lf 1666395641519816754) (lf 119858981978166)) (node (lf 1360113478899417126) (lf 122609976533143) (lf 8657969249) (lf 138553095848026))) (node (node (lf 1171471) (lf 33539064504349) (lf 14967070935) (lf 3457383)) (node (lf 963870386017198214) (lf 13490512009) (lf 131407411962027) (lf 113259898847256)) (node (lf 56628003282983) (lf 50033618231379) (lf 68727597867093) (lf 126456320278586)) (node (lf 16174686383) (lf 66526963769417) (lf 3490079) (lf 136354877866086)))) (node (node (node (lf 1543626759) (lf 133053390676114) (lf 122610379350171) (lf 3522871)) (node (lf 927837190414786694) (lf 12617973936) (lf 958565) (lf 3473779)) (node (lf 3959644179) (lf 129207314768011) (lf 139104396091597) (lf 10469810204)) (node (lf 1400875) (lf 8929206034056095482002) (lf 136905641238713) (lf 16644595832))) (node (node (lf 110511187370119) (lf 101167352135846) (lf 53332555816989) (lf 3342661)) (node (lf 12013723795) (lf 1745101) (lf 1071984270166769830) (lf 3408255)) (node (lf 121508719730843) (lf 1062970472097464460) (lf 7584194665) (lf 16912449571)) (node (lf 1941675) (lf 12617996333166656897046) (lf 139104597409980) (lf 128657222615126))) (node (node (lf 13624270987) (lf 33539064487963) (lf 995415378645057692) (lf 3359067)) (node (lf 3691175955) (lf 118211393151111) (lf 136905372803273) (lf 9664462864)) (node (lf 794649) (lf 8781650092016033906830) (lf 134706483716275) (lf 128655075131446)) (node (lf 97318524477583) (lf 972895731106496662) (lf 3227907) (lf 16107044960))) (node (node (lf 3154239499) (lf 1423205656064065564) (lf 6510321753) (lf 3342697)) (node (lf 5973155865) (lf 1044953874296258696) (lf 8781713157805590528170) (lf 126454038577176)) (node (lf 56628003266567) (lf 50033618214931) (lf 112434676557187076642734132) (lf 136351925076026)) (node (lf 1974449) (lf 119311441764505) (lf 3260709) (lf 136355146301546)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 122610245066955) (lf 3359035)) (node (lf 401425) (lf 811075) (lf 1612345848116297798) (lf 3252619)) (node (lf 50031738707979) (lf 8634058124478159274122) (lf 16175194347) (lf 133051376877596)) (node (lf 12550791339) (lf 14564368595) (lf 136905573990584) (lf 13825212494))) (node (node (lf 109961364504713) (lf 1515577) (lf 68725987057749) (lf 3244363)) (node (lf 14161436819) (lf 56630151028807) (lf 62129454243913) (lf 3539327)) (node (lf 990895282651873420) (lf 43435743043599) (lf 132507124990184) (lf 11677728814)) (node (lf 1548429) (lf 119311441748167) (lf 25636634718) (lf 138552827412566))) (node (node (lf 7453250302387237781643) (lf 1414163272303001626) (lf 1826911) (lf 3539291)) (node (lf 5838659591) (lf 8486430125394151096454) (lf 136355549880520) (lf 131951059927056)) (node (lf 1297089471120080912) (lf 7583948873) (lf 134156727763122) (lf 138550679928886)) (node (lf 1071953480082833550) (lf 53332287348821) (lf 3350935) (lf 15435874405))) (node (node (lf 5301723143) (lf 12685107357) (lf 1859683) (lf 3539307)) (node (lf 119309428007061) (lf 58829979639883) (lf 1941613) (lf 136349643374616)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 139104933028053) (lf 14362001475)) (node (lf 63225610018867) (lf 136903762026649) (lf 3408175) (lf 138554572243056))))) (node (node (node (node (lf 1204359) (lf 63225878437907) (lf 50033349713947) (lf 3211569)) (node (lf 113809185431687) (lf 16980091037) (lf 133606435250403) (lf 3441009)) (node (lf 972878684850651272) (lf 120410416455883) (lf 13429788193594314358860) (lf 102265050841116)) (node (lf 1035927981531652230) (lf 133605361377491) (lf 2039929) (lf 15435874371))) (node (node (lf 11208351879) (lf 30239992635415) (lf 999920078253801626) (lf 3178813)) (node (lf 96766755176584) (lf 630857) (lf 128108608643271) (lf 3219847)) (node (lf 120409073885339) (lf 761933) (lf 16040943823) (lf 13825064995)) (node (lf 15771984011) (lf 16443449557) (lf 14020102025498824900668) (lf 133054732320846))) (node (node (lf 2885902347) (lf 12416639129) (lf 121510733455517) (lf 3277139)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 66528037642313) (lf 100065222246416)) (node (lf 188431) (lf 131405532717199) (lf 1990771) (lf 13087719478)) (node (lf 26941189349415) (lf 122609976631495) (lf 8658067553) (lf 131956025983066))) (node (node (lf 10537279629) (lf 103366643761306) (lf 778331) (lf 3342691)) (node (lf 118209782145159) (lf 860233) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 1315106070263562274) (lf 7584096329) (lf 66528306159701) (lf 119859250413626)) (node (lf 1369155862660448272) (lf 66526426882073) (lf 3383707) (lf 128658296356966)))) (node (node (node (lf 1597587) (lf 102266796662930) (lf 12765570287405265141786) (lf 3424567)) (node (lf 783705509597364358) (lf 1540280) (lf 827491) (lf 3359091)) (node (lf 32437539397651) (lf 129207314800843) (lf 139104127639757) (lf 117658213859356)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 13872528070710125068344) (lf 16107044931))) (node (node (lf 13356032135) (lf 1396146124410372118) (lf 53332555817045) (lf 3547567)) (node (lf 5570256915) (lf 1745091) (lf 127008828350631) (lf 3473789)) (node (lf 981870491076804746) (lf 13758980237) (lf 16040714415) (lf 15704342563)) (node (lf 1450155) (lf 48934106587207) (lf 139104664395965) (lf 14362083414))) (node (node (lf 13624254603) (lf 136351858475160) (lf 139103053717661) (lf 3473751)) (node (lf 5838675991) (lf 127008023060679) (lf 136905372803303) (lf 113259361976336)) (node (lf 237585) (lf 1071970524325265550) (lf 1666395641519685682) (lf 12214599734)) (node (lf 1360113478899417102) (lf 999917878962176198) (lf 3162371) (lf 827488))) (node (node (lf 3154255887) (lf 68723570860085) (lf 14967070927) (lf 3539303)) (node (lf 963870385950048390) (lf 15638143177) (lf 129207851638955) (lf 117657945423896)) (node (lf 56628540153895) (lf 63227757764691) (lf 68727597867061) (lf 128655343566906)) (node (lf 11879702673) (lf 66526963769369) (lf 3522847) (lf 138553901154406)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 121510733439179) (lf 3178809)) (node (lf 927837190347636870) (lf 581699) (lf 1892455) (lf 3506547)) (node (lf 6107127827) (lf 8043708269824413548682) (lf 16980517101) (lf 126454307012636)) (node (lf 32438747488267) (lf 5973385299) (lf 136905641107641) (lf 16913031292))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 68725718605909) (lf 3162439)) (node (lf 14161207443) (lf 116561924391106) (lf 1071983720075411622) (lf 3441023)) (node (lf 846763051944411276) (lf 1695823) (lf 62129722695729) (lf 11677491246)) (node (lf 1548465) (lf 12617996333166656798742) (lf 139104597278908) (lf 131955757547606))) (node (node (lf 11476885643) (lf 33539064422427) (lf 1135028616763703452) (lf 3391835)) (node (lf 5838659603) (lf 127007486173319) (lf 136355549880550) (lf 9664503824)) (node (lf 794641) (lf 6510207053) (lf 134706483585203) (lf 131953610063926)) (node (lf 96218744414351) (lf 999917878962077846) (lf 3260675) (lf 16241279072))) (node (node (lf 5301723147) (lf 1548475) (lf 6510321753) (lf 3391851)) (node (lf 101715094462613) (lf 1663051) (lf 1071986469458493610) (lf 128653061865496)) (node (lf 56628540137479) (lf 63227757748243) (lf 139104933028083) (lf 138550948364346)) (node (lf 16174686353) (lf 136903762043081) (lf 3309861) (lf 138554169589866)))) (node (node (node (lf 10134560903) (lf 7852204085) (lf 122610245066907) (lf 3391803)) (node (lf 79724123619464) (lf 1630403) (lf 1612345848116297766) (lf 3375481)) (node (lf 102814874558611) (lf 1679437) (lf 16175194343) (lf 136349911810076)) (node (lf 11745452171) (lf 14832804051) (lf 1121530463204868280) (lf 13825253454))) (node (node (lf 1138699) (lf 66524279136309) (lf 68725987057741) (lf 3342667)) (node (lf 86321931657363) (lf 56630687899719) (lf 62129454243881) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 12322848423038629232654) (lf 1085498367919587504) (lf 131953073193006)) (node (lf 1941693) (lf 119311441748119) (lf 1958111) (lf 14630518874))) (node (node (lf 86321394720907) (lf 1414163272302936090) (lf 6510338139) (lf 3318163)) (node (lf 5838921751) (lf 8486466154191170060422) (lf 1925227) (lf 133050571571216)) (node (lf 319523) (lf 7584096335) (lf 1099011914909499570) (lf 12482797626)) (node (lf 1071952929991475342) (lf 66526426882133) (lf 3449251) (lf 15704342629))) (node (node (lf 43433863536647) (lf 16980091067) (lf 63229100089443) (lf 3178861)) (node (lf 828746454143238280) (lf 50033081278475) (lf 68727060930667) (lf 138548666662936)) (node (lf 100067236438150) (lf 120410953392339) (lf 138555110105330) (lf 14362894422)) (node (lf 63225878454323) (lf 136903761928345) (lf 3440943) (lf 136355683172466))))) (node (node (node (node (lf 1597575) (lf 92487031301390908245950482) (lf 12765570287955625001034) (lf 3162419)) (node (lf 113811198713999) (lf 12685090993) (lf 128658297348290) (lf 3457393)) (node (lf 1269787) (lf 129206509478091) (lf 139104396091627) (lf 10469531676)) (node (lf 3288670247) (lf 120410953375891) (lf 66528306077753) (lf 15436636262))) (node (node (lf 13355835527) (lf 1396146674501828646) (lf 990912328639266970) (lf 3277117)) (node (lf 1812127763) (lf 11953940565911115726914) (lf 128108608643239) (lf 3375485)) (node (lf 120409073868947) (lf 7315628109) (lf 16040943791) (lf 14362001443)) (node (lf 102816082649227) (lf 16443482325) (lf 14020102025498824769596) (lf 136353267253326))) (node (node (lf 5033385995) (lf 16711622839) (lf 139103053766861) (lf 3293523)) (node (lf 30238247673875) (lf 98531217785703672605851654) (lf 66528037642281) (lf 102264245534736)) (node (lf 1812127759) (lf 131405532684431) (lf 64329148424243) (lf 113261912113206)) (node (lf 26941189349391) (lf 122609976631447) (lf 8658034801) (lf 133055537627226))) (node (node (lf 13758505101) (lf 102816283967642) (lf 778327) (lf 3408231)) (node (lf 819738705199775878) (lf 14564270279) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 1368103) (lf 7584096273) (lf 66528306159669) (lf 12483035194)) (node (lf 1450159) (lf 66526963769429) (lf 3408159) (lf 131956831289446)))) (node (node (node (lf 106662426919046) (lf 133053390700723) (lf 122610379350227) (lf 3473719)) (node (lf 927820697673220230) (lf 1540272) (lf 860261) (lf 3391859)) (node (lf 32437539397643) (lf 120410416439435) (lf 16980484331) (lf 119857237147676)) (node (lf 7046832169) (lf 8929188018558074372242) (lf 13872528070709319761976) (lf 16107724912))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 53332555817037) (lf 3178821)) (node (lf 12013707411) (lf 1679561) (lf 1071984270166999238) (lf 3359103)) (node (lf 981886983751221386) (lf 15906611405) (lf 1974385) (lf 16107044899)) (node (lf 1548459) (lf 48934106587159) (lf 139104127525053) (lf 14362124374))) (node (node (lf 10403045515) (lf 1531963) (lf 139103053652125) (lf 3490135)) (node (lf 47830433718279) (lf 118210990497927) (lf 132506789404873) (lf 117657408552976)) (node (lf 794653) (lf 1071978770998050958) (lf 1666395090623021106) (lf 12214640694)) (node (lf 1360113478899384334) (lf 8191327264458147414166) (lf 3187075) (lf 15435874400))) (node (node (lf 5301739535) (lf 68723570860061) (lf 14967038159) (lf 3178857)) (node (lf 1253401) (lf 14564270217) (lf 1071986469458690250) (lf 119856968712216)) (node (lf 30239724199943) (lf 63228026200147) (lf 112434528969722038816768052) (lf 131953878499386)) (node (lf 16174686383) (lf 66526426767385) (lf 3277089) (lf 131957099724906)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 121510733439131) (lf 3277113)) (node (lf 1187857) (lf 614467) (lf 57731273482279) (lf 3309941)) (node (lf 3959644171) (lf 8634004080183119200394) (lf 16175177933) (lf 128653330300956)) (node (lf 58827831894059) (lf 7852433491) (lf 136905574121688) (lf 117661569302606))) (node (node (lf 109960827576454) (lf 101167352037526) (lf 68725718605901) (lf 3211591)) (node (lf 12013756563) (lf 1630279) (lf 1908841) (lf 3473791)) (node (lf 990878240020267148) (lf 5302214727) (lf 8657969261) (lf 113261375242286)) (node (lf 1450125) (lf 12617996332616565440534) (lf 139104060407996) (lf 133055269191766))) (node (node (lf 13624369291) (lf 32439015923739) (lf 1135028616763637916) (lf 3473755)) (node (lf 47832446984211) (lf 127008023044231) (lf 131957033582792) (lf 126453501706256)) (node (lf 6509797401) (lf 7583948877) (lf 134156727894226) (lf 133053121708086)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 3293443) (lf 16643981408))) (node (node (lf 43433863536651) (lf 12685107357) (lf 794717) (lf 3441003)) (node (lf 119307280507029) (lf 50033081294923) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 127005875364007) (lf 63228026183699) (lf 136905641320661) (lf 13825065027)) (node (lf 1466419) (lf 119311441666201) (lf 3326245) (lf 133057014022256)))) (node (node (node (lf 11208302727) (lf 7852236853) (lf 120410684874907) (lf 3473723)) (node (lf 792713258540826760) (lf 1663171) (lf 1612345848116068390) (lf 3424633)) (node (lf 120407060603027) (lf 630859) (lf 16175194319) (lf 138548935098396)) (node (lf 15772016811) (lf 16443416787) (lf 136904768684216) (lf 126457662455886))) (node (node (lf 1812062219) (lf 66524279136297) (lf 68725987057693) (lf 3457359)) (node (lf 117108525703317) (lf 56630687948871) (lf 66527500755017) (lf 85771570872336)) (node (lf 990895282651824268) (lf 131405532717255) (lf 132507124990128) (lf 136351119769646)) (node (lf 1941645) (lf 122610110881991) (lf 1949918) (lf 14630559834))) (node (node (lf 9731940491) (lf 1414162721943142426) (lf 794719) (lf 3514795)) (node (lf 118207768879251) (lf 1646665) (lf 59930564976683) (lf 136349106503696)) (node (lf 352291) (lf 6510206993) (lf 133605831098546) (lf 13087752250)) (node (lf 1450033) (lf 66526963769431) (lf 3482023) (lf 16107044965))) (node (node (lf 5301985295) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 972861642219094152) (lf 58829174300683) (lf 68726792478797) (lf 10469269532)) (node (lf 126456052433063) (lf 133605092925651) (lf 136355885498580) (lf 14631329882)) (node (lf 32439284424723) (lf 1117012018828214424) (lf 3457327) (lf 138554706460786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200e36981e30e75 0x1e9a281c4910a05 0xa6c24d480586ba 0x58c24e4807852a) (w 0x1b40e6480982ba 0x17f635085fc9017 0x1441a7480d8cd2 0x1f3c25c87d6901f)) (q (w 0x204e1f686f29023 0x1fe43e983ed0ded 0x1fac40987ce902b 0x205e350869e9027) (w 0x1a1634f86a10d09 0x1d9a34fc02306a1 0x121425748198232 0x20761fb82b49037))) (q (q (w 0x16222fcc6b10bf1 0x4643b5481f8972 0x1abc2dd48218f82 0x1ac434e45e58bca) (w 0x209635886ae9047 0x1b5a30dc6b10c35 0x17d2413c7e706ce 0xa9c0b286310cba)) (q (w 0x19ae2ef866a9053 0x209434e482b8942 0x207c416c5bb104b 0x18264118608903f) (w 0xd22411c30d0841 0x1ac4341482f85a2 0x14c1a846af8d5e 0x20ce19982b49063)))) (q (q (q (w 0xd3a41ac3090569 0x178c2f64307860e 0x20de0d481dc8bdb 0x1a0a41cc1710395) (w 0x82413045f98bf2 0x1f1421987189077 0x20fe35c85ba907b 0xf52420c5eb0bc2)) (q (w 0x13c212484381c2 0x117c23287bc908b 0x21260cb81cc908f 0x212e36782d10dad) (w 0x181a426c20b001d 0x59410385f10d46 0x15b413685a4840f 0x131c29c46078b82))) (q (q (w 0x1a1429c484f83c2 0x170427e84b90b1e 0x2146283853a8d0b 0x167a429c2850275) (w 0x15d42ad485587f2 0xa1413b877490af 0x18fe344863e90b3 0x190242dc2570459)) (q (w 0x177430646418cbe 0x47c091800e8bbb 0x194e358865290bb 0x1872310c5e10c41) (w 0x21862f3885f8d56 0x1d92310c6210cb1 0x3a42ec75f10ba 0x49408e81210efe))))) (q (q (q (q (w 0x194c353477f90ba 0x21763c1800e8ca7 0xa42431c75f001d 0x219e1468865836a) (w 0xa3a35ac6b50b75 0xa0c2db88698372 0x111c182842490d7 0x20761f9881c90db)) (q (w 0x8aa437c5df0bfd 0x3409548718476 0xa8421048738016 0x18241154875853e) (w 0x21e60fb825a90ef 0x192a308c5e10c21 0x17742f4464b8d42 0x1d163a2800e8bd3))) (q (q (w 0x16ec2ff86890d6d 0x180243dc1cf0bff 0x79c14746018bc6 0xad243fc28310fb) (w 0xf7c3ac4881888e 0x1aa2441c74d0e92 0x17842f548858d56 0x17ae13a87408bc3)) (q (w 0xa3a443c62f054d 0x176c2fb48898506 0x13c0ee45db82ca 0x222e2ba859a8bef) (w 0x9d414581ad04c1 0x223e13c8262911b 0x224614e82a107ad 0x16fa449c1a909e9)))) (q (q (q (w 0x217c30548958a5a 0x22662ba8558912f 0x195244dc48509e1 0x13343fd489d8d56) (w 0x15d42cb489f8fda 0x17142e087d69143 0x171c2e587d69147 0x1d342e48758914b)) (q (w 0x1f6443f873a914f 0x17f62fe860c9153 0xa0c306c1f3051d 0xb7614e82dc9157) (w 0x22b623384650f55 0x127a457c30f0841 0x17dc13248b18972 0x3a2fbc5bd034e))) (q (q (w 0x117c3d647798ef2 0x117c3e748b388ce 0x22de23e87d0916b 0x1ef245cc45f0faa) (w 0x1faa45dc7110216 0xf4245ec7cf0b92 0x1c521c0c3f30702 0x1ae21f9c76b0212)) (q (w 0x17243fc46b98cbe 0x1502452c8a50fa6 0x177c34348bf85da 0x1f6421c87bc8bbf) (w 0x6f427a46878e22 0xb541a848c1835e 0x9bc0cb825c9187 0x17e62fc8538918b)))))) (q (q (q (q (q (w 0x1a32348c6a10d21 0x13ec29f468d8d62 0x231e27d853c8d63 0x1f02464c37d079d) (w 0x982465c74b02e2 0x1a742c748cd83ee 0x23461b387b4919f 0x742469c02b06a1)) (q (w 0x1a8c2e645fd8bfa 0x59400085f111ab 0x162a46cc19911af 0x117c3e848db896e) (w 0x237e1f6858c91bb 0x742470c6ab0d1d 0x13ec29d48e3832e 0x173c2e6800091cb))) (q (q (w 0x173e2b085a48b9b 0x1874473c6ab0bf5 0x11661ce84588c3b 0x23a63b981970e7d) (w 0x169a2f1c5e30c45 0x90446f46238ac6 0x23ae0b884a091bf 0x168a30dc61b0d4d)) (q (w 0x15c27c48ed887e 0xc341a9405580aa 0x11a6234879a91df 0x1e8a478c3670d99) (w 0x12e446748f386ce 0x23d625c858e919f 0x11a247bc50709e1 0x211c186846988be)))) (q (q (q (w 0x23ee2b085b091f3 0x89a47ec2690b69 0xd9c37b4897912e 0x240622f86f091ff) (w 0x1d32468c8d10d9d 0x110c440490388be 0x732440c4210887 0x16e439d88030bf2)) (q (w 0x241622f885c8bf3 0xf3a483c2c90691 0xf3e006881d01be 0x59432186a30be1) (w 0x1a3e473868e8c87 0x239e2a484fb11f5 0x1b4a47dc45f0e75 0x12e43f7490980da))) (q (q (w 0x243634486789217 0x6d40ec490f8c3e 0x80412d4911835e 0x24560cb84e49227) (w 0x245e272890f04b9 0x182c33ac6ab0ce9 0x97448784e29233 0x246e1cf838e921f)) (q (w 0x96248ec4fb0b6d 0x5c4113491f8bc6 0x248e1d385b69243 0x249614f82a10851) (w 0x23d2493c2790b69 0x13f42d448f58b72 0x14b429481849253 0x24ae1c28428830b))))) (q (q (q (q (w 0xd3a334c6a10cd1 0xb441a946a18a5a 0x14a4417492d8a52 0x24be1d182b4905f) (w 0x24c6012802d0695 0x16fa499c4d90a75 0xb4c1eb49358a3e 0x24e60fb8238926f)) (q (w 0x163249dc5810b2d 0x7dc133493d87ca 0x239e47384e0927f 0xd2a4a0c4d70b2d) (w 0x147c1a449438046 0x251e0ef8290928b 0xa9c00088d50c5d 0x14ac293848691ab))) (q (q (w 0x7e40ff88d69293 0x25362d685829297 0x243a4a7c24d0519 0x82411c4951832e) (w 0x255625b859892a7 0x9924abc20904cd 0xe942d8495984ea 0x1154159845692b7)) (q (w 0x115e40e884288ab 0x108c421c3a70aad 0xc341a4495d8706 0x226a4b0c52512bf) (w 0xca4211489b8a46 0x8242af49638852 0x179e35585e692cb 0x20962dd88250b19)))) (q (q (q (w 0x227435949678ac6 0x25ae2dd840712d3 0x25b622e85c50862 0x25be17b82fd11a9) (w 0xc5a4b8c4850aad 0x25ce211842100ae 0x153a4bac1bd0b61 0x13824bbc4e704ae)) (q (w 0x13342a0497989fa 0x179e2f3865492f7 0x19561b9836b11a9 0x25f617d810b0815) (w 0x25fe2a081b90a75 0x19e633c86890cad 0x1a2617d84e7080e 0x26060bc819d001d))) (q (q (w 0x22fc29e85170569 0x1af40a686e28a2f 0x28400d8038917f 0x10c42054983814a) (w 0x261e28684ee930b 0x193a4c4c2090ab1 0x262e11486118c22 0xd324c6c2850519)) (q (w 0x1acc2dd434d8b7a 0x1aa635486ab0d67 0x1aae2dd86b90c9d 0x1aa42d146b9876a) (w 0x264613b828c931f 0x1ae2319c633054d 0x14942df46b981ba 0x2656041834e9327))))))) (q (q (q (q (q (q (w 0x1aea327c65f0c9d 0x16ec12f89978bc6 0x184e31686129333 0x18b62dd82290d76) (w 0x266e1e6802b07a1 0xa424cec26f04b5 0x184c116499f8476 0x266c16d83cc9343)) (q (w 0x8d401481809347 0x1adc2dd49a58466 0x269e416858e8d6f 0x18ba357c6af0b75) (w 0x18be15386610d46 0x16fa4d4c4b90935 0x25d42da49ab8a46 0x26b606e822892eb))) (q (q (w 0x12bc258802d05b1 0x26c616a84b4935f 0x165a4d9c4db095d 0x15d42d849b5899a) (w 0x16562ca8234936f 0x102a4dcc11904bd 0x18c415349bb8232 0x18c623d8556854f)) (q (w 0x16fa4dec5830aad 0x6b429f49bf8a36 0x166a4e1c4f51383 0x197c32c49c587f6) (w 0x197e4cb85ba8cb3 0xc52499c51b1265 0x265e27884ef00b2 0xa424e3c65f04b5)))) (q (q (q (w 0x9a414549c983e2 0x16ec4b484089397 0xf324e6c11112d3 0x91c2cd49cf85a2) (w 0x1226151848893a3 0xe32061c0af0185 0xa7416c438d8542 0xe46150839085b3)) (q (w 0xe3a18ac29f0629 0xa841c9438f8542 0xb6e14e82da8727 0xc5a18cc29f0631) (w 0xa7c18d4317853e 0x21b6236886c8637 0x20ba495c46b1255 0xa8448d482f88de))) (q (q (w 0x25361d3894c9237 0x15c2264c48f0991 0xa5c18145718926 0x132e24784ca8607) (w 0x15ba2b9c4930ae5 0x1244282456f8926 0xdee14c837a8a0b 0xb1a1bcc29906f1)) (q (w 0xa5416242c7852a 0x12060b18480858b 0x120a23fc16308fd 0x9142f5448382c6) (w 0xe0606f83808bd7 0x24da457c46d115d 0x172446f493788de 0x261622e898491bf))))) (q (q (q (q (w 0x213a411c46d1045 0x584103484f8b8e 0x23660af88d8840f 0x19524b7c29712dd) (w 0x175c00046558532 0x17662ec80008baf 0x22e8c5d10001 0x175400045d38ba6)) (q (w 0x17562f881648003 0x5922f8c5f302c9 0x1aec2dd41658bea 0x17ce35186608b77) (w 0x17422fac6a30c69 0x1a6c2e945d18d4a 0x634080008ba7 0x191a2f8c6810be1))) (q (q (w 0x19742eb46358cba 0xa9e32e82a68baf 0x12022ecc62b0bb1 0xa6c23f44818536) (w 0x120e14d848288ff 0x11fa240c48d0901 0x1234241447f891a 0x121e15184868907)) (q (w 0x3a315c2a3001d 0x1e3c00746478f0e 0x1986384800e8cbb 0x3a340c78b001d) (w 0x119c35c469b8d96 0x1a96088899c8d47 0x1aca35cc22f0419 0xbec4b546bb913a)))) (q (q (q (w 0x1c26197853e8d97 0x1e1e1c680bb0ab1 0x1e2e25f84c11051 0x25ae13381af04c5) (w 0x210a4cec10904b5 0xe7c2af4843873a 0x14742df49d38ab2 0xd24029831893ab)) (q (w 0x14a42df49d786a2 0x276e48686b693b3 0xa3a4eec2f5069d 0x10e44be49df8502) (w 0x18c61b4863093c3 0x156a4f1c0b50719 0xda42ad49e58b06 0x27a635d840a93cf))) (q (q (w 0xeca4e5c23b1395 0x13c04649eb86d2 0x27b6134828e811b 0x169a1bbc37712dd) (w 0x8ec14649ef8d52 0x1a942a3840893e3 0x142c29f45478b4e 0x27d60d984f893e7)) (q (w 0x8ec14549f789de 0x27ee06883b293f3 0x15224fec025001d 0xa9c33849ff8ac2) (w 0x19ce2ec86728ce3 0xa32500c5011051 0x9d41474a0384d2 0x27da503c1f3140b)))))) (q (q (q (q (q (w 0x4442a34a09861a 0x91414645478872 0x28360ef828e9417 0x13222d8c57f0b61) (w 0x113c15a44c98322 0x6d42db4a0f889a 0xe8c4ad4a118a7e 0x168a509c5b112b7)) (q (w 0x2d41c84a1589fa 0x12ba50bc3d5079a 0x2866166851d099e 0xa3a50dc4b711c9) (w 0x11fc2a54a1d83ea 0x288616684ae943f 0x206a29dc2e90a75 0x1214277481b8a46))) (q (q (w 0x163c10e85709447 0x15e41bf8556944b 0x28965128588944f 0x13262c484c90b19) (w 0x272514c1f50521 0x146c4284a2b865a 0x28b615b83d490a3 0xc86193832109c1)) (q (w 0xf32193c21b0bb5 0x11ac2df4a2f859a 0x28562b18a149463 0x28ce25a82e90961) (w 0x98a51ac27904c9 0x265a51bc5b50aaa 0x28e62428a230652 0x99a51dc2d707a9)))) (q (q (q (w 0x14ec1e64a3d8422 0x28fe17688508a77 0x14ee28d85070a76 0x992520c5510b65) (w 0x29044cb4a438242 0x109405c838e932f 0x156c08388789483 0x14d42c54a458846)) (q (w 0x292606d896e948f 0x13e2525c2bf0761 0x68c1324a4d8346 0x133c4bf4a4f84ea) (w 0xda42a64a518a3a 0x144c2d84a538846 0x295610482328b63 0xad2463c1df118d))) (q (q (w 0x5f2224c449088a 0xbd44734a57805a 0x239e211842506d2 0x295e2588a57095d) (w 0x29661ba80d5076d 0x296e1fa83f10569 0x288252ec4d1095d 0xb9c4d74a2189a2)) (q (w 0xfec15a4a5f895e 0xa0414643fb87fa 0xa42531c24b14c3 0xe9c49d4a658496) (w 0x2906520842094cf 0x167a534c24b0519 0x92c1494a6b8496 0x29b614285b68527))))) (q (q (q (q (w 0x8424c3c30b130d 0x984537c265016e 0x29ce291848894e3 0x152635a86910a91) (w 0x292a1bbc36f06ed 0x1562355c6ab06e2 0x68c13045958b2a 0x18bc2404a4b8412)) (q (w 0x29d628a85b28c5f 0xa2a3c3c7870aad 0x9bc2a34a7784ea 0x208e1cd88228a8f) (w 0xf52152c2a5058d 0x16ca34fc2d30d3e 0xf844fd4a798a1e 0x167c1248a5693f7))) (q (q (w 0x29ee22484248493 0x29f615882c9142d 0x1494188880f09f1 0x203e1d188228623) (w 0x114a411c2cb0691 0x5b424e4a7f8562 0x9e4130416d8982 0x2a0e10a82069503)) (q (w 0xd42542c2470519 0xca44974a8780d6 0x2a2e0f8828e9513 0x27a24f5c0c513d5) (w 0x38c1e84a8d8232 0x15dc2ab4a8f8712 0x256c15a4a9186fe 0xa3a4adc507147e)))) (q (q (q (w 0x7cc29f8a3f837a 0x179e2f381489527 0x9262de84cd0491 0xa040aa8a8b0d85) (w 0x1b0e39d814f0e02 0x273a380c2a70d2d 0xb4423783d5016a 0x12bc17689b28e77)) (q (w 0x2a5e34e8588952b 0x29722d8c2b30b61 0xeca52ec5290596 0x286c2704a9986e2) (w 0x21341314a1b8936 0x233e2f288ce9537 0x8ca310c62104b9 0x14542a14a9d83ee))) (q (q (w 0x178c12e4a9f83e6 0x2a8e0dc85b29543 0x1602552c1df0515 0x12722c0c599074a) (w 0x15ac5004aa788f6 0x4442044aa98ada 0x2ab624289b29557 0x2abe01480b5001d)) (q (w 0x1b12558c35f0e8d 0xd743a64ab386ce 0x121427c4ab58eaa 0x2ae613785a8956f) (w 0x280626284c71401 0x2ace3a68ab30ea9 0x176255dc0ab040d 0x99255ec113022e)))))))) (q (q (q (q (q (q (q (w 0x74c0be4abf824a 0xe6c2ab41d3804a 0x2b0624283a5874a 0xd4a561c1eb03b1) (w 0x11b41a74ac58112 0x2b260c181dc958f 0x772565c46f0b7d 0x278a566c1db035a)) (q (w 0xcac18a439b8736 0x28924f1c4f909e2 0x7c44ef47018e02 0x2941788982959f) (w 0x6d40dc85b69307 0x288c24289f495a3 0x297c17682b493eb 0x288e24285231582))) (q (q (w 0x982318c63112f1 0x4e2560c265016e 0x2312569c1370376 0xb2c15a4ad58222) (w 0x2b6605588d895af 0xd4256dc04f1209 0x24e44814add8a5a 0x1a340e7854f02e2)) (q (w 0x1a2e34586830c02 0x24da346c26f12a1 0x24a249cc2d31286 0x250e13788c50c36) (w 0x19dc2da869113fd 0x2141a5495184d2 0x116c49a49ff85a6 0x116c2df4adf88d2)))) (q (q (q (w 0x2b8e0b384b495c3 0x23ec0b8887711e9 0x11a4294852d116a 0x38c072890490ef) (w 0x238447348f59166 0x1272473c45b0cea 0x23233bc6770cd2 0x14b4214834b1272)) (q (w 0x299e5338596811b 0x24ea572c2010a95 0x15842ce4ae789ae 0xb4c18889048b3b) (w 0x257c23488b308b6 0x116c1c383850912 0x211c23485251166 0x24fe49f854e8623))) (q (q (w 0x257e1e68aaf07a9 0x2412574c1eb0a7d 0x250c3b38129024e 0x41c21584490e22) (w 0x220421484210fb2 0xf5c49b82c9067e 0x211c45985b908b6 0x117c28f87d30f06)) (q (w 0x149446e852d11f6 0x2412093c46915c2 0x106405881291272 0x211c23488b308b6) (w 0x90443b4881824e 0x207443bc7d71202 0xf3448183d914b6 0x10a4187833f11ea))))) (q (q (q (q (w 0x211c459845b12c6 0x2b8428f87d30f06 0x49c062845f08d2 0x24de0418904867f) (w 0xf0c046834b1272 0x2b8423488b308b6 0x211c20c81270162 0x250c3ec408d867e)) (q (w 0xb2422484430e22 0x22043b3808d079a 0x22cc2dc845b0856 0x147c3e98783108e) (w 0x237429688fb08be 0x41c2348ae10a4a 0x296c43b408d867e 0x240c4cd80e107b2))) (q (q (w 0x108447a8905060a 0xcfc058808d115e 0x147c3e98127018a 0x11a4459845b15c2) (w 0x23622f8783108e 0x13ec27e8a130fb1 0x200c34585388163 0xd2c49889ff00d6)) (q (w 0x16e422d88110162 0xeec22f87d506d2 0x14b447d841f077a 0xe1429288b911ba) (w 0x22d44598847011a 0x1b4a093c4690a52 0x107c22d89ff02a2 0x117c2348847011a)))) (q (q (q (w 0x22cc09383f91202 0xcfe0a58710824f 0x14e424e81c509c5 0x16e42ef866b121a) (w 0x2414027834a8d17 0xe1c234845b024e 0x23420f88b30776 0x18040e64127908e)) (q (w 0x107c093834890ef 0xeec423846908b6 0x1092093c08d1166 0x2206423845b11f2) (w 0x2a5452d83050691 0x1e0c234845b0a52 0x22cc1dd884708be 0x10921a4c52f011a))) (q (q (w 0x11a422d8ae1068a 0x19da1a2c127108e 0x2c401784e102ce 0x296c48282ef1022) (w 0xbd4182830f056a 0x22d445c8345084a 0x220446e848b0692 0x1e0c234845b024e)) (q (w 0xdf41c2838708be 0x22cc1de83bb108e 0x2b7c3e940b1811a 0x2412058c45f0162) (w 0x116c34f834f108a 0x211c046838708d2 0x2b6a093c0b11166 0xf541a2c34b0046)))))) (q (q (q (q (q (w 0xe1c234845b0592 0xd264598847011a 0x11a422d83c90689 0x22cc423808d070e) (w 0x243c4a887d8868b 0x13ec0cb868d09c6 0x48c19987670e22 0xb4c482804b0252)) (q (w 0xe1c1b4834507aa 0xad408388fb0faa 0x23741c288b90692 0x109429488b50a4a) (w 0x49c234852d08b6 0x22cc046837d0162 0x49e22f8783108e 0x19d447389790fb1))) (q (q (w 0x22e40b8849d0cce 0x12dc3e988b511f6 0xbcc28f85290a5a 0x23d400e89030d3e) (w 0xad448282c907aa 0xc14187841f11ba 0x2c409382f511f2 0xe1c3c1846908b6)) (q (w 0x2341c287d506fa 0x2c622f88b3108e 0xe1c2348085126d 0x49e4598847011a) (w 0x49c1a2c14d0da5 0x112c16487110696 0x117c3c1845b0886 0x234058841508d2)))) (q (q (q (w 0x1d9a1a4c8b3108e 0x64c0cb8693127e 0x1f541b485f90d16 0x22e446e80b1082e) (w 0x2341c2845f0622 0x23ec45a88b3108e 0x24021c3c12700d6 0x204453383f902a2)) (q (w 0x1b4c1c28387096e 0xd243ec84fd024e 0x11a4417831111ba 0x22cc42380b1082a) (w 0x1f4a093c45f011a 0x116c2df81270a3e 0x1ab2093c45f08d2 0x204427e8a150d16))) (q (q (w 0x147c57387d30fae 0xd2c1a782c90776 0x16e422d88fb024e 0x237421587d506fa) (w 0x22d41c283111172 0x2c420a8469105e 0x1f644598847011a 0x116c44a845f0692)) (q (w 0x8342af408d88d2 0x49e1b086d28163 0x2c2188c3850abd 0x5f425a4349870a) (w 0x1d9c0cb87d0870f 0x117e29488c2882f 0x962234c89704b5 0xb4425a45b98c3a))))) (q (q (q (q (w 0x187615b84a08bf3 0x235a333c2d1070d 0x114a33bc17302d6 0x1a2e2da85b3065e) (w 0x1532346c1e30d8d 0x18040e546938402 0x211610082268d5b 0x211e14d848d11ad)) (q (w 0xf52440c3c306a1 0x11fa44bc2ed05d2 0x146c4fb48af82e2 0x16e62dc81d09167) (w 0x12d245ac3d91459 0x14e245cc025004e 0x14a41a748c3896e 0x9640b38a9c91bb))) (q (q (w 0x239e30085e30396 0x1f3a1c7c39d071d 0xba41a848f582e2 0x7e4136825891f3) (w 0x240617482dc91f7 0xb72481c4fd0b49 0x106c2df490585ce 0x9f42d944e989d2)) (q (w 0x2ec106850f121f 0x24c62ba85590aae 0xcae278832b09f1 0x24de03f806d0d99) (w 0x74249cc1270f35 0xbb426b493f8bfe 0x21ee0b8887a92a3 0xeca47ac8f50e99)))) (q (q (q (w 0x68c27b49ff81ba 0x83415a830b0a22 0xba509c2a10176 0x18fc19e806b01d2) (w 0xf6415f83b10c9a 0x1ed41ae87ac8c9b 0x27ea326c64d145b 0x1bcc068c0d11316)) (q (w 0x262e3d887cf0ea2 0x5c4113861113f5 0x1cdc3a387970dd6 0x5fc4c5864d0f36) (w 0xc342df800f0a4e 0x7dc17a841b0626 0x2ec11d83690542 0x1e6c06886ea8c23))) (q (q (w 0x3463a387971326 0x2ad4326c9210d85 0xafc1d886510c26 0x262c0688a2d07b2) (w 0x29342de85270a4a 0xb9c1fe82ef0c22 0xda40fb83851426 0x834046823b074a)) (q (w 0x155c05d89510b32 0x171435a40d18ab2 0x1ad2177c35d0ff6 0xff63e987d90b86) (w 0xbbc3d185cb0d69 0xbbe32685dd07fa 0x1f9a1fecab50e8d 0x1e7c3e7861186ba))))))) (q (q (q (q (q (q (w 0x264c29383fd05de 0x3443c383b90b7e 0x25442cc823b011a 0x15642ab81f71262) (w 0x42438540d1874a 0x42438c42ef8ec2 0x106c4fa43fd8ede 0x26ac29183b90f0e)) (q (w 0x34606883a50aae 0x1e1c20d8a4d0419 0x3444df851b0772 0x15642ab80bb074a) (w 0x146c28584f081a3 0x15c09f812c8837 0x6fc0de84f904ca 0xe841c1884309e2))) (q (q (w 0x8340d1832b056a 0x155c15085590176 0x155c27487868c9b 0x194602b831489d3) (w 0xe142df826508de 0x6f432682b109d2 0x68c19584f909e2 0x15642ab80bb041a)) (q (w 0x193612580e689d3 0x115c09680c1027d 0x994228864d0006 0x702326c20d037a) (w 0xabc498864d04ea 0x225c1c282e90562 0x68c20d85231282 0xa8405d859b041a)))) (q (q (q (w 0x3442cb85590aae 0x9920e0c4e90b7a 0x6e40da84f70ca2 0x13418a464d8346) (w 0x19340e081bf09ee 0x25041578525070a 0x68c20d84e90a46 0x15642ab80bb041a)) (q (w 0x107c52741c181a2 0x21a2326c0bb041a 0x1e1c32684f7037a 0x148c4a082b10382) (w 0x8340d1841b09d2 0x15642ab80bb01a2 0x13c40de826481a3 0x13a648f85ba8383))) (q (q (w 0x1972326c1af03ad 0x27f2328c77906ba 0x1cde0ec81d7009e 0x66c3bcc2651582) (w 0x16cc1d3857e90d3 0x1484574491f8b6e 0x15644e985829243 0x262e29081d692a3)) (q (w 0x12d216cca3305b1 0xadc25a49fb890a 0x15fe491857e93fb 0x13c2491c03301fd) (w 0x284e293819f0a1e 0x23ca2bec57f0af9 0x10cc38f457f86be 0x25242ac48f38862))))) (q (q (q (q (w 0x1c641ae870a945b 0x299e1ae87c4949f 0x225c26c4a9d8f32 0x2b6e28f8540956b) (w 0x2b7e3b384330e09 0x1202570c5070a79 0x2bae2ed8ae98cca 0x1fba576c35d0db5)) (q (w 0x164c2a14aef86ce 0x2bce1af86d895e3 0x23cc387843f0f95 0x1b842b186dc95eb) (w 0x146c28e848695ef 0x2bee2ba85b295f3 0xbde17e82f70ca9 0x20da57ec35f0dd5))) (q (q (w 0x15844f348378a4e 0x1e6c09387d293cf 0x15fc57686cc95ff 0x1a1a576caff0aff) (w 0x67c20d468795ea 0x6cc0dc81d68837 0x12e429c4b018b7a 0x133428e853c9607)) (q (w 0x150c28e84d8960b 0x1a442a744d98a7e 0x2c262de8540960f 0x138a585c2fb0815) (w 0xb9c40d4b0d832e 0x15c0974b0f85da 0xd2e1a6834a9623 0x228c3ec85c91001)))) (q (q (q (w 0x11f441586b6869b 0x27a608889e89057 0x167a589c1bd0a7d 0xf943784b15848e) (w 0xf843eb4b1787be 0x1bb21f0cb170df6 0x1ee458cc7ad07da 0xba44d143e187c2)) (q (w 0xd7437b4b1b879a 0x79c141828a963b 0x2c8602881d6963f 0x8dc11980b30425) (w 0x8de29385be8467 0xd3a590cb2103b5 0x1af2591c2af0632 0x14ac2df48ff91fe))) (q (q (w 0x2c9e1258990964b 0x122a594c2eb006d 0xa8c4a4448b8546 0x2abe1508aae9293) (w 0x224a1cdc3bd0735 0x11bc49648938a4e 0x2c5e58b8b18925b 0x273a544c29f1511)) (q (w 0x11944dd49cf88de 0x241e237890688cb 0x188a4ddc46d1325 0x170c49446238b82) (w 0x27fe23389fe9253 0x2b82230c4611531 0x14a42fc4a998a36 0x25f6231897c8bf3)))))) (q (q (q (q (q (w 0x1a7a4f0c46313c1 0x11bc53e469f88de 0x119e2338a5894fb 0x115a423c163108d) (w 0x21d44b94457800e 0x1aae23186aa92e7 0x250a52cc52d1591 0x14a433349438b86)) (q (w 0x207e2e3881e8ccf 0x1a224b3c5c112cd 0x123c500468988c6 0x28262928a089403) (w 0x19da554c4911551 0x123c3c5467782ba 0x2b2629085be8f17 0x24604880030125))) (q (q (w 0x24e074800501d5 0x13bc27880590629 0x3ae236896081d3 0x2852483c51f120d) (w 0x148c4fa49618b8e 0x2b8628d89f2942b 0x28e2365c4630d95 0x148c5564a398a46)) (q (w 0x265e1508996955b 0x106602b84190631 0x2c663ec814f0e3d 0x4ae00180050255) (w 0x2b1a595c47d0939 0xafc24f4b2d861a 0x2cc63328482965f 0x84e10980050301)))) (q (q (q (w 0x2cce3d482bf0fd9 0xd3a59ac5210a7d 0x28cc26d405980b2 0xd8436f4b378962) (w 0x1fb425c880086c3 0x2cee23788949673 0x2cf63f484b90ff9 0x2b1a16cc2d90969)) (q (w 0x158c3dd4b3f861e 0xbec2734b418f6e 0x2d1628a853e9687 0x25425a3c51b0a7d) (w 0x19e42734b498412 0x2d2e28a85b68cf3 0x29d25a6c46f1269 0x98253ac5150afa))) (q (q (w 0x158c3fb4b4f8366 0x10e43e44b518ff6 0x15c0964b538e3a 0x2b9a5aacac104ca) (w 0x12e42c54b57874e 0xa8c14f8a4c96b3 0x2d6e05c855e949b 0x155a5aec46d0851)) (q (w 0x9ec1324b5f870a 0x13d453984f696c3 0x2aa61b28aa894e7 0xf5c44882e7125d) (w 0x6e448f489187a2 0x2d8e0dc84f0925f 0x2d962e086a90c45 0x279e20489e70b4d))))) (q (q (q (q (w 0x20fc2f286590d4e 0x2da6100822896cf 0x2dae41f86410679 0x2db6235846f0f31) (w 0x2dbe3cf81710e8d 0x72a5b8c1090e1d 0xa32347c54b0d1e 0x15d42cc4b738506)) (q (w 0x245e0cb891696eb 0x2dde3cd82fb0f79 0x89a5b8c11916e1 0x11f40b88b0d1232) (w 0xe5c33849198402 0xb8c0c784cb0646 0x1284273854f0a96 0x65c48c81cb093a))) (q (q (w 0x2434335886f08fa 0x89c30588e10c1e 0x1bb2305c1710402 0x16ca307c0dd0196) (w 0xa0c0f98b7315e2 0x3343a446718a2a 0x1b4a066c60f0dca 0x2112307c15102a6)) (q (w 0xbd427246e582e2 0x1ab42dd491989f6 0x1faa578c1710d5b 0x108a5bcc75902e2) (w 0x11ac1c289631122 0x258e19288d49123 0xcf25bdc5c30d6d 0x8aa5bec2bf00fe)))) (q (q (q (w 0x10446b4b7f81ba 0x8b2020c1cf0396 0x2e0e0538b8183fe 0x124c0c4821d02c9) (w 0x2e1e046883e970b 0x175a5c4c07f0f35 0x3743d64b8b80e6 0x5a40e74b8d88d6)) (q (w 0x1a4e1b88692971f 0x184c2c584971089 0x2e462f285bb0d3a 0x8325c9c4fd1619) (w 0x7b41474b958012 0xa8415689bc972f 0x68441d4b998546 0x8242ad4b9b84ea))) (q (q (w 0x1886310840a973b 0x282596c5251659 0x2cda5cfc1bf0372 0xc343cb4ba182ce) (w 0x20b6416858a9747 0x18ca5d2c43d0f15 0x26c221dc43d0876 0xd745d1443d82f2)) (q (w 0x14e41b185029363 0x8fc11e85da8a07 0x1edc5a08ae4974f 0x2656187899495cb) (w 0xde222fc08508bd 0x24342714ba98232 0x2eb645c82d89757 0x18ca321c64306f1))))))))) (q (q (q (q (q (q (q (q (w 0x45c2e64baf974e 0x2ece084870c9763 0x2eae27e8bab16f5 0x2612550caa10b75) (w 0xc343d58bb58232 0x940c14bb785ea 0x2eee4c581d91773 0x1eac4568119138d)) (q (w 0x2ef60b3822c915b 0x137e2d484df0815 0x279e442889d13cd 0x1c345dfc1e713bd) (w 0x21840a44bc1829e 0x1eb25e1c25d10c3 0x133c2a04bc19782 0x2f1e06c85cc978b))) (q (q (w 0x4d246dc56111b5 0xf844124bc9836e 0x2f36129862c9797 0x2aaa5e7c18f0b15) (w 0xe5c2b94bd18866 0x23840838a528ae7 0x294e45686b3138e 0x26625e5c08d1795)) (q (w 0x15d42da4bd38236 0x2f5e10089c697ab 0x226c06884fb0b9d 0x7fc5c189c68b9f) (w 0x5b25c1c5bb0c26 0x175c2ea86630906 0x12142e74bd98b9a 0x11fc2b4854a8b9f)))) (q (q (q (w 0x17642eb866502ca 0x2da40b78169014e 0x150a5edc201108a 0x8fc46b4bdd9306) (w 0x2f8606980d917bf 0x235a56dc1f515b5 0x2f8e0e8816f02d2 0x45c3d58ac700d6)) (q (w 0x23ec12e81ff0232 0x1c9c3d7877b04b2 0x12742b58ba497cb 0x5c42d285a90c0e) (w 0x13e43d884fb08f6 0x2f940c98ab709ea 0x1c9c3bd8525176e 0x12144a84ab78b8a))) (q (q (w 0x7440fb81710f62 0x3645ec4ba584b2 0x2f660fc82570292 0x89c06c823d17bd) (w 0x5c45c18bd9045a 0x16ec309883f0bc2 0x2f660ca86b50cd2 0x226c27d84770b51)) (q (w 0x2e940c98bd90f62 0x1dec55b879700fe 0x1ce43a487270f5e 0x180441f86590f72) (w 0x179435385bb0bc6 0x171404686b50cd2 0x13742a287bb0f5a 0x2ade50681ca88ef))))) (q (q (q (q (w 0x1ce43a487b102e2 0x14944fa4ba59782 0x8b45f0822693eb 0x2e940b8819504a2) (w 0x1dec5db89f50f62 0x1ce43a487270f5e 0x1eec13682691782 0x77c4ef4ba58ec6)) (q (w 0x2f0439c81cd17b3 0x8fc0b4822697bf 0x3642e685d517cf 0x954128814901a6) (w 0x1e5c03f8bdf032a 0x9bc136870d174a 0x1c9c3d7877b08ee 0x1ee45e087390e92))) (q (q (w 0x180441f86590bc2 0x171404685bb0c26 0x11de3b187bb0f5a 0x77c0a3899f0455) (w 0x1ec40b881cb03a2 0x274c52882b4974b 0x139c27e847b0f6a 0x2f9417a830509ca)) (q (w 0x9640fb877d0a52 0x97408c87ab0f76 0x2f8a528c7b3032e 0x2946528879700fe) (w 0x9740898117174a 0x23ec39387af0ef6 0x2e963dd87b3032e 0x2ade1348197156d)))) (q (q (q (w 0x2f7e08981ff1331 0x16ec3008bd91091 0x2f96137870d0b8a 0x17342ea8169156d) (w 0x2f7c5f2807300f2 0x1ecc0cb88fb174a 0x1c9c3d7877b08ee 0x18045e087390e92)) (q (w 0x19d42dd85e30c26 0x1eec3d685c50d66 0x8b223bc763011a 0x2e960e88ab7828e) (w 0x2e940b78169108d 0x23ec5ef8999022e 0x16ec2f186130c02 0x294c2de84f097cb))) (q (q (w 0x2d942d2842b09f6 0x211a529c5e50d4e 0x8b411f80d301b2 0x16ec30981711722) (w 0x5a44224b918402 0x11fc3328ba70bb6 0x1374529826d1722 0x16ec30987270f5e)) (q (w 0x2f940ca819308f6 0x65c3d94a538402 0x2b941008be514a6 0x1a4423b87b71682) (w 0x1ce43a487b90d6a 0x171404687631782 0x2b1a23bc7bb0f5a 0x1fc3cb8525176e)))))) (q (q (q (q (q (w 0x294e08c87ab00d6 0x1ebc3bd811717c6 0x1272572c7bb0e4e 0x19942ea8483031e) (w 0x1cc03c85d90b9a 0x2e460b881cb03a2 0x27d63b18bb713e9 0x744112c2250291)) (q (w 0x1ec44fa879700fe 0x137457289991722 0x1ce439387af0ef6 0x17845ef85451782) (w 0x19a4300883f0cb2 0x16ec2f188fb0d6a 0x1d8c3dd87490b8a 0x63427e81e495cb))) (q (q (w 0x174411585a50c0a 0x1e403681470ac2 0x121c0e581d10ab2 0x1ec2302c49502e2) (w 0x45c0fb860514a2 0x1ebc3bd825d04b2 0x1eec47d85c50e4e 0x92c06646058f66)) (q (w 0x17540c682890456 0x77c03980790b9a 0x1ebc3bd81cb03a2 0x2662528c7490e4e) (w 0x173408b8073044a 0x29440b781690baa 0x23ec572860504d2 0x184c2f186a70cea)))) (q (q (q (w 0x1acc5ef85e10c02 0x1dec41f85bb0bca 0x1ce43a487270f5e 0x1eec2e287631782) (w 0x18160898bb0844b 0x1c32430c86104bd 0x1eb40a782890502 0x73c37681df0496)) (q (w 0x5c42dd860102a6 0x29463d685c5011a 0x127425084c30589 0x198c31b894b0906) (w 0x294c2eb85d104b6 0x2e0c528807900fe 0x1dec2e787b102e2 0x15143a487270f5e))) (q (q (w 0x65c3d981950326 0x16ec2f1883f0cb2 0x1ad433485e50d4e 0x130e3d685c5011a) (w 0xa242ea81df171d 0x34c06c824b0b9a 0x1dec0a981490dda 0x12722e7c7270f5e)) (q (w 0x13e4020847b0322 0x27d45db80d30f62 0x1e5c11682270a4a 0x71c03c807f0392) (w 0x9b412a82510b9e 0x184c33484c304d2 0x1ad42f086590c02 0x1ebc3bd883f0b76))))) (q (q (q (q (w 0x1eec2e287490e4e 0x65c3d981950326 0x1d8c04687ad044a 0x17520e3cbc10e72) (w 0x2e940b781690c0a 0x184c300899911f6 0x73a112c5bb0bc6 0x424386860117b2)) (q (w 0x130e2dd85e31226 0x175c3328b85143d 0x5c40b78bdb157a 0x244c0898a530986) (w 0x178c309883f0cb2 0x65435a86910b76 0x80411281970f66 0x1dec3d787270b8a))) (q (q (w 0x7244f888448987 0x9a413682550b9e 0x184c11281950986 0x20fc2dd85e10c02) (w 0x11dc0e387b70402 0x1dec04687ad0b8a 0x1ce43a487270f5e 0x71e3b187bb1782)) (q (w 0x127223bc0d3178d 0x5a44a544c38906 0x27ca2e7c19502de 0x65c27446ed83e6) (w 0x1764598816c89d3 0x2d1a47dc1ff1296 0x7dc27449f58a0e 0x11ec49888990f66)))) (q (q (q (w 0x15d42cc84b7093a 0x1d2435a866902e2 0x294654c87b4943f 0x15ce2a585730a9d) (w 0x17cc529c69908fe 0x24c2572c5d50bb6 0x236c2584931890a 0x236e29184850ab2)) (q (w 0xde42eb819517a5 0x152c2a785650152 0xde631a86b311c2 0x1eac272844b1239) (w 0x2eca08dc11b008e 0x8ec2b2c28b050a 0x7440ef81470456 0x5c448ec25d0396))) (q (q (w 0x12dc25c8a50971f 0x640e7849f03be 0x77c54c4a518026 0x12e400b87b5039e) (w 0x120c24e84a1096e 0x29441158ba70cca 0x1ecc5c7819511f6 0x5c439387af0ef6)) (q (w 0x23ee0cb891c802f 0x65411e8a5111ad 0x9645f38227045a 0x5c439387af0ef6) (w 0x235c100801691af 0x184c33488fb0f66 0x1ad45c1885f0c02 0x5e0b886b30b76))))))) (q (q (q (q (q (q (w 0x24740c9850f1135 0x217c30088fb0f66 0x1ec42dd86130d66 0x159246bc5c9002e) (w 0x8ec0a381cf03be 0x46c4a54565845a 0x9743d98bb3050a 0x7dc11185cf11b6)) (q (w 0x1ec439387af0ef6 0x23ee0b4816f02ce 0x13ec25b85390f69 0x121444d84b111ee) (w 0x64c0e288f78a46 0x23ec27482590f66 0x5c3d888d702ce 0x205c359867510be))) (q (q (w 0x17242f286830d6a 0x8042b2884491af 0x11fc2b3854a8acb 0x175a47dc66302ca) (w 0x15940b788fb0226 0x13a412c8be7032a 0x235c3db82011226 0x217c47086010c26)) (q (w 0x1dec00b86b30b76 0x1d243b187270f5e 0x2340e38bc10e72 0x5e3d687b90b92) (w 0x12dc25c88510f69 0x21460ef81ce8acb 0x8ac03980131295 0x235e39387af0ef6)))) (q (q (q (w 0x1f41c382cb0f2d 0x27da008c7390022 0x444a580771746 0x1c9c3d7877b03a2) (w 0x2f0439c87490ec6 0x261c0fb89d3056a 0x1df424281c70a46 0x226428784868023)) (q (w 0x89c14181f715f6 0x5c424a8a1f0476 0x1de3a485bb0c26 0x16f421285af0515) (w 0x22b44d88a7309f2 0x1ecc0c981cf03be 0x8b408381470476 0x244c42284e904b2))) (q (q (w 0x1dc3db84890402 0x16ec42f86010c26 0x1d2424a81710d66 0x1de33887b50b96) (w 0xa0c58684fb15f5 0x2ec106407d88f6 0x1f42d7c5570597 0x7dc12c861f121a)) (q (w 0x24c43d981970aea 0x2f0439c8763038e 0x22644ed807c9227 0x172c49887b31226) (w 0x1dc3d886710f6a 0x1ce40e3808d0f5a 0x244e00b87631782 0x153c10e83970c85))))) (q (q (q (q (w 0x26c427c847b0a96 0x73c0f088ad0802 0x21145c1822d028e 0x23844e387270f5e) (w 0x1ecc2dd86130c02 0x217c12c819309d2 0x13e610085cb0d66 0x1584321c28314f1)) (q (w 0x22b63d9847b0a96 0x13c425884fb1185 0x13e40b381c5115a 0x1ecc12c85230326) (w 0x13a442f88e10d06 0x1edc10086b30bca 0x1d8c03b87b11226 0x2f0439c808d0e92))) (q (q (w 0x5c33887b50b96 0x2e2a00bc7ad038e 0xf9c2b8407780f2 0x175c2c5858f0d2e) (w 0x4c46b8073031e 0x72c0ef89f90456 0x7e40ff825103a2 0x9a42d087270ef6)) (q (w 0x1eb43dc85c90a8a 0x130a27cc171102e 0x15962a284dd0aca 0x15c64cc814703a1) (w 0x19942b287b3032e 0x13e4113822d174e 0x1ad430086130cd2 0x1ebc3dc85c90b76)))) (q (q (q (w 0x5c43d6808d0e4e 0x15962d7889889f3 0x15d457d850f090e 0x9a40e3876309f2) (w 0x1ce43a48495002e 0x18042b844f99782 0x65423b45718b76 0x2f9c11e85d50ae2)) (q (w 0x184c42285af845a 0x1dec3dc85c90b76 0x22b610087270f5e 0xd9433e85f50589) (w 0x172c24f850306ba 0x185c0638242893f 0x127c25e85f10082 0x86c0b881cf0026))) (q (q (w 0x8ec2b88197154a 0x19a43418845045a 0x1ad42f286010c26 0x19c43da85cb0b76) (w 0x1edc10088ad0b0a 0x1ebc3bd817109f2 0x1ce43a487630e4e 0x2340e385a11782)) (q (w 0x10600b82690f5a 0x252c3d580430819 0xda42c5818f0022 0x12142ac855f0ac2) (w 0x196439387af0ef6 0x7dc35a8817107e 0x184c11580130396 0x2f0439c81d10e92)))))) (q (q (q (q (q (w 0x463b185bb0c02 0x16cc4a58561179d 0x2c3427384fb0086 0x120403b8662818f) (w 0x443d980c7093f 0x77c4fc822b0026 0x94c12881d10396 0x1c9c3d7877b03fe)) (q (w 0x184c359867504d2 0x16ec30086b5102e 0x22b43db87b90b92 0x1eb400b80410f62) (w 0x1d245e08739011a 0x89a008c1c70ec6 0x1ebc3bd80110b5e 0x2f0439c87490e4e))) (q (q (w 0x1ee42e485bb0c26 0x463b1808d0f5a 0x14144248561148d 0x13ec19180430b66) (w 0x19fc2408b0d09ce 0x252c2ea85db0be6 0x94411188db0f66 0x1ebc3bd81f703f2)) (q (w 0x1ec413485a10e4e 0x15140b4816f02ce 0x10e2bc85b48027 0x1eac4c38443056a) (w 0x148c2428a330232 0x14d428240c78efa 0x17642b0867f0b16 0x13ec19180470b66)))) (q (q (q (w 0x11e2d08b0d09ce 0x43e087811b0e19 0x21242ec8ae9008d 0x1dec1148147014e) (w 0x11e134810f0e4e 0x436313810d04e5 0x11c08dc23b1405 0x9a44cc80c70f66)) (q (w 0x180435986750f62 0x1ad440b85bb0c26 0x23dc3d940478a8a 0x11c0c98197038a) (w 0x1acc33a87b10026 0x1ad440b85bb0c02 0x5bc0b385e50d06 0x23ec08b85d68027))) (q (q (w 0x1c9c3d7877b014e 0x8044cc86b311c2 0x46c5e640478b92 0x8044cc84dd008e) (w 0xf9c5d440478b92 0x175410f88250a9a 0x29c2ec85cd0c92 0x1c9c3d7877b16d2)) (q (w 0x16ec30986b311c2 0x43c08d82010b92 0x9a44cc80470f66 0x8042e486b30cea) (w 0x159c2ed40478f6e 0x2a423f854d0cca 0x1acc47088fb06f2 0x72447d85d70292))))) (q (q (q (q (w 0x11c0cb819504aa 0x5a400987b70402 0x1784470801102de 0x1ee42e4883f0d66) (w 0x1d8c39387af0ef6 0x71c5e087390e92 0x10400b87ad011a 0x226403e87b28023)) (q (w 0x7dc10087b71262 0x1f42b240138e92 0x1d8c49885750f66 0x440e38bc10e72) (w 0x294a023c0410f62 0x11dc33e407d8cca 0x176c0c681910a06 0x15c40cb819500fa))) (q (q (w 0x1dec113822d0436 0x1acc47087270f5e 0x179434185bb0c26 0xa4c06640a78b96) (w 0x31e0a381cd03be 0x336393877b1579 0x43c2f8810d108d 0x33434c807d0ae6)) (q (w 0x26640638bcd0436 0x16843a487270f5e 0x1804470858504d2 0x1acc33a80130b76) (w 0x2a45b4407d8f62 0x11fc33285d90436 0x2b9410f854b0a9a 0x5a403e8197032a)))) (q (q (q (w 0x11c3db80a702de 0x19d447086130026 0x1ebc3bd86b30b76 0x16843a487630e4e) (w 0x16143d88017011a 0x172c5e087390082 0x71c00886710f6a 0x21040a440118f5a)) (q (w 0x10c408c89e68027 0x119200bc11910f2 0x6e427a404185f6 0x65c12c4047835a) (w 0x9640558a8280fb 0x11f45d540a784ba 0x31e17a834a8153 0x2122066c2bb0935))) (q (q (w 0xbec48a410d80da 0x200421887c8821f 0x1d2c2368ab0828f 0x72e0d38a42831b) (w 0x1f52111c08b03b5 0x634362422993ce 0x94615b834a831b 0x13d2129c4850655)) (q (w 0xd743f742938a22 0xde615f88ea8577 0x13e60de81b51609 0x772149c1a30525) (w 0xbc401b45038116 0x14162e187d285e3 0x76229ac43113dd 0x1ea22b2c19b03d2)))))))) (q (q (q (q (q (q (q (w 0x15c63fd856786ba 0x2d3a2b9c06d0db5 0x6cc53745af84fa 0x5c415f882a8b6b) (w 0x185e13e8b4a8beb 0x189e37084310da1 0x261233ec3a90185 0xb6c1e9467f8672)) (q (w 0x1c9e0fb89c68d33 0x1ce6249848f0b11 0x167a3bec2550399 0x16d42d7459f899a) (w 0xa8c14e84ae8b6b 0x1ebe0d08b608f57 0x17602e80830139 0x210600180050259))) (q (q (w 0x9ec13281b10269 0x21e61ef8966908f 0x4ba456c3d90205 0x4da461c003000a) (w 0x1fca222c445017e 0xa741c348d791d2 0x1eba46dc2a3000e 0x47442e47af8242)) (q (w 0x17f411648eb8242 0xcf423d89fc8bfb 0x1e6c2de8b7709ce 0x244e52f824891ef) (w 0x278a48ac5bd1759 0xd743b7491d8b7a 0x26c60c98af0930f 0xdde20583770811)))) (q (q (q (w 0x12824edc171165d 0x13f43d149e3857e 0x16f458949e78f42 0x287e1ae871893fb) (w 0x2d0a521c9870ec1 0x1e344144a47832e 0x13c2528c72f0fbe 0x1562529c5bd035e)) (q (w 0x22ca165c5570596 0x244a459c2a3053e 0x28a489c4cd0b7a 0x22e400f816710a2) (w 0x22e62de8387096a 0x174431b82e1058d 0x18b2163c07900e6 0x27da170c1f7174e))) (q (q (w 0xdcc1634a5f85ea 0x20fc351864f0766 0x922163c3df01ba 0x132a124c91307f2) (w 0xd640b9818b0ce6 0x119c415849b05fe 0x18fc23e82bf16fa 0x1ad432586b70cd6)) (q (w 0x5cc1b688d48317 0xec417f82f906b2 0xf7c5be84671056 0x192c35b863f057e) (w 0x10442db41738d6a 0xdb60cb89b886b3 0x25f2208c25703a1 0x19e423244678866))))) (q (q (q (q (w 0x194c2d144cb832e 0x194e0d68a708b47 0x238a339c20106d9 0x1e943f8807f02e2) (w 0x19e63b887570fd2 0x2caa46ac14f0e09 0x178c1b6491382e2 0x19ee17d84e70cf6)) (q (w 0x26e606e807f0bf9 0x1db43a986e50fc9 0xbec46c84e694df 0x1da43b980190982) (w 0xa5410181fb0ec2 0x89c422822b093a 0x19a42ee81711056 0x11f435986750d6a))) (q (q (w 0x1d0452387468033 0x1acc33a847d0032 0x1dac33987508033 0x177433c8a6f0032) (w 0x1804359885f0d6a 0x11ac00840198b76 0x8ac3b281fb81ba 0x423b4c171108a)) (q (w 0x1d1c3ac846b02e6 0x1d2c3a787210e86 0x7ec5b441738ed2 0x5cc3b587510f82) (w 0x180400c867914de 0x6635a85bb0bba 0x5ce13c85b5123d 0x1f3c3b385dd0dc9)))) (q (q (q (w 0x6435a874d0faa 0x22941418a748033 0x8ec12581730032 0x1e820b9c6c316e6) (w 0x127443d847d00fe 0x215414884b703be 0x1ad4334840108e2 0x3740e341fb82e2)) (q (w 0x1f0c100846b045a 0x8043b045b58eda 0x71c2b083790a96 0x127425b88550b32) (w 0x5c40fd85b508fa 0x1ad434886690bba 0x11ac0c581c683f7 0x2e4c27382fb0e96))) (q (q (w 0x1d4c3ad819708fa 0x1d0439087430e8e 0x1614359867503f6 0x62e2dd86010cf2) (w 0x7ee1008a0309d1 0x1dac3a887e50fd2 0x16d4501853486f3 0x17743f987f50ac6)) (q (w 0x10142a745998d6a 0x65c100899909ce 0x1acc33a86b50d22 0x139c56c854a880b) (w 0x8f42c3843106ee 0x1dcc3ba82c305f6 0x1a4420287610e46 0xa543598675113a)))))) (q (q (q (q (q (w 0x644247882b05c6 0x1ad4334847d093a 0x2adc4cc437782e2 0x17740cb820103a2) (w 0x161e2dd86010d6a 0x1d942fa846b038d 0x16641bb85870ec2 0x1fc0e8437782e2)) (q (w 0xbfc10a82050cee 0x11f42b184e70a96 0x1d4c3ac875b032e 0x1d043a787430e8e) (w 0x19d435a869106ee 0x19e42dd86010d66 0x18041bc818b0032 0x53c38b418b8b76))) (q (q (w 0x8562c08a6a840b 0x19a40b88b2b0409 0x27843a542ff8d6a 0x126c15f874908d6) (w 0x1d4c3ad870308fa 0x1ad433482ff0e8e 0x1c5217fc6b3113a 0x1f1a17fc2ff029e)) (q (w 0x276c3db846b13c2 0x1ad43598669113a 0x1e943f887ff0e36 0x12dc17f87570fd2) (w 0xdde3618b27042a 0x18cc27f84670e3d 0xdbc0af81990bb2 0x102c27384e1015a)))) (q (q (q (w 0x227416182fb0d96 0xa5423e86b30cea 0x53c38540ad91e6 0x2644056c0ad0333) (w 0x21ea1b7c1711056 0x1fc47687b5118e 0x1c345a087bb0972 0xde625b85bd0f72)) (q (w 0x9c40e8820311b1 0x158c2d3807f0a96 0x1f2c3878af50982 0xb0c1bc846b0f92) (w 0x1794353848f0bea 0x16ec30086b50d22 0x5c4415829508fa 0xb8c1b7819904e3))) (q (q (w 0x123c4c881711056 0x152c0fb888c8587 0xb0c3ac875b0ac6 0x1a4417f837708fa) (w 0x62c4c882050d6a 0x169a161c6c302e6 0x1c542b1843f1406 0x1a9c16187eb0fda)) (q (w 0x62c4c883770bca 0x1c6a161c6c302e6 0x1acc44e899113c2 0xf7c15f86a285ff) (w 0xbfc3e3846b0f6e 0x1fa43d287f10ffe 0xddc16187570ffa 0x62e0b986c30316))))) (q (q (q (q (w 0x158c503890b0b15 0x1a743f987e50fea 0x194c14742c38bca 0x2b21b7c27705ff) (w 0x1274247882b05c6 0x11f435a866902e2 0x2db406e8796815b 0x12741b780ad04e2)) (q (w 0x19a42ee81710456 0x64161847d0d6a 0x5cc0c5823b0496 0x2c243aa40ad8d86) (w 0x162c0d684b70972 0x1d6c2f5856314e2 0x93c0b980ad0eb2 0x62c11d824b0032))) (q (q (w 0x2b636185e50d3a 0xd744c788e50fcd 0x1ec423587c10862 0x259c2c583df096e) (w 0x1fac3cf87ed0ac6 0x16f42f2869d015a 0x62c11d824b02e6 0x11ac06e87b6815b)) (q (w 0x25ac0838b0b0f8e 0x7dc1b7871b087e 0x177444e82270456 0x1ffc0b886b50d66) (w 0x1d5c3f487a50fe2 0x8ec1258019015a 0x660b986c30316 0x1c440c9827714e1)))) (q (q (q (w 0x10144f084e70ece 0x227433a87bd16ee 0x11f43d686b308d6 0x1f543e787d90bea) (w 0x643cd87d10e9a 0x19ea00cc1730d86 0x1dd4100819708fa 0x26e40e340ad8eb6)) (q (w 0x80405687cb08d6 0x1d6c0b88775032e 0x2b45938b18815b 0x1fb43ff87a90fea) (w 0xa42056c34d0b8a 0x19b4300807f10a2 0x11f410a84b7093a 0x1d343ea87cf02e2))) (q (q (w 0x92c056879b0fa2 0x1b0c0b98019069a 0x9a454586d88033 0x80408c89c702aa) (w 0x1c5a056c7530eda 0x2da40a7823b131a 0x1f0c235801101ba 0x1d4c35a85dd015a)) (q (w 0x92c49741738eda 0xa140c5c28d051e 0x119c3398704842b 0x227442f86c3042a) (w 0x19cc3b042718d66 0x1acc42f817304e2 0x119c38142718d86 0x22741388747042a))))))) (q (q (q (q (q (q (w 0x21aa138c1730d66 0x1fc42487650896 0xb0e142828f03be 0x21140b38a75166d) (w 0x13a411d824b04d2 0xb0c46a820103f6 0x5cc00c848b0b7a 0x180435a85dd04e2)) (q (w 0x1c0a171c6c30b76 0xb8c1618377829e 0x16ec300827102e6 0x8ec5b442c38d86) (w 0x4406e81fb83f6 0xb0c5b687610e8e 0x1b0c0b986b50bba 0x19cc361417384e2))) (q (q (w 0xd7c45c86c684e3 0xbec03f833d056e 0x217c13887610d86 0x18fc2dd86010d66) (w 0xbec5da42718d6e 0x9c43a087470eb6 0x122c359889d015a 0xed2056c1730032)) (q (w 0xadc0158021115a 0x2da425a82d90476 0x71c2da80dd02ce 0x1db43a987c308d6) (w 0x1ad432585dd0b7a 0x1fc506884884e3 0x65c100825904d2 0x1804359885f0d86)))) (q (q (q (w 0x21e43b942c38b76 0x71c433823b0496 0xb0c3ba876508d6 0x65c1008224838f) (w 0x1ddc392879d0f52 0x2b413881c70ec2 0x1b0c245801902e6 0x84051818c838f)) (q (w 0x59c25a82d9122a 0x11ac0e681d103be 0x1d1c3a5819700fe 0x180413881c70e82) (w 0x122c36185bd0b76 0x2b605681730032 0xbfa0b9c2790315 0x2b6056818b84ea))) (q (q (w 0x53c0ef89df0e35 0x16ec300807f1092 0x2b43f887710f4a 0x2274233418d8d86) (w 0x53c38d41c78d66 0x2b6056818d06de 0x7ea0c6c6730fa9 0x1d9c0c687bd171a)) (q (w 0x1acc42f86b50bba 0x1f543a686c30fa2 0x1fca056c18b015a 0x62e3fa87ef0ce2) (w 0x1dbc08881970c41 0x6362008719107a 0x23a408884330c41 0x63433887730e3a))))) (q (q (q (q (w 0x19c43d3418d8d86 0x178c12f41fb8f46 0x46423382010cb6 0x1d643b9871d11d2) (w 0x8540c6826914d2 0x17242e2818b05f6 0x172c2e481fb0b96 0x92c42a418d815a)) (q (w 0x11c40c6834d113e 0x171400c84950802 0x21820c6c0ad0b96 0x4406e898d07fa) (w 0x11ac03f81970402 0x19c43aa87c50ede 0xa1453a42158496 0x246c47e8bc284e3))) (q (q (w 0x4ac38e84270212 0x142d8831704e2 0x28cc16c84430006 0x4406e85fd02ce) (w 0x23a403f820108d6 0x1dcc3e48793114a 0x1b0c2de82150eb2 0x172c2e485c50316)) (q (w 0x122c00c80ad031a 0x2b42e485cb03f6 0xd3412487fa8257 0x6362e285cb0f2a) (w 0x4ac3fb86710ff9 0x122c2e585c9031a 0x43a095c0ad0032 0x97c30f890d0a6e)))) (q (q (q (w 0x2182087c1970222 0x2e3403f81fb8212 0x1f4c388810f0f7a 0x65c1258671131a) (w 0x59c47b410f8402 0x21bc31f890d03a2 0x100403f836d0c3e 0x1c4210ac1970f36)) (q (w 0x2e3403f827103f6 0x43c45282150f7a 0x1f5410081970f36 0x170c12487d2821f) (w 0x43c0fdc7d9069a 0x1e0c3e8874d0ece 0x6424586c30256 0x5cc0c6410f815a))) (q (q (w 0x122c00c810f015a 0x1e0c0b981fa8257 0x64056810f0256 0xf7c41240198916) (w 0x43e0a7870e815b 0x2b45bc8b7f0eb1 0x1dca095c6b50bba 0x5ce3b5876f16b2)) (q (w 0x22740cc8467143d 0x7c42bf418d8d66 0x22ac141828f03f7 0x53c0aa86be842b) (w 0x1c7456a87c88493 0x9c63b987f31002 0x200438e81091189 0x16f454942c38ee6)))))) (q (q (q (q (w 0xb8e0aa86c685b3 0xa3417fc1b514c9 0x17143fd43178496 0x104c09f436f8b96) (w 0x103c09d4379826a 0x2f410689e5083a 0xa1c0db8379017e 0x2fe23889df14c2)) (q (w 0x2a84177835d07f9 0x1b0c10288d5032e 0x7c4147826906de 0xc5c00c80bf0afe) (w 0x1fba00cc21505b2 0x277a05fc76f032e 0x634087428783f6 0x642358287040a))) (q (q (w 0x6610a82d906de 0xf641e9418d940e 0x640fd8a04842b 0x4245504019831a) (w 0x277c1a682690e22 0x6363b38a65051e 0x1d9c0cb88ab03e6 0xb660f88938850f)) (q (w 0x632177c7d31112 0xa1c3e982ef05b2 0x1f443618767032e 0x7c4093418d8032) (w 0x281c3e98275051e 0x660c680190f36 0xa42093c24516e5 0x1fc3b0418d848a)))) (q (q (q (w 0xb661228866850f 0x65c2dc40198032 0xc5e346876e85df 0xde612282750519) (w 0x264438881f10689 0x2d9c3ea4405848a 0x534388440f97ae 0x10760a787188827)) (q (w 0x16f44f9442786ba 0x292219c1f30032 0x28402980950036 0x16f414781bb1182) (w 0x10cc57640198032 0x10cc0fd80198032 0x6421981f115fe 0x7ee13b828e8033))) (q (q (w 0xa3a219c1f115d9 0x53c527443f808e 0x14de0da89fc89ff 0x163c58c85330b51) (w 0x1a74353827107be 0x8ec2dd85e50bc6 0x1a1c20e829114ca 0xa0c1b782690502)) (w 0x11b423781b50022 0x4e3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(8,117660227911766),(9,576512431094939662),(11,69292378558581835830669463462978486331),(12,1004415978279477342),(32,12765628834750780792891),(33,1139544311153205436),(35,130857655943345),(42,1071985919098314891),(44,8781650092013953073291),(46,932331444260397192),(59,14942159963120948363279),(62,11585037196439035723823),(70,95),(72,113261375783055),(73,117659959230615),(83,6368958896100940945220406138454056),(84,37783175123059703584374826),(86,38690090862204860699959352),(88,8966135548799832473746),(95,8855491099955487432747),(97,116560246309013),(99,113812742193227),(102,13208337187768711635017),(104,9187577560622870315190),(116,71939794188743398680805580),(117,129207314800838),(134,11142315338119512449041),(135,119857237205082),(141,499769),(147,16980041881),(149,41210733274190096150403140880714629167),(163,9298276025712023183453),(178,1819509228529057826),(182,13208413748962376736809),(185,7626800101776549144912080545464376),(194,1076474122610204806),(197,1053910490579599466),(198,12282364057),(204,113260167438414),(224,8781708649255543324826),(227,38689574267800754443640861),(229,846779546028187787),(233,100067437764751),(253,12550799517),(258,128653330301025),(259,34458075451054643992657938),(265,8929260061856313491623),(266,968389381894357081),(273,8781582520977380917383),(274,174245343079428345645767602044337928880162),(276,567620565943489520170244171505285888180250),(281,1089973376754573478),(283,15772401839),(292,10470162529),(296,113813010628679),(297,8966189605742276354218),(312,326709956686467539633316696790955746639919),(323,927843781712404495),(329,1071985917689413819),(338,12027736546106740891654),(339,14942313105852063088706),(349,1080992560543703119),(353,777502516148277350135245922351),(354,12027664488512367419398),(355,11693362432583058948293160898123082898457533628431),(357,1099011914909302966),(364,1499289),(365,1035941177416278150),(366,1035945575462789254),(368,8295948749117688159678454439362582),(369,102264245854266),(375,32340979549720044529565710),(376,128102769434758),(379,2028466291749516073564784185065478),(383,16711655577),(385,12175256455500821782538),(387,8781708647057862533262),(392,1094498968963571890),(394,981897982156300426),(395,8855274904080005603375),(396,1053962173263995018),(397,1053962173398212746),(400,1630361895557636173),(403,15089887045796080451618),(405,1071985919098724522),(415,10469769241),(418,9664462877),(420,73450582456316567458594962),(421,113813011087502),(422,16913465473),(428,9335115473419337556156),(432,1116971880479072335),(438,11585037213481465954351),(439,138554572284001),(443,100066027905078),(444,12550856857),(445,12470512453668838203410),(448,999917329071677587),(451,71939609680754869359984774),(454,981902380739747986),(455,1089992620221554834),(456,1089990970819895442),(457,1089990970954113170),(461,119861331779735),(466,133605831155925),(487,67103316034431699526033555),(496,136353804386393),(505,1035930179346415643),(509,1121515617918664857),(510,1080966175620202523),(514,842273747511746656),(519,242302315431179657997042149124474057187354),(520,91276076326414622486913038),(521,10469769233),(523,1053944573828915243),(524,1053963822531436699),(525,132506923581615),(526,131951865233505),(531,131951865110607),(537,16107815089),(541,123315045737123898500644930),(542,8781690634858376061063),(543,130857655943356),(545,1139532216458084546),(546,8080633257327412322444),(548,995415927595483293),(554,138553297944732),(555,8191322754810400415879),(556,1135028616293875868),(559,1040453573605990535),(560,12618090910408166268950),(562,1558296054712582203),(563,12765628837499559862301),(564,18136064262251954405949466),(571,14351864157160289263626),(575,194620672491619),(576,194621209362531),(577,194621209395299),(579,15705358563),(580,16242229475),(581,16242262243),(591,282281160218219465731658104847),(609,108211921663782136115421222),(612,7627077366491404415415201427030088),(613,32342381650910975959195695),(620,1117025214578360496),(623,517286689427102108695301729244003095109658),(628,38689574254271261716135983),(636,136905372786877),(639,131955221037153),(641,8781582520427289559175),(642,131950053400672),(651,72846562326914918312853680),(666,38690238436157450376405052),(667,16175063229),(669,76473450479736795956920521),(675,63145348290971402350547985950191345693),(676,4722888963654916227154),(690,1071959527396614286),(691,1135020364117450849),(695,13724918087124272185396),(696,1135039061318140001),(697,1080943082922696719),(702,1117027414004564156),(703,131955220938849),(714,75264598406563314047271062),(718,1121523865061097589),(719,1121528813870317752),(721,12802616916633994494044),(727,139104127246514),(728,9335169527061703000269),(733,28992077918),(742,14351864145614343323654),(743,2028404386284037923464322595741730),(744,14499438098204019736582),(745,14647012050793696149510),(746,1747451634491129890),(747,14942159955973048975366),(748,15089733908562725388294),(749,1842027226665910306),(750,3449143),(751,3481969),(752,3514655),(753,3547451),(754,27717009502),(755,1562800749489078286),(756,2547999),(758,3547423),(760,1805998429646946338),(761,3187043),(763,8228094636420488282251),(764,1040455773166624934),(766,16624574905800796888285198),(767,20335034462),(768,3547439),(770,14351864159359312551942),(771,14020088512500382261301),(772,3088695),(773,163354646046384696539016463816118745096239),(774,1974460),(775,1179673),(776,1080990361252012111),(777,3547447),(779,139104395952315),(781,3121467),(782,1612398074918617126),(784,232760536037143348928926007322),(785,14020088512500852293692),(787,9298140877039728304144),(789,124804368777350),(790,4722789852024635015190),(791,282281160255261593010564563010),(792,896342341883292443312474710090),(793,15052993570294320398402),(794,3318099),(799,3481935),(800,3514703),(801,16980541675),(803,1035908187906162790),(805,3449175),(806,1071960626975596710),(807,3514711),(808,8855364977177434046561),(809,1089974476467519665),(810,2028466291749516060052333485178886),(812,3514715),(814,1080944184179867760),(815,21140340830),(816,702641815480746012),(819,69823804979453883109982342),(820,3449191),(821,3481959),(824,16980582641),(826,3416427),(830,134702188167317),(831,104576695519583047935803407),(832,1053922586415644778),(834,309521583996834513706558095408),(835,138553096110173),(836,32342381650910976496230442),(837,9335151499467107565724),(839,287236849347309189185243791398),(840,3449203),(841,111829918476942290041921591),(844,569517707998579937309006938246),(845,657604719695413264),(847,1071975473000079495),(848,999912930287149198),(849,576509136654090295),(850,11585118278274758623261),(852,25569525854),(853,38689869442725882091987023),(854,4722789847626051567654),(855,24764219486),(856,132507124498541),(857,27918336094),(858,28186771550),(859,28455207006),(860,837771247530205330),(861,23287824478),(865,1425454),(869,4722848418613416312911),(886,16175186155),(896,4192714342501109059612010883309064809450373186),(900,1085498366912733360),(915,6604510890821396422682),(923,71938244396500788295458962),(924,1693423836756484184),(925,1040450275608486035),(930,819735405792378934),(956,71938244450550581296488618),(958,91276150149420264703877134),(959,707150362641645626),(963,9003105606939157643476),(965,299613227610234533880162320418),(981,130857454854339),(983,12550643851),(1025,783705507583754289),(1026,1117005965339533409),(1027,196819561537603),(1028,196819561537571),(1029,1360113478899417105),(1030,2941231),(1031,1058466323519676623),(1032,1117019159009239136),(1033,1117019161626460249),(1034,1117024659184681049),(1035,3449209),(1036,102261024579611),(1037,1094503917638443206),(1038,977399330331181209),(1039,4464634545523806421080),(1040,1035947773545725979),(1041,8781690632659353026761),(1042,4722911482202540408888),(1043,1080990364070625377),(1044,247613398103517356856889901090),(1045,38689869460746878073749542),(1046,4722911482203211546680),(1047,127008023109834),(1048,8781650092016101015691),(1049,71334740879529738610688140),(1050,7822351843989569159307),(1051,1058448728514674830),(1052,11142297321521979711530),(1053,1094478076094898346),(1054,8855419025868775497821),(1055,28723642462),(1056,119857237680263),(1057,133605831188693),(1058,11437499272096421175334),(1059,102814874550420),(1060,11142315338119512449038),(1061,7637848342013284106256),(1062,8965991420966902775942),(1063,13577348635934796931113),(1065,1139531662541144204),(1067,1139547611231568050),(1068,103914385932346),(1069,93693927983656080322551830),(1070,80273610948704),(1071,3416379),(1073,837749804301860922),(1074,1548472),(1075,184),(1076,8781523980780100255919),(1077,2072796),(1078,1139531116141191322),(1079,3481903),(1080,1396217593001721878),(1081,107214867234971),(1082,122060556427459),(1083,1950085030084952078),(1085,38689426680315922522431502),(1086,1540271),(1087,2072751),(1088,71939277598838493468090510),(1089,1117010367546597430),(1090,3416445),(1091,14315123807345938333762),(1092,2072752),(1093,1139547611231617208),(1094,12550865074),(1095,139100771729562),(1096,1094495120403939478),(1097,1062978718233223343),(1098,14899863727),(1099,1049460773398061206),(1100,1139547611231699122),(1101,1094504467595583658),(1102,3416411),(1104,1139547611231748312),(1105,16644055165),(1106,16644964481),(1107,136351656714294),(1108,8322285614),(1109,2072817),(1111,13060772240176380764199),(1112,13208413754460270542886),(1113,16175161539),(1114,999917324843294791),(1115,1053905541636317280),(1117,119857237196827),(1118,136354877939814),(1119,85772108693528),(1120,130857655943357),(1121,119859250946183),(1124,67103463635411935287623830),(1125,8486484158686758821927),(1126,103366643761203),(1127,38690090848697360352739384),(1128,1080981567977562198),(1129,8781650092012610896007),(1130,102265051160634),(1131,9150639005139001606187),(1133,1071983717994905774),(1134,1040453573606457486),(1135,13872496542762679066649),(1136,3416435),(1137,11142315338119445266446),(1139,1072111691360620170398830813226),(1141,842259452384034912),(1143,71939757236704607076925582),(1144,927820695659618382),(1146,1035927976296177703),(1148,8781699639858607759502),(1149,67133518578307852735244229908847984674),(1151,1080947483117101080),(1152,1049465171377447046),(1153,114852675792886373922201660),(1154,1035947225669755014),(1155,1085485721589465289),(1156,79171280035855),(1158,3481963),(1159,139104597409979),(1160,130854568714382),(1161,108203104088588605979025455),(1163,32644945066126123295170586),(1164,1630433370859986986),(1166,71032730835103358228185226),(1168,16175169711),(1169,7969898747490334834823),(1170,122060489121946),(1171,139104597278907),(1172,14020088508102268911676),(1173,1094495120404332698),(1174,1040449725315760270),(1175,1139547061408465073),(1176,9335174031210683621558),(1177,9150670557828278436040),(1178,16175055055),(1179,113259361722383),(1180,113259362263136),(1181,9298280542513307254996),(1182,113643749955257344492765209),(1183,4722789847075960176654),(1184,9187577558973267247304),(1185,309519165923766777377276010522),(1186,1085489569880162502),(1187,1507377),(1188,16040878255),(1189,2028404386284037923460473700827142),(1190,136355885326525),(1191,136352059801752),(1192,1135043461848514738),(1193,1094477526070509718),(1194,136905573728361),(1195,1094477526070542490),(1196,12550750362),(1197,9335137998014409965762),(1198,8966135555399117086874),(1199,67103352950434546278785162),(1200,114852565094406983399596124),(1201,2028471242602572963435951522136070),(1202,1094498968359362743),(1203,4612231017210527285304),(1204,4722789871818260496410),(1205,12550815898),(1206,563003285842837578),(1207,2028466290842674116885172300431366),(1208,1099011915513651410),(1209,70730351792736862400528588),(1210,16980541660),(1211,7505387856700126030729720984199195),(1212,13356005721448725102666),(1213,1121528814340202672),(1214,12765628834750780792861),(1215,16175186152),(1216,8523269556600267137170),(1217,1049435480402305164),(1218,12765709902292852490266),(1219,1080966171660509242),(1220,1099011914909311159),(1221,1085464278964977830),(1222,16980050077),(1223,4722929496601989464156),(1224,12550865053),(1225,15772401871),(1226,8781650098613438783627),(1227,42041764581562445830645806811278049468),(1228,4722789853673566847002),(1229,999917878962176135),(1230,1414163272303001629),(1231,1441849),(1232,1950088878576943126),(1233,569519521424225367597751271618),(1234,1035929081647349934),(1235,4722911475605470642232),(1236,13208413754460270772294),(1237,15772475614),(1238,1396163716999209010),(1239,589329584920792352575284904130),(1240,51686301618930709220950063),(1241,74962256325246109491986630),(1242,1121530463808970968),(1243,1139547611231781084),(1245,15772377295),(1246,9298276039463033012434),(1247,16175161566),(1248,132507124990123),(1249,1085498367919612106),(1250,1121530461929537689),(1251,4722789854223926706202),(1252,1507473),(1253,11811659833),(1254,38689094629935189986861085),(1255,1040450275608510671),(1256,136905573990583),(1257,133605831123122),(1258,16175128798),(1259,71939720343215909902057670),(1260,15503966415),(1262,1071978770997559371),(1263,1441949),(1264,12765709907790410670109),(1265,13208332681419566997542),(1266,9298276039462093471922),(1267,8855491110951476633678),(1268,38689094629935189449990173),(1269,12618523288958145331287),(1270,1441853),(1271,4722929496601049923644),(1272,1540153),(1274,139104396075184),(1275,130857656139978),(1276,12617908281),(1277,8966189605742276296870),(1279,1540279456911474743),(1280,2535600816102142132265419658395682),(1281,1507389),(1282,1532080),(1283,1974459),(1284,129207784661199),(1285,12617965721),(1286,1540145),(1287,1139532215182966941),(1288,1139543212849725660),(1289,139103993348271),(1290,133606435250378),(1291,73148203422957272563351750),(1292,1085494518957662409),(1293,7343118714436594789648017815846982),(1294,16174776465),(1295,1080949678986092572),(1296,9187550532427432255689),(1297,601709892007970333899510874306),(1298,7627107077052457967525339046019156),(1299,1139544311555875029),(1300,16174743697),(1301,923349533773119624),(1302,9003105614084372316335),(1303,8523395679932775022793),(1304,15973703895),(1305,1071983720075436198),(1306,139100771664026),(1307,76473524199153047258488986),(1308,601710194387062244390360170690),(1309,8523395679932774531207),(1310,8929066404872709161106),(1311,1941680),(1312,73148203431966121018425546),(1313,1080977172749623354),(1314,6369280803736230665563365718851643),(1316,16617195862012337906097615701350211602),(1317,1094503914685292727),(1318,130857655886011),(1320,72539681625894416395173928),(1321,1062978719844131005),(1322,1094477526137757862),(1323,8781695141208057626798),(1324,69520872399639044158505094),(1325,1121515618656944322),(1326,1121523315976560841),(1327,130857656139851),(1328,1507485),(1329,16711393433),(1330,16711549081),(1331,1080983763846643791),(1333,136904768684185),(1334,139104060407965),(1336,1089974476467519658),(1337,1090000867967975594),(1339,12550865072),(1341,67103463572353292891824282),(1342,8929206035155875651785),(1343,995415378108162204),(1344,139100771729578),(1346,16711647415),(1347,1071978770998018063),(1348,121510599155912),(1349,1540241),(1350,4722789871818260430907),(1351,8966117537701804040339),(1352,1121529913046393045),(1354,74962256325246109492125894),(1355,15200693644017212915800),(1357,73449401725068866288173190),(1358,1080983771161567322),(1359,16980517096),(1360,4722789854223926640666),(1361,139104597016753),(1362,12617973809),(1363,1612413468148555814),(1364,2535600817311215543854183844479010),(1365,104575551798932480008347677),(1366,74962367014719950362837190),(1367,116009685147786),(1369,131953610326070),(1370,9150634525731852050582),(1372,114852675792881974466011165),(1373,34458075451054643992657947),(1374,15089733922307694616582),(1375,986391685037899933),(1376,103366643761299),(1377,1085498363825438862),(1378,71939277553795349765021835),(1379,1071977121730609294),(1380,16175055023),(1381,15973671119),(1382,130853629116558),(1383,1286289),(1384,16980345009),(1385,120956816408724),(1386,94905289007702009469853725),(1387,8523350638987960705218),(1389,132506722099345),(1390,999912930018713742),(1391,837755298839748666),(1392,16175161520),(1393,1071983720075411495),(1395,623997044361407791259610415304),(1396,224308023312483),(1397,34458149445222360280268834),(1398,16107815056),(1399,1080992560543703057),(1401,1053921484756230223),(1403,9298248963432396005392),(1404,16175194339),(1405,1139547611231781052),(1406,927825092631789585),(1407,131955220938848),(1408,130307094601894),(1409,111225898316026438285582384),(1411,1896078671618916402),(1413,104576031423286146071388186),(1414,13355929156955920621615),(1415,1094503917571219657),(1416,981896331680506002),(1418,136904768684215),(1419,117657945710681),(1420,16912711804),(1421,576949579732942313738684973250),(1422,1080947479962837016),(1423,16980050095),(1424,1071953480082833547),(1425,589330189051624733917454647434),(1426,15503966383),(1427,136901748301977),(1428,109411071762566),(1429,13208386729564038815782),(1430,129207314800782),(1432,224308023345251),(1433,9298194954321929101383),(1434,132506990280879),(1435,9150666055327894225062),(1436,9298276032309361516649),(1437,14430101679),(1438,9150675058121249792105),(1439,1071977121730117771),(1442,139104396099760),(1443,132506990764208),(1444,9298276039463032807607),(1446,16174997711),(1448,9298249016208954138736),(1449,9150566931049000927325),(1450,8043694750228364476572),(1451,5111783788315420822729688700616904),(1452,113643749955257346237980728),(1453,1094498966211616915),(1454,986403781008244890),(1455,1099011914909573335),(1456,102815746990234),(1457,1071985919098495146),(1458,4612231017210527318076),(1459,4929066279031579845472555744329754),(1460,11437499272096421175318),(1461,4722789864670293966862),(1463,8486430115490425069607),(1464,119857236893723),(1466,1139547611231748280),(1467,981897975645864011),(1468,9150620988537844391975),(1469,233104854622302),(1471,1396163716999208998),(1472,11437247068317056942099),(1474,1819518574713430050),(1475,3506304),(1476,113256140496911),(1481,109412398870107956040917039),(1482,102266796662923),(1483,12617900177),(1484,138555110088899),(1485,133603213631627),(1486,1099011913835569335),(1487,15905988750),(1488,9150666055327894224935),(1490,767614100285683728870908674075),(1491,15089981642828732096546),(1493,4612194984015730294826),(1495,2454419175439955638654474631176226),(1500,126456052375695),(1501,72846562317888475188551850),(1502,1396207697397170198),(1503,1433757),(1506,1085498367583789232),(1508,846774047262064788),(1509,74961296707188076745490488),(1512,104575662488404121520398365),(1514,1139547611231649980),(1515,38689869402176441069002778),(1518,8892393589807288295564),(1520,2454419169999088397544950591578122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573160,get4 s2573160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c08c85c31541 0x1d9c3e987bd0fb2 0x14dc14182710fa2 0x6423686c304d2) (w 0x1b7a29bc60d04e3 0x1584056c0ad02aa 0x22940dc81f10b66 0x2634147823b0496)) (q (w 0x53c35f45818022 0x107414781f106ce 0x64237858106cf 0x21da20ec53704e2) (w 0x229436985bb00da 0xa3c12581f103be 0x7c43694581931a 0x536388814d051e))) (q (q (w 0x1f443b381970b02 0x14dc13886c3083a 0x212458182c6883b 0x1b0436886df09fa) (w 0x1b6436386c50d92 0x16ec30086e10db6 0x5541b786b70bbe 0xa3c12581df03e2)) (q (w 0x11bc0088335051a 0x92c4a842c788da 0x7dc10087d5051a 0x170c5d5822508f6) (w 0x1d9c3e987d9032e 0x1ca43c087d10e9a 0x14dc20e82c70f9a 0x9c600c86c304e2)))) (q (q (q (w 0x1bb2163c1f313e9 0x103a20ec2710b7a 0x226c095440f8e4e 0x6e42d985610afa) (w 0x554368412b835a 0x4ae095828e8a6f 0xbd4215865908c9 0x1ef4023886b107e)) (q (w 0x11b42de812b0ece 0x2294237828f0022 0xa34125823b0d86 0x107400c82710506) (w 0x11940aa86268257 0xbd417185370cb2 0x20fc2de81f1008e 0x7c448481488afb))) (q (q (w 0x1d9c3de80dd0232 0x20fc2f0857d0e9a 0xa3c12588a50022 0x11b41408011851a) (w 0x9c400c846f0d86 0x2822bec12b083a 0x6d40dd88c10686 0x15f413885bd0492)) (q (w 0x170c20743438032 0x1f4c3de87d91176 0x10741a1874d0ece 0x11b4095857d0d0e) (w 0x421a1c2690032 0x4ac1a1846d08de 0x1b0c00c8271083a 0x2342095ca070023))))) (q (q (q (q (w 0x16cc2b0846f015a 0x229411d81b903e2 0x9e4593899103f6 0x2b413c8366815b) (w 0x2b645580110032 0x6b4138c8cd0c59 0x26440fd88a50476 0x1eb406e814d164e)) (q (w 0x9e445580ad0e9a 0x2b6008801908de 0x23444d681550d89 0x6b40f8826103ee) (w 0x7ec11d86b50bba 0x11bc00882751322 0x4ac056836f0032 0x4ac008827506ce))) (q (q (w 0x5360f88a048257 0x8ec0d685c304e1 0x281c146828f0fa6 0x1eb43ec80dd04ea) (w 0x44056812b0e9a 0x1b4a008c01908de 0x55436d40ad8826 0x49e09380108257)) (q (w 0x922138c24514c1 0x4412282711392 0xd9e0aa86e08687 0x1a942a381f70451) (w 0x9bc42f889d110a 0x101414842298d66 0x1a1c12282290ece 0x1f6413887111176)))) (q (q (q (w 0xd0c008846d0f7a 0xd1200cc019024e 0x9c438882451452 0x1f6400c85c30fa6) (w 0x4600881270686 0x5540a981f10d79 0x53c3714019851e 0x4400c412782a6)) (q (w 0xfb440040198386 0xa0409342298dfa 0x6600c81c30022 0x9c637e814b0e3d) (w 0xd0e0aa81530d79 0x55e37b81570e31 0xd163d489e70b51 0x10160f881f30afd))) (q (q (w 0x1622207c9df0e2d 0x1ad440b898f0a66 0x1076308879e8827 0x151e2df8af91691) (w 0x25ca2bec2751495 0x16062c182b3074e 0xa0414581b70279 0x163e1408bc88b0f)) (q (w 0x1f2a2ccc4ad07ad 0x121a2d4c7750232 0x254c1238b490956 0x1fca2dac209046a) (w 0xc3c41742c38586 0x1fec4b387f68b73 0x1dd40cb87f48bd7 0x235c05487f88beb)))))) (q (q (q (q (q (w 0x20043fe87eb0fe6 0x184640287f88153 0xf522f5c5eb0ff1 0x7cc2a1462785a2) (w 0x19c455a8a9e8cdb 0xd42339c5bf0a3a 0x2b7c3b246778a52 0x19ee0d6828e8cf3)) (q (w 0x2eac356847b1741 0x42c3b2468d832e 0x197c161410b8e0a 0x269410982328cbf) (w 0x1af449a8afc8427 0x1a962b189028467 0x91400c8acf0465 0x23fa119c15310ce))) (q (q (w 0x219c1228233159e 0x7cc570423382a6 0x91411981268d7b 0x13f44c7423390ce) (w 0x16fc25589508dc7 0xa3a255c20914aa 0x2e640074405880a 0xa0430646e5848e)) (q (w 0x106619484188e1f 0x2e12008c45b0021 0x11b4477445b82ba 0x1d2628e8bc48e43) (w 0x2f42183c525060d 0x14b4281474f88ba 0x1d462e38b028a07 0x29ea2e7c1610b9d)))) (q (q (q (w 0x5844a54757924a 0x14d62e285348eb3 0x2daa3b4c51f0a7d 0x1ce4380477188c6) (w 0x5e22e80168e03 0x2c2a390c5250e41 0x117429a446388c6 0x5e2e2801688bb)) (q (w 0x29a29ac4fd0fa1 0x158427d85b304d2 0x207c0b58751134e 0x1e6c29487cf1022) (w 0x21bc2f1884900e2 0x179435b85bb0d06 0x1f343eb81970d5a 0x1f444c98938814f))) (q (q (w 0x1b4c0e18803014e 0x26fc4c98afe814f 0x1e5e15085568f2b 0x65c05f81e30db1) (w 0x13f435787508f4b 0x2b04090800e8d5f 0x259c59c47b192b2 0x54435f47b7934e)) (q (w 0x1ee60a587188d7f 0x219a3e3c277157d 0x1f641f089670476 0x1afa3f4c7d70faa) (w 0x1fa235fc8bf0296 0x21923f4c2d90466 0x1fa4123ca85048e 0x1b6c0a886f68fd3))))) (q (q (q (q (w 0x1fa4497828e82a3 0x2a123f8c7e90506 0x1fa63f487f10506 0x1a323f8c1ad1075) (w 0x1f4440889390a52 0x1d9c0f88795134e 0x1f5c3ec87d307c2 0x123457543e183be)) (q (w 0x13f45c9884f0c0e 0x9143f883e08d1b 0x1fa4147828d0476 0x1a343e843e18466) (w 0x15744f582388f2b 0xf8630683e08473 0x15763e884e90ecd 0x1fc63b784e90fdd))) (q (q (w 0x1b9a3fbc1b507c1 0xa0438282450296 0xf843fb829104ea 0x1f4458b86849007) (w 0x1e52342c7cf0fae 0x1a1424a87d70e52 0x19d42f286a70d06 0x8ec2a282330d66)) (q (w 0x1fa4401828104e2 0xf843fb8291048a 0x2fc1fe825c84e3 0x217c134828104e2) (w 0xf8413a88030d66 0x2ac246820684e3 0x65c12e8b930c0e 0x2ae21fec4fd09d2)))) (q (q (q (w 0x131450082a70882 0x15b42b589a702ca 0x103c37a893d07ca 0x1ecc39687890fba) (w 0x1794353869d07fa 0xff6359867510be 0x103e13a82810cbd 0x13a412e82191575)) (q (w 0x1fd42fa86fd127a 0x103c1fe87e30f76 0x9a42a2822103c2 0x179434e82450476) (w 0xa4413a86b310be 0x81a10cc7e907c2 0x15b405589a7031e 0x1bdc49e825d07ca))) (q (q (w 0x1ed43ef80bf0fe2 0x9c410c87f90ff6 0x1794359869d10be 0x9a42a282211006) (w 0xa4413a82450476 0x2ae3f483e10fee 0x81e58b8811134d 0x91411d82330fae)) (q (w 0x2ac4d587f70522 0x81e11d82068433 0x17341bd82fd13d1 0x32406786350882) (w 0xec40b285d514a2 0x12fc2b6856b076a 0x269c412864b0982 0xf9415f86b50e32))))))) (q (q (q (q (q (q (w 0x1bdc3f387a30502 0x1e3439787df0ede 0x8643fc87fb0f6a 0x9d405589ab1326) (w 0x1fdc148823b048a 0x2ae1f087e90a8a 0x8e2064c86507c1 0x7dc2b086ad02ce)) (q (w 0x2c5c2ae8bcb032e 0x192c3eb87ad0fa2 0x2aec55040cf8d6a 0x65c4d3818f0ada) (w 0x2c5c2ae80cf1796 0x1f5c3e687d90fa2 0x15141198221090e 0x26fc2a383e104d2))) (q (q (w 0x8ec40187e90156 0x2ac4ea80c9048a 0x9e433d883a8157 0x2c5c0f880a68193) (w 0xa3c3eb87d30ece 0x1fa42a285bf0192 0xa3412282210466 0x22ac05582830156)) (q (w 0x14ac59b40a78156 0xf7c3b340ab82ee 0x29343bc40cf8ec6 0x2cf20c7c5270352) (w 0x1b0a10cc9a70f6e 0x281211cc0a71592 0x924056425d83ce 0x9c629384f0815b)))) (q (q (q (w 0x2cd210cc2190bd5 0x79c14843e1837a 0xa4410387d687cb 0x204427e853903be) (w 0x81e2f286830fa2 0x1b0c1038bbf024d 0x54c37e4207814e 0x8dc10387d907fb)) (q (w 0x1b6a103c0a70d86 0x1f4c0ac8157159e 0x56610381578dee 0xa3a103c7b90ded) (w 0x5dc295840f8c9a 0x9141f2417783ce 0x29c361817702b2 0x1abc3e840a78472))) (q (q (w 0x1f3c3eb81598fb2 0x1f420bbc2330fa6 0x1f543e987d90d4a 0x158c408882c8473) (w 0xcfc37844418fb2 0xa3413b8233067f 0x1f4c22087d6891b 0x123411d84418faa)) (q (w 0x2542246c6c30466 0x12342be8209090e 0xb1212ec37904ba 0x79c10942c58c72) (w 0x1b0a109c29104ba 0x5de0ef81e702ee 0x158c37c83ed0881 0x179434e858b0432))))) (q (q (q (q (w 0xde4114844086f3 0x8ec10c82450972 0x86440988150426 0x84e10982450476) (w 0xc841cc85691051 0xc861378ab90b4a 0x12ec19089df0e39 0x1f843c88731097a)) (q (w 0x1794353847d09fa 0x75a190cb7b121a 0xcdc0b387a70a5a 0x64c190849d0936) (w 0x19ac48684e309c2 0x2a45bd84fd08fa 0x1fe43f587730fe6 0x5dc10987fd1002))) (q (q (w 0x251c3a840a984ba 0x280c473417789fa 0x84e3ba85f5128e 0x84c0bb82330fa1) (w 0x5de2f286830b76 0x9740bb83e50d85 0x1a340f386c282ef 0x1a9c148872b0a8a)) (q (w 0x2dec2f285df121a 0x5dc3f6876b0fca 0x2d7a0bbc0a904ba 0x16943e082138ac2) (w 0xc861378ab90872 0x1b0c501819711cd 0x16ec3f781df03ce 0x9740bb82910ede)))) (q (q (q (w 0x1dac34687e482ef 0x19d40ac872b0fda 0x179435986830d4e 0x9740f386c30466) (w 0x5660ef80a90a8a 0x9a449482810d0d 0x162c2b08b5f051e 0x29c2f2869d0d4e)) (q (w 0x5dc11d80a9090e 0x1f4219bc4b902b2 0xcdc37a88cf07da 0xcde0bb82450476) (w 0x233c114c2290fb1 0x5dc122823b066e 0xc844ef871482ef 0x1f9427e85e50d4e))) (q (q (w 0x29c0bb87ed0ed6 0x564054825d090e 0xe14296858082b3 0x1f120bbcb5f1462) (w 0x13a456a81f70622 0x137c550432184de 0x5dc3e284390222 0x1fec13783210e7a)) (q (w 0x1a9c2dd85e30fde 0x5de359889d0bca 0x77c0f3810d0d85 0xa0456786db051e) (w 0x16ec30081770e32 0x29c0ac87ef0ede 0x436054825d090e 0x2ae42d2821316a5)))))) (q (q (q (q (q (w 0x1ab20acc71d04de 0x1b0c46b8b93092e 0xa3c0ef81e70a72 0x243435381590502) (w 0x29c5bd85e50bbe 0x1fe43f984fd0ee6 0x2a408687eb1002 0x1102054c25d090e)) (q (w 0x436433823b0466 0xd0419e88b10f3d 0x13cc1ea82f5056e 0x6f403581670462) (w 0x67c14781d903ae 0x434361852703ce 0x12245bd863f0cd6 0x29c054821907b2))) (q (q (w 0x86440a88670476 0x43643382450476 0x1fec3ff82290f6d 0x219c122823b021a) (w 0x198c0b584c2821b 0x15b431982a70bb6 0x19ac34e83570b16 0x2dec2f283ef07d2)) (q (w 0x1e6c3c08729119e 0x1f3c3e686f11022 0x1514122823b09ba 0x1b0c11988671326) (w 0x1f4c054810d046e 0x2a411b86c30466 0x8dc36182330fb2 0x79c145410d8152)))) (q (q (q (w 0x5ae5df86c282b3 0x52c37d41778466 0x43438e8867048a 0x84c56783608427) (w 0x4343fc89930f4e 0x1aa411c40a98152 0x1f64388876704de 0x38c5cd86e4821b)) (q (w 0x16fc2da84ab01ca 0xe1421040e39356 0x245c215868705ea 0x9bc08484fd1286) (w 0x84e38887670fa2 0x1afa10cc26f1339 0x8a60a68867048a 0x8a436182330219))) (q (q (w 0x1f4a086c0a91356 0x1b0c11987d90426 0x29c08689ab01c6 0x29e0548b250152) (w 0x24e2071ca2f0569 0x1b0c054823313b2 0x2b3c433824502a2 0x29e0548b25014e)) (q (w 0x29c39f82330fad 0x1c42053c0a9164a 0xb64378814b0e1e 0x2a636180a70466) (w 0x2a2086c18d0de1 0xdb2053c0a71592 0x7c430740a983ee 0x914119828f0de2))))) (q (q (q (q (w 0x29c14186c310ce 0x9a40c9825882a3 0x1ed41ef87d2831b 0x33c3b942138ff2) (w 0x29c43f8150819f 0xa3c064892e814f 0xa0c54540c984f2 0x6060c0895282a3)) (q (w 0x202440f8aa90ea1 0x179434184b9100e 0x1d5a114c6b50cd2 0x21b415a42318246) (w 0x7a42bf42398592 0xb66225842284bb 0xd4a190c0350139 0x142c49043378a3e))) (q (q (w 0xb9c17581008683 0x2de05b8b5a8203 0x1e2a1b0c84308a1 0x15b42b58985063e) (w 0x1acc41289a7113a 0xde60438350863f 0x12221ccc51f1329 0x149439089f705aa)) (q (w 0x66c0ee43e9861a 0xfb620f834a83bb 0x157a1f7c02d07a9 0xa741e644218712) (w 0x18ac2fc44238542 0x1106168873b12be 0xd2a246caa50a71 0x2d5c4a04497882a)))) (q (q (q (w 0x12f60d38a588957 0xa8c150800d0161 0x13060d5800e897f 0x1fea261c08d0bc9) (w 0x118a26fc5c70b82 0x8c1ea44f38d76 0x170c3fc4539804e 0x46420445478b82)) (q (w 0x2bcc3e8455d811a 0xd0c30786f08ad3 0x15b603f887a8687 0x15f604687530fca) (w 0x2342c0c11909e5 0x15c62b887d88b6b 0x234088826f0c41 0x118c12a89288bbf))) (q (q (w 0x243432c86a709ca 0x170c5bd883f0bca 0x95617d808d09fa 0x1d9a020c0410f89) (w 0x1c9c5b344e586ba 0xac422845eb811a 0x4642f54607855e 0x2340b8893e8c43)) (q (w 0x121419783608c73 0x13cc3e843619472 0x2872279c08d0f36 0x10ac36685eb04d2) (w 0x118c50e86d88c9b 0x1acc2f5889d04d2 0x193404681190856 0x46421584f302aa)))))))) (q (q (q (q (q (q (q (w 0x193635d855c89e7 0x1c3c22a465f86d2 0x1a3619789328d0b 0x23411983410d85) (w 0xca402387088683 0x1405986988d4b 0x1a641a0820c8d33 0x65c31c43418ab6)) (q (w 0x260a354c74b00fe 0xcbc0fa854314ca 0x1a6410645438662 0xe741d3855b13a2) (w 0x1abe54e87bc8d5b 0x9be13781110bd5 0x1b0c0aa8b970d99 0xda42ab847b161a))) (q (q (w 0x263c13485610aba 0x1e6c4f387a1068a 0x1acc4428675113a 0x1f421a2c08d0a8e) (w 0x95402046bf8576 0x22741a286bf04ab 0x10ac04685470d66 0xd743de43458d0a)) (q (w 0xd1435746bf8f8a 0xe2410643458d0a 0x268c1b4855c8dcb 0x1acc44e86070856) (w 0x1a142a3834506c2 0xbd421f46f5811a 0x10ac2f5840b04d2 0x2342a386b3113a)))) (q (q (q (w 0x1c9e0a986ea8df3 0x46437c47318f36 0x1a141a286f50b7a 0x2340bb87ce868b) (w 0x1bd634286ae82ef 0x2cc35c4345868a 0x13f42d184628d73 0x1be642f80168b47)) (q (w 0x1cee2cb84a50aad 0x11ec2f180a90ab1 0xbec23184cb0cb6 0x2b3c1a140a98232) (w 0x1e8c56788f08997 0x16d42b4473d8f36 0x11541b0873d159e 0x15622b4c6850856))) (q (q (w 0x1cfe4e885570dca 0xda43a5c08d0c99 0x16d42be47639346 0x2efc14786c303be) (w 0x1cf426b8b150502 0x135c140843e89af 0xad419487630b7a 0x15a422a86070d5a)) (q (w 0xd14342824f0856 0xd142e28504868b 0x1a142b886f50d0a 0x135e26f8800868b) (w 0x1f5a26fc5350fa5 0x10ac546453586ba 0x2343cd87d105f6 0x15c62a183428ad3))))) (q (q (q (q (w 0x170c45187d307f2 0xe8c22887bd0ad2 0x156c23b82e08ad3 0xda41b288870c66) (w 0x15742b0856b0602 0x1e8c44e841308ca 0x1e843a384f30d66 0x1e743bb87250f4e)) (q (w 0xe8c0538451063a 0xd141ec85690b8a 0x13ca170c08d0856 0xc061a285690b8a) (w 0xd7444e82550fdd 0x95604685c50d66 0xd142b482e10602 0x7d426c42e18856))) (q (q (w 0xd743e281550da2 0xcbc30382e10f32 0xd142b483a308a2 0x1c9c2b8825485c3) (w 0x15a41d184510856 0x54c377425587f2 0xb841fc82550603 0x56a12ac3450ad2)) (q (w 0x17bc23b814900de 0x11ec0b685f10baa 0x9b417e8369137a 0x188408c84650aba) (w 0x1ad444e85e10cd2 0x1f5c3a686b3107e 0x1e04394879b0f9e 0x29c07787bd0f9a)))) (q (q (q (w 0x1e8a037c08d069a 0xa240ef81f50452 0x1b3418f823b047e 0x1ddc2f5815504d2) (w 0x1d1c04681190e4a 0x522077c7a70f3e 0xbf419c831f17c2 0x46400b846504da)) (q (w 0x1cbc3c687e70eaa 0x3bc1ae87f90fbe 0x1784359889d10be 0x24cc54e808d107e) (w 0xffc1a680a700de 0x5e046813107b2 0x1fc05081ed0d85 0x1784307814900d6))) (q (q (w 0x4643a680cb107e 0x1bc41988247011a 0x170c2b887d280df 0xfe43de879b00de) (w 0xcbc12a8361002e 0xe8c22a860708a2 0x1bda037c42b068a 0x26fc077c35d02a6)) (q (w 0x5c03783f90e4e 0x181c228832f06c2 0x10ac1a283a308aa 0x2efc008401784aa) (w 0x5c303845507fe 0x1fba00bc3450746 0xbec4bc40418082 0xfe4265845480df)))))) (q (q (q (q (q (w 0x1c9a00bc345002e 0x24cc3fd415b81de 0x1fd20b6c36106ba 0x2343d487cb0b02) (w 0x1ea4215834d02da 0xcbc00b87d90c0e 0x5b61a283a308a2 0x1f640b683f907f9)) (q (w 0x115a00bc345002e 0xd74388416d859e 0x227423181110e32 0x1c2a088c08d0d66) (w 0x8a63cd87990e9e 0x9563e88b7708c9 0xb3e05880b30abd 0x1aec12a42e187a2))) (q (q (w 0x37c07f4255811a 0x289c229431f817a 0xce651c8485065e 0x28e42d5865f12e1) (w 0xd1604680170856 0x1c421fec2af14fd 0x8a2209c08d139a 0x20fc32c8aab143e)) (q (w 0x1ae442b4229811a 0x1cec1e94465878e 0x1ef4054879a89e7 0x2a43f745698fa2) (w 0x62a2b8c7c50f46 0x1f242e487a70152 0x29c2bec5690b92 0x156429785a1041a)))) (q (q (q (w 0x275424385570712 0x5c1278ac90d86 0x1e6a2c0c08d0856 0x16d645287d10222) (w 0xf442ad80df0419 0xe74141868a8bd7 0x10ac2b481270bd6 0x17be04680a7049e)) (q (w 0x16fc4d186e51459 0x29c2f786c3164a 0x5c2c0824f114a 0x65c34445ef811a) (w 0x1e9c2e387a28be3 0x1fcc2e387ee8c1f 0x1f242e387c48c43 0x28b437285568cbf))) (q (q (w 0x1a2659285bf090e 0x156c2f580b301cd 0x4a2f5c3d11336 0x1d2c3cc8b7100fe) (w 0x2a43e44013811a 0x4c2e3860f0c42 0x121c16683d5018a 0xda41c4820d0ab2)) (q (w 0x1a2436185710bd6 0x38c2434013849e 0xac415785570153 0x178c4f6825a81c7) (w 0x10ac08c855d0cb6 0x11ec2f886c28ae3 0x15c22f5c559145a 0x7dc12d82691546))))) (q (q (q (q (w 0x157432d85e30bd6 0x38c1b4865f0232 0x29c2df860f0c42 0x10ac2c085ef0026) (w 0x1f02009c08d002e 0x15743cc87c30d52 0x15c6046883f0cb2 0x18ac0278b9f0afd)) (q (w 0x93407a8457026a 0xf540df844f0512 0x8342ac8487059a 0x16cc50780e30712) (w 0x1b0c1428aa30ad2 0x4c45280a70d12 0x10ac12780170b02 0x17243d34013811a))) (q (q (w 0x7d405640e38f36 0x5c00985ab09b2 0x444102445787fa 0x44645285b50332) (w 0x444087c10f0f79 0xb82088c4570856 0x17243e840a98152 0x93c361819711ae)) (q (w 0x1f242e487bc88af 0x17ec44e855d0ad3 0x1fc0b8845703a2 0x15c445e80e3114e) (w 0x15c65648a190d86 0x1606046864d0f31 0x1afc04688a50c99 0x15c42c0c8a50b02)))) (q (q (q (w 0x10ac05483690aa2 0x283c2278579049e 0x2a600980170222 0x15c650c8b1b0cd9) (w 0x2342ae81190bcd 0x1fc2b883690ad2 0x2b243618673018a 0x16fc45280e315f2)) (q (w 0x44450780a9014e 0x5c21580130b56 0xa41c34013811a 0x12141668a3307aa) (w 0x8a420940a98a46 0x268c1b486af114a 0x10ac4df83fd0672 0xad2071c0170026))) (q (q (w 0x141c28d89970a76 0x1e8c4d4879e8223 0x4640a4807f0f4e 0x20fc35a85e10cd2) (w 0xadc23d86af011a 0xf441e682e1018a 0x444452824f0d86 0x113414282b50152)) (q (w 0x5c11b80e3089e 0xda42c040a98026 0x113414281110152 0x4c21580e3089e) (w 0x26fc45240a9802e 0x23400980a9014e 0x2a6093833e8027 0x2a2071c87f002d))))))) (q (q (q (q (q (q (w 0x4c07181118022 0xcfe5cb83428453 0x21fc283c011129d 0x5c1148013050a) (w 0x15a611987bc8a77 0x2d122b8c245163d 0x6412a457983de 0x15e4361842b0b03)) (q (w 0x23400b80130b7a 0x14fc0fa83428b6b 0x10ac2da857d0b56 0x1b0c2978a0b0b42) (w 0xa142de853b0af2 0x15a400b80130452 0x5c2bc86c3058e 0x23429d80130b7a))) (q (q (w 0x38c2c086c28ad3 0x4c2b488a50856 0x282c19f40e3811a 0x233a2bcc017050a) (w 0x17b411d814901e2 0xd140bb85bb051a 0x1f4c378811900fe 0x1b0c00c87d70f36)) (q (w 0xa1450580e30af2 0x229400b853b0452 0x1abc04680130ad2 0x11941e940138ad2) (w 0x129415a839d079a 0x2bec243832f09a2 0x165c39f82830c86 0x93c00985751116)))) (q (q (q (w 0xce43464013802e 0x10ac12a40e387fa 0xcbc0f984d881e3 0x4c1d183fd08a6) (w 0xad41768a9e82ef 0x4c1d18177089e 0x22940784229802e 0x113c07140f18452)) (q (w 0x11ec06640e392b6 0x1a7433485570e02 0x179435a8561072e 0x204418e8369103e) (w 0xce422984130f9e 0xf642d085450856 0x22943c087d70746 0x3c43cd80e30fa6))) (q (q (w 0x33604680170026 0x1a0c2d984fb0919 0x233c2f285610476 0x2c3c3e78811103e) (w 0x1f4c0668285141e 0x3c43eb80e3114a 0x23400b801307b2 0x3340bb84fe819b)) (q (w 0xa1450e834281c7 0x113c40e801701c6 0x56c00980e3002e 0x4c071844f103a) (w 0x43c066c0cd002e 0x1bbc0a987bc81c7 0x4c071844f103a 0x2a2066c0cd002e))))) (q (q (q (q (w 0x283c00980cd07f2 0x5c00980cd07ea 0xaac15684508027 0x282c19f86c2802f) (w 0x5c2d687830466 0xa8c15084bf0aae 0x4e046824f0026 0x18c2066c5831311)) (q (w 0x1b8c36586750ac2 0x602071c2fb0d66 0x25a2078c95307de 0x234071415b820e) (w 0x5de2a384d681c7 0x1ea438f897d0fe9 0x8a603f86388303 0x27ba038c0710c71))) (q (q (w 0x72c54d4255811a 0xce604685fe85db 0x3a19fc19b04c9 0xfbe0908345823a) (w 0x104e0bd80e512a5 0x11963b086cb0ed9 0x2343e7856d0e99 0xe6e1cd8594891b)) (q (w 0x12963cd85c50f51 0x1d84268c4e50edd 0x1e844f384e289af 0x5e425a44e58f52) (w 0xbb227dc52b05ae 0x1f620e5c1cb068a 0x68442642ed89be 0xd161f7826304ca)))) (q (q (q (w 0xe6e104839b12c9 0x1db43ba80e30edd 0xd12071c1770ec2 0x136c259434584ee) (w 0x9dc0e582d702f2 0x38a1f7c52b09ae 0x10ac0098685068a 0x3841ff434588aa)) (q (w 0xffe4cd83d70746 0xda4215817702b5 0x23430382d707fe 0xffe33d826482b7) (w 0x4c071827702b6 0xd1434284550856 0x9dc1a284130a0e 0x10ac30383ef01c6))) (q (q (w 0x1abc34284550026 0x2c9c26540e38d0a 0x4c071815b89ae 0x1192071c68508aa) (w 0xcfa1a2c1770856 0x1acc44e8409020e 0xcfe046827702ee 0xfbe5b78ba50e8d)) (q (w 0x1fc3f286390ea5 0x64c0fb83ef0d96 0x1024083826504c6 0x1adc44e85dd10de) (w 0x33436186b30d6a 0x10ac1a28277067e 0x1a140bb84550026 0x121c42189bd06d2)))))) (q (q (q (q (q (w 0x1a14357808d01c6 0x1154009815a81c7 0xd02071c0e30d0a 0x1d9c1ce83a70746) (w 0x1c24228860706c2 0x38c293801303de 0x56e009876109a2 0x4419fc1530dcd)) (q (w 0x1d9c1ce83a31346 0xcbc49989868683 0xd843b3834108a2 0x4c3b0815b0c0e) (w 0xca4449415b81c6 0x9dc3bc4341865e 0x11540d4852703ce 0x268a1a2c15b01c6))) (q (q (w 0x26fa1d1c39d0746 0x56c22a82770a0e 0x25421f7c0e3068a 0x2792133c26709d6) (w 0x98c083840906d2 0x2341d182770856 0x12340aa86d684c7 0x17741138b6f02e2)) (q (w 0x7c4559808d0d6a 0x2644147823b03be 0x1acc44e826303ee 0x2343618277069a) (w 0x38c1b083ef0c0e 0x98e1a2845502b6 0x441f7c277129d 0xd140ad845504c6)))) (q (q (q (w 0x13ac099883a84c7 0x334194829304ce 0x181c22a83a308a2 0x33610480e306c2) (w 0x99e1ce83a71739 0x334149c5bd0525 0x38c13384510652 0x2502066c15b04c6)) (q (w 0x26c20adc9a30aa2 0x1c2427a86c303be 0xca4197851b1592 0x1d9c2e28987011a) (w 0x1d843ba876b0e82 0xd841d184510026 0x1f4a131c0e30c0e 0x283424640ef81de))) (q (q (w 0x9dc39880ef06ba 0xdbc28287d881df 0x26fc36180ef068b 0x115411b8263164e) (w 0x98e0718361019a 0x114452d83a71281 0x296c356436f8c0e 0xd8430380cd08a2)) (q (w 0x1c436143a381c6 0x1c242a181ef0d8e 0xca427a8193130e 0x1d9c2e283a3065e) (w 0x1d843ba876b0e82 0x38c1b080cd0026 0x1b0a038c2630b7a 0xd141b7834101de))))) (q (q (q (q (w 0x11540388b270e1e 0x1c60718361019a 0x270a077c51b0d49 0xf4c16d8003062a) (w 0xe9c2cd855b045e 0x142c0778451073a 0x296a117c51b0c0e 0xd84066822f01de)) (q (w 0x1d9c521807101c6 0x130427b422f8026 0x3c40ad8a8f01ca 0x20ec099895681cb) (w 0x16fc072839b09d6 0xca4197860708aa 0x99c22880ef0682 0x38c066836100e2))) (q (q (w 0x99c22883290526 0x1bd403880e3045e 0x1d940e3870480e3 0x1dcc2e487610eda) (w 0x33604680130ece 0xd7c3638a1d130d 0x1d843b380cd050a 0x261a066c0710026)) (q (w 0x4c3b080710ce2 0x3360098767019a 0x1d8403882c7130d 0x33606680130ece) (w 0x1d32071c08d0d69 0x9e443e40e586ee 0x3c613c894e81df 0x4ce03881510159)))) (q (q (q (w 0x1c20adc08d12d1 0x1ec2078c0cd01e2 0x9e40b6828f035a 0x4cc2278a0f01e2) (w 0x21a2099c071019a 0x9e4078801103ce 0x4cc2de8071019a 0x4ce0f3877881e3)) (q (w 0xe74279884101cd 0x2b041fe868b1282 0x222c12581b3146a 0x9e4487832f14b6) (w 0x3c42ba80cd0ce2 0x2a8c147416d80e2 0x3c42ba816d04fe 0x1d9a066c071019a))) (q (q (w 0x1dcc05380f18b92 0x15c419f416d811a 0x5b43b380190d86 0x4c0668071011a) (w 0x6406480708033 0xa0c57d4019819a 0x15d44e88a5b065e 0x6603880cd0032)) (q (w 0x18b441280c50429 0x8ec4c64071811a 0x114c2e480710193 0x15842ba87930f06) (w 0x157c2ab874503ee 0xaac3af801712ca 0xa74156800b001a 0x6415180070542))))))))) (q (q (q (q (q (q (q (q (w 0x186c31140138026 0x2341d8401784b6 0x1c604681488033 0x1022066c08d0815) (w 0x2342034149811a 0x71e04683b482db 0xeca10ac08d076d 0x234206422f811a)) (q (w 0x99e046833c84c7 0x18b2149c08d12cd 0x23441242ab811a 0xcbe04685ba85b7) (w 0x1ada19ec08d0d65 0x2344cc4341811a 0xd86046882a86bf 0x207a1b7c08d0a91))) (q (q (w 0x2344c74377811a 0xe8e0468b648737 0x2dea1d3c08d138d 0x2345d543b1811a) (w 0xed604684e88767 0x21ea112c08d0449 0x23455043b7811a 0x101e0468bd687fb)) (q (w 0x233a119c08d0465 0x2343714409811a 0x103604689a68817 0x1b0a046c08d014d) (w 0xa8c3cb40a783ba 0x113e32781c68827 0x2492228c4390bbd 0x11bc1e8445590e6)))) (q (q (q (w 0x148456143d18d32 0x123628e897a88cb 0x219a259c46f0c4d 0x2b3c38d40f581ea) (w 0x13060aa814f0dba 0x134603885ed065d 0x1a9a260c4c10fa9 0x65c1af44db8986)) (q (w 0xb9e17380ea89d3 0xd62275c1e31015 0x16f42878047036a 0x2960dd80a4808f) (w 0x10621acc0810ac9 0x10661a8834b0a4a 0x16f4035807f014d 0x2960da80a4814f))) (q (q (w 0x1a3a279c3290629 0x1eaa27ac1710402 0x11a227bc4cd0a3a 0x128c24344698402) (w 0x13fe100822c8947 0x141626687ab135d 0x852283c0110685 0xc3c5ae453b86e2)) (q (w 0x14840f588688a87 0x27e04f857e8a8f 0x1d8215ec2bd0935 0x9ba24dc7990e96) (w 0x16f4566426f8872 0x94e2de82528873 0x16922a4c64f0429 0x58c27344db89b6))))) (q (q (q (q (w 0x1fc038455182be 0x1c419d82148ad3 0xc345ae433b84c6 0x1c340a787ac8adb) (w 0x5543d64571959e 0xad22b8c5710d9e 0x9d409943218642 0x13e42a345798336)) (q (w 0x160648683408afb 0x136e27e85c309b5 0x63e0de81b9031d 0x16560ec8bb903ad) (w 0xd3c1a8830515ad 0x6e457d8a70869f 0x98a2d5c1ad0b2f 0x1e9418b45ad85f6))) (q (q (w 0x2e1a0e8c1cf03a2 0xe6a18bc2bf089e 0x121448e439b8ac6 0x225c448893a889f) (w 0x474090865c8b6b 0x16062c084e6823b 0x16ee3e281190edd 0xd7a2efc9a1065d)) (q (w 0x13843c4435f8402 0xdea270c2970536 0x8560e38215072a 0x10a21cac07f04cd) (w 0x1bca22cc42508b2 0x1f3a2f2c7cf02a6 0xc641a545e7916e 0x14ee15f853a8bd7)))) (q (q (q (w 0x3021c8c39f0721 0x7022f6c13d0022 0x6ae2de81ab00aa 0x9c202fc05f0141) (w 0x19ec13040a18352 0x2b2c00941c184ea 0x922138c5bd1462 0x49c122829103da)) (q (w 0x52c0864245977e 0x9140f382810e22 0x1142086c1e7051e 0x13c4277819305ea) (w 0x2b3c38842458b7a 0x92637883430296 0x43436182330022 0x235c22b80f0821b))) (q (q (w 0xa7414f835281e3 0xa7e2ba8aa28467 0x121a1a9c34d0119 0x114618883850b32) (w 0x2b121ccc46d0731 0x111c2d844578a5a 0x1666211895e89df 0x15f2050c18f0141)) (q (w 0x108c58d418f89ee 0x1106237844089ef 0xf4211cc29d0471 0x6d42d540bb8176) (w 0x102e2e1840a87a3 0x7622bec3f50b69 0x10220d4c1a90a4e 0x2cc05d44098b8e)))))) (q (q (q (q (q (w 0xe6e2e0839a8177 0x15f22d1c5c30b45 0x14e4007457d8b7a 0x22ac1a945ab80a2) (w 0x4340464353821a 0xa3a046c353114a 0x2f72086c1e71222 0x1c620ddc1bb037a)) (q (w 0x2321a9c71f0b86 0x9bc388408d848e 0x91e3ec87670f7a 0x254202fc04f00bd) (w 0x284509844f172a 0x121420d80ab033e 0xcac28489c08143 0xcae28580e88157))) (q (q (w 0x154050813d0221 0x28540df8315037a 0x155c1d48a9104e2 0x11bc23580e906fe) (w 0x83202ac5bd0566 0x24740d580a1811a 0x11bc23580e90366 0x15405d85bd0566)) (q (w 0x1561d282b113a6 0x200437e88df0eb5 0x32c15541118fb2 0x4f637887d70482) (w 0xb40ee41ab8e9a 0x9e07083d3004e 0x1f2a0dfc1830bed 0x9dc34385a70302)))) (q (q (q (w 0x9c00781bf04d2 0x2ec23785bd0022 0x2e1c32c84c30d4e 0x1a1a013c34d08d6) (w 0xd3413485a704ee 0x1a9c013894f0222 0xab405884c30d3a 0x155c2b08a91069a)) (q (w 0x289c235805506fe 0xe9415889d30176 0x161c0544027811a 0xea45488271049a) (w 0x23405880b70aae 0x95458c411186fe 0x6061a68b9704d2 0x12a40d9853d0afd))) (q (q (w 0x604047843903b2 0x1a1c2de801103ce 0xf4c0888011177e 0x2c400280090166) (w 0xe94235846f011a 0x15844e98a91144e 0x446013837f0aae 0xe9c38882690271)) (q (w 0x23405880b704de 0x1f643de87670232 0x274c0fb82710222 0x155c1d48a91069a) (w 0x446513846b06fe 0x278442e87af0e21 0x2e1c008865909f6 0x1ef43cd874d027a))))) (q (q (q (q (w 0x7dc23787d90fa2 0x11ac02a8a91069a 0x444104820b004e 0x15fa09eca2713a6) (w 0x1de40e9856508ca 0x16f422e82690bee 0x60642681a70412 0x119c38f88590395)) (q (w 0x19640c087a90fea 0x11bc127834d170e 0x69c2de81328303 0x169c3d786868267) (w 0x130c353813304d2 0x13ec42681810f96 0x1584548834d055a 0x11ac02a837f0aae))) (q (q (w 0x289c4e98111004e 0xfbc0934027827a 0x4f4013801100ab 0x274c54881110412) (w 0x4461048054804f 0x15541668a9507a5 0x9c42de8975056a 0x4f62c883d28267)) (q (w 0xa8414e87ab0826 0x4f42ab41818b7a 0x21343d78126827b 0x82407381110302) (w 0xdc07f41118416 0x1ebc33e83590303 0x1eac257884d0796 0xfe42de8a210022)))) (q (q (q (w 0x19f401b8104834f 0x442de87af06b2 0x155c0d385930ca2 0x16f4510820b08de) (w 0x444008818f07f2 0xd640618180820b 0xa841e3884d0f5e 0x16f451083f9020a)) (q (w 0x30e0888011004e 0x442de800b0af1 0x2e6430b89b2820b 0x41442682a9053a) (w 0x30c08882710b7a 0x30c082885c8187 0x1ebc05441058416 0x30c082820b10ba))) (q (q (w 0x4fc03283428187 0x304138812704f6 0x44124820b004e 0x16da061c0c309f6) (w 0x2232082c27d0b5e 0xf1425785590b26 0x4142c185bd0abe 0x9c13880c30ab2)) (q (w 0x1cdc0dc83328187 0x4bc1c3819d0096 0x762088c8c31622 0x15fa097c05304ba) (w 0xe1c097805b0102 0x49a02dc00300c6 0xd0c0338063826e 0x260402d800e8103))))))) (q (q (q (q (q (q (w 0x164c11a811109f6 0x288415a83c70ab2 0x12d425784cd004e 0x157c1508389078a) (w 0x11bc23582710186 0x304040405b8b7a 0x8d4088805b0022 0xad41e385590b26)) (q (w 0xf1425780271442 0x30c2af82a10712 0x16e2de846b04e2 0x67c0d785ed0e21) (w 0x94c2888245065a 0xd6c3174081942a 0x10d432b890d00de 0x1f445bb85a304c6))) (q (q (w 0x1f643e981190102 0x1e043de879b0ece 0xc74088805b0f9a 0x13342c982b5046a) (w 0x11bc2a28a211132 0x1254013827108d6 0xf1c1b482a10186 0x12bc2ac85610712)) (q (w 0x16e2de855f078a 0x1be28c8a111365 0xcf2040c5bd055e 0xad444e84cf114a) (w 0x4645bb808104c6 0x12bc3de87670fa2 0x4642d640818b7a 0x49e15d8a670223)))) (q (q (q (w 0x162c217842d175d 0x1c943a387a70936 0x49c3bb87990f3a 0x38c40b833d113a) (w 0xb7c26788a51486 0x1bc15a4127896e 0x16f42578081024e 0x11ac1508369078a)) (q (w 0x1454508406f88de 0x1be046806e8103 0x143c093ca530b6d 0x158402d895100de) (w 0x9c138855f0ab2 0xe24050405b8186 0x12ba037c0c300b6 0x144c508412f827a))) (q (q (w 0x16da09eca19056a 0x4f409985190506 0x9c13885bd0aea 0x2c405984bf0aae) (w 0x16c061806f011a 0x4be2de812e8267 0x79c14782810151 0x12a4535817d027b)) (q (w 0x19c199417d877e 0x16f45808acd011e 0x11ac237831b04e2 0x2a4034813680cf) (w 0x19e13880670022 0x6b4047c1af0515 0x12c42c98067089e 0x288415a812f02fa))))) (q (q (q (q (w 0x2bc0598133137a 0x2c40028009016e 0x1bc2ab808d097e 0x11bc2de80c300b6) (w 0x1d3202dc02708d6 0x19e3cd87cf0452 0x2d8a037c19f0b29 0x1ba061c5bd035a)) (q (w 0x30e02d80c30b7a 0x1446180c100c5 0x44013827108d6 0x25401c809e80c7) (w 0x19c07482af00c6 0x6b40d281b10366 0x16c2de81930346 0x11bc3618011068a))) (q (q (w 0x2d8c51f403988d6 0x16f4061803909e2 0x82c2af4039811a 0x2ac19540638712) (w 0x16f4237846b0072 0x19e17988328073 0x151c04ac46f15d9 0x27e2de89110aca)) (q (w 0x2ae0db81b900cd 0x16540d981b100cd 0x19e13885bd0156 0xee4033859302b1) (w 0xb2c2c180050162 0x11bc001831b013e 0xe4003801f005a 0x94488802708d6)))) (q (q (q (w 0x2340bf85bd0306 0x23c0eb400580b6 0x16f4008824b03ce 0x160c00280a9003f) (w 0x132c013808d0596 0x2341658583003e 0x108200fc005004e 0x2a201cc0c1015e)) (q (w 0x9c01c801f108e 0x14fc02f857e804f 0x9ec0da81bd025a 0x11ac23785bd080a) (w 0xe6013801f00c6 0x1bc406580a709a1 0x11bc01c879b0e9a 0x41c00f8005011a))) (q (q (w 0x281c1a24005804e 0x252002c01f000a 0x66c2ca81e903d6 0x16f400f80050022) (w 0x202002c08d00b6 0x7e00282710b7a 0x9e5ea81bd136d 0x10201cc3c7059d)) (q (w 0x5cc16d8b5908ea 0x38c40b833d113a 0x1e7c5ac87a680bf 0x1f3c5ac87d680c7) (w 0x38c40b806306ba 0x1f9c02f87f880c7 0x229403187d30f46 0x1044c6883c80bf)))))) (q (q (q (q (q (w 0x1063e9876f0f46 0x263433e81010175 0x1bc42af80b107a6 0xddc120836907b2) (w 0x1f443a687670222 0xe41ae87bd0f9e 0x227402f823b0082 0x15842ba88a5067a)) (q (w 0x10429a846f08d6 0xcf444e805f0476 0x15842ba88a500b6 0x1400f808d0596) (w 0x66201cc46f08d6 0x8ec01c879b131a 0xb2c2b0857500be 0x11ac237801f011a))) (q (q (w 0x3a200fc00500b6 0x16f4237846b0a1e 0xe428681268073 0x7e002801f04e2) (w 0x9e0028271004d 0x414104824d14ed 0x165201cc01115a2 0x66c10485b70372)) (q (w 0x9c01c810504fa 0x16f402d8005003e 0x1540d5400584e2 0xd3410481f70022) (w 0x151c0f48aec803f 0x16f400f802790d2 0x154c49382a308de 0x9a00fc271000a)))) (q (q (q (w 0x14151846f0b7a 0xf041df802e804f 0x2b3c4a080910076 0xc545aa862b055e) (w 0x994235846f00ae 0x5fc376843f0022 0x82410585bd090a 0x142a98027003e)) (q (w 0x11bc0a68aec804f 0xfc40f98516805f 0x121c01789b5099a 0xa8c2de801f004e) (w 0xd0a00fc0050aa6 0x7c0cd8011029a 0x1c2a00fc1c104ea 0x5540a786cd159e))) (q (q (w 0x2efc28340278f36 0x109c123402f959e 0xd34253853d004e 0x44125859503ae) (w 0xa3c0d781bd0152 0xbc056886703e2 0x14235846f0b7a 0x9c4435808d003e)) (q (w 0x7e40e831e800b 0x2a2013c07f0f45 0x287458e4039850a 0x10615f80188077) (w 0x156212838f0851 0x29aa02dc30f0461 0x8c1a5405f87f6 0xb24418890680c7))))) (q (q (q (q (w 0x147c4ee40678a3e 0x23e2928aca8103 0xff2048cb710215 0x17a40384095832e) (w 0xd440298440813f 0x2e02029c69f105e 0x62424e40a781ae 0x25c05640ab8322)) (q (w 0x2be24280b6812f 0xb3458785991465 0x2ee2918485000a 0x16fa021c44d0085) (w 0x65c41c40c3800a 0x203c17382b48197 0x3a6320826681af 0xff2080c52313f5))) (q (q (w 0x286a082c3a70b9e 0x14b44eb410b921a 0x49e01188d28223 0x4b62e485c50315) (w 0x4be00180890979 0x1692099c5330735 0x1bfc3898533064e 0x1624262843b0322)) (q (w 0x1a742b187070e26 0x5662e384c30d4e 0x5ce0468ba70e05 0x5ca0acc47302b1) (w 0x1c720b9c6ff0e26 0x1c740ac84730526 0x85c47d41598e22 0x162c5ac84c71402)))) (q (q (q (w 0xa9c0b985630b8e 0xe6c34885010c66 0x1bfc38980e30746 0x158c20585c70e0e) (w 0xf9c1f584c30d3a 0x564388871d0b8e 0x130c0998a9682e7 0x158c2e3815902e6)) (q (w 0x20e424f41338e3a 0x12020acc1971092 0x5942f980770c72 0x2e4c0ac81e10baa) (w 0x25342ad4159832e 0x79c0d44173841a 0x57c0b184e282fb 0x6061cb837a82ff))) (q (q (w 0x62e15f83df038d 0x63e0148023106d 0x3561b980d50675 0x29120c8c52d06f1) (w 0x6662608561070a 0x14a0cec56309b5 0x13020cfc52905a2 0x10bc44341018202)) (q (w 0x112c42941a3885a 0x69e0cb8224834b 0x8040fc81ff02b1 0xd040d38601121a) (w 0xc442604159865e 0x1bec33886f68353 0x171437e85c90b96 0x6fe10d85d48357)))))))) (q (q (q (q (q (q (q (w 0x1d320e0c6f90981 0x1bc20e3c7550b96 0xf444a741ab8356 0x72e13c808d051e) (w 0x74e36f81550fad 0x1b142c686091359 0x27a0eec15507be 0x1b4c4d680dd00da)) (q (w 0x15840e981dd0e9a 0x98445285b303ee 0x8ec12581b9020e 0x281c1ff814d0cf6) (w 0x9e42b8828d051e 0x72c077808d0d86 0x1f142e587bc813f 0x2fc2e5841681df))) (q (q (w 0x2fe36180f10ce2 0x3c63e885cb0259 0x2fc3b385c50be9 0x2fe07881970386) (w 0x229413c8597051d 0x23405f8a07068a 0x17143f640bf8326 0x1714369412d8f9e)) (q (w 0x203448941b98dc2 0x17143ad41cb9072 0x72a0eec08d0e9a 0x170c37e41e992aa) (w 0x7ae1a9814b040e 0x194a103c1f30689 0xa7c107829f011a 0x81c0f9808d114a)))) (q (q (q (w 0x8261418207851e 0x6e40fa81bd0ed1 0x82403f806d094a 0x13e409641b9840e) (w 0xd3413482ef02e2 0x17143ba412d83ba 0x9d410341dd8ece 0x82c09681dc8417)) (q (w 0x81c0fb81b90412 0xa0c1a2412d81e2 0x4b6103812d0373 0x183417f870f0151) (w 0x254426041dd869a 0x8262af84c0840f 0x772105c6590ab9 0x13ac36c41dd9156))) (q (q (w 0x6b4540420f8fde 0x1dbc2e58766842f 0x1c642e58710844b 0x42407782d90453) (w 0x1534083836906da 0x1304112820104be 0x3c445281c7053e 0x2a8c2b085bd011a)) (q (w 0x17ec470885f03ba 0x85c05f81df039a 0x7741a2812d051e 0x8d63ac82588463) (w 0x732122c1dd0689 0x2fc30f886f128e 0x9260ee88a4848f 0x130444c84a316e9))))) (q (q (q (q (w 0x89412382590402 0x234124824b038e 0x9a40ee812d017e 0x91e118824504f2) (w 0x774114814b0355 0x91c1188245050a 0x1b4c2e585728463 0xd14118815100da)) (q (w 0x22241a2415183ba 0x8ec2b081e88463 0xa5c298860b09ea 0x123c33a84e709c6) (w 0x20e423e81cb0bf6 0x172c3f341cb8b0a 0x164c14641e98f9e 0x72c0f48a571546))) (q (q (w 0x54405f808d044a 0xa7c24584c103be 0x70c096821703ba 0x71a05fc0f1051e) (w 0x2fe05f808d03ba 0x3c63c785cb0f05 0x2fe1248283017d 0x2994147828103d5)) (q (w 0x2fc1a2412d82ee 0x7f412d40bf83ba 0x1af405f415184d6 0x26da0e5c23102ef) (w 0x143c05f41dd8026 0x163a0f4c177068a 0xe4427b805f0182 0x2402b8a5b08a6)))) (q (q (q (w 0x15ec53984f30652 0xa0c32181ad0b6e 0x26ac0e581e903ba 0x2fc1a280f11326) (w 0x7c41a140c182ee 0x72e06081c30022 0xa3c0bb80390689 0x70c06080110396)) (q (w 0x112c0a582288073 0x92c0d5850f0b6e 0xe405f83450516 0x5dc0dc40c182ee) (w 0x13dc02f83428297 0xfd40d68a73082a 0x2bec221844703e2 0x52c06081e90b6e))) (q (q (w 0xe423589ab1376 0x2fc0bb834501e2 0xa3c0bb84328073 0x190c2ba84891412) (w 0x5dc1a28283017e 0x26ac023828e8183 0xd1405f82830182 0x82c34a404782ee)) (q (w 0x11c07783710d26 0x15d42db84c10856 0xa0c321850f0ac2 0x2342b880bf038e) (w 0xd1401c809f044a 0xb1c452403982ee 0xe605f8039069a 0x11e01c887f0d85)))))) (q (q (q (q (q (w 0x7bc290808d1775 0x92424680390d86 0x4b401c86c303de 0xe436181e7008e) (w 0x11e16584c08073 0xe601c81af0cf5 0x17f205fc1ed14c9 0x3060af816102ba)) (q (w 0x177a06ac11501a9 0xe41af82010392 0x3c644d84c081df 0x130208ac3850981) (w 0x2134260412d890a 0x5de2a2848a8297 0x16220d5c5450421 0xdfc26041ad8072))) (q (q (w 0x71e1c184c08373 0x13020e4c5450725 0xe2426041cb8716 0x7a62bb84c083bb) (w 0x12220f5c92b0981 0x257426041fd8a8a 0x8464de84c08417 0x1a8a10bc0390555)) (q (w 0x151450b42258072 0x8c640d84c08453 0x1322122c0390985 0xe419742478072) (w 0x38e01c80e28493 0x2e1a126c0390679 0xe41a0424f8072 0x95601c86ca84a7)))) (q (q (q (w 0x290212ec0391449 0x1e1c260425f8a8a 0x99651b84c084c3 0x1aaa133c54514f9) (w 0x2ab4260426b8072 0x9c61a484c084df 0x1302068c0d10981 0x15145734279942a)) (q (w 0x9f62a28a3c84f7 0xd82145ca230981 0xe41b7429d8072 0xa8e2a28af6853f) (w 0x1302153c54516a1 0xe41d340b18162 0xaae44884c08553 0xed2156c0390ee1))) (q (q (w 0x24c426042b18072 0xb1e01c87388577 0xff2165c039076d 0x151453842cd8072) (w 0xb6e01c8406859f 0x2ae216fc0390819 0x151427742e78072 0xbfe2a283e885df)) (q (w 0x130205bc0b70981 0xe431c40138026 0xb8617084c08623 0x12aa0adc03902b5) (w 0x228426043158a8a 0xc7601c83388637 0xc5a18fc03906bd 0xe42c043178072))))) (q (q (q (q (w 0xca601c84d0864f 0xe42195c4510981 0x151402a432d8a8a 0xcbe01c84e880ab) (w 0x1302002c0050981 0x10c26040c38186 0x2ee05d84c08087 0x41204ac0390129)) (q (w 0x2bc26041058072 0x5ce0b984c0815f 0x5620d3c039034d 0x177407140398072) (w 0x1ef41ef87c882b3 0xce625c8b2a8667 0x1db43b589130e81 0xcf6100832e8677))) (q (q (w 0x11841a0c64b01c5 0x1b140aa874c868b 0xd2456780e48693 0x3965df80e48693) (w 0xb6a1a6c66b04a5 0xd426c43538212 0x2960da81bb014a 0x12720dac06d0595)) (q (w 0x53c3b341bb869a 0x3400f43598e0a 0x21740a78660803f 0x21740aa869a86b7) (w 0xd86077832886bf 0x17540b481e1039d 0x9ca0e7c14508ee 0x116c2a5436d8436)))) (q (q (q (w 0xdb4158836f88fe 0x5bc2eb86630c52 0x8b408b811302e2 0x184c1008361042e) (w 0xdb607186910492 0x87c42288af0a95 0x175c0e786630436 0xcbc16d831f032a)) (q (w 0xdb406c80d30282 0x38c30086130d22 0xaaa10fc2010492 0x9c40d480b70166) (w 0x2de17282bc8167 0x93a0d4c52b0879 0x221412642718a92 0x18fc12942ab9252))) (q (q (w 0xb9644a86c2857b 0x6d21b6c11905b5 0x20d44a241b583c6 0xd2a0f1c46f00ce) (w 0x15c09b43778106 0x244c36c4379809a 0x25aa1bdc6c50dae 0x125c56941ab8356)) (q (w 0x24c05680f507da 0x2d407680230056 0x6dc05140f5811a 0x8c00e80f5013a) (w 0x27604680b501da 0x3d615985250bd5 0x140c0c784ed008d 0xd2c18c81270022))))))) (q (q (q (q (w 0xa4001809301ea 0x23407680230056 0xe341cf82b30392 0x23c015c0b5013a) (w 0xa84011800e808f 0xf241a5808f816a 0x167436f40938056 0x11f419c84b7053e)) (q (w 0x19a40da86d906f6 0x1f4a04ec17101c6 0x27207ac6db02aa 0x924309817110e2) (w 0x1b5c0aa87ce813b 0x49c04e8348824f 0x115c361866701ea 0x2514049800306ee))) (q (q (w 0x11bc0468369018a 0x4540bb83c9077a 0xcf2049c0470056 0x191c431847d12ee) (w 0x9045bc409d8d02 0x5c42b086f30b36 0x2da4116854d0476 0xbcc25b833b0402)) (q (w 0x1b0c04e801d01c2 0x23c1a8852d0356 0x184c33486910cea 0x924071824d0692) (w 0x11bc05a8369018a 0x107c17a83c9077a 0xa841be8305056a 0x24c1878aaf0bf2)))) (w 0x454046804702ee 0x8f8056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,14967038066),(8,14966702233),(9,995415378846400626),(11,309521584070553912365539541018),(12,1540279456911474758),(15,7933018772341022417032),(19,1080977167783157775),(21,117661905838231),(23,1826973),(28,2535581007247792619711620637384738),(29,6936660398579254943768),(32,12618036865563303231567),(33,1139527816330846322),(35,129206777929879),(41,589329282357251020144768499906),(42,67103463626397585247453299),(44,8781650092013953073291),(45,8191340770858311590027),(46,932331444260397192),(47,1121523864255873177),(49,932356186828890247),(51,8892330560856673296523),(55,8781708651454231085231),(56,157231907782670),(59,14942159963120948363279),(62,11585037196439035723823),(64,1085489569879670859),(70,183),(71,120410684907671),(72,119859250954267),(74,481918149437284378),(75,1277969),(79,16980295867),(80,12483715218),(82,1117025214578270353),(83,11437373171306787553299),(84,1278104),(85,1612345298024603689),(86,1278096),(87,1058472916428152946),(88,8338874179505261527154),(89,8338914727845095194738),(91,1612345298024849481),(93,8671010164368401842290),(95,136900942962833),(96,247723820377620494),(97,15973671026),(99,113812742193227),(100,16979828793),(101,91277847448039477437923375),(102,1558296054712582170),(103,1117010367815032890),(104,9187577556224219463794),(106,104584702257691367991533587),(107,8670956122272788218050),(113,420),(114,12215246902),(116,1932087675817869326),(117,129207314800838),(119,34758794277445106273533967),(120,1062978720179241074),(122,16107307120),(128,1058472919313989746),(130,247607957346974727824092749850),(133,8620910519466650026356694646865990),(134,15973343374),(135,14631010394),(136,70730351783723065673302191),(138,120410953375858),(141,499769),(142,8855279414832968810608),(147,15436218470),(149,131951059927137),(150,129208120270962),(151,8486434621845811880075),(153,9150287690829002579996),(158,1433752),(163,9298276025712023183453),(164,1558296054712647706),(165,7158178972145177116786),(166,1532049),(168,11585073224685896048666),(171,16107372656),(172,311),(173,50583642456090),(178,1819509228529057826),(181,1286190),(182,1558296054712647754),(185,614085060385566118166249226354),(187,15705333875),(190,129205167054990),(191,199018853261347),(192,12470525977662262501394),(194,1076474122610204806),(197,103367622153040725921095702),(198,1414234198319259698),(200,999912930018713745),(204,6369226327423067943008630473195579),(206,4612231017211802509372),(207,8523395679932774998210),(209,117269494288334069109948482),(210,1139531112785330316),(211,2535566149850446600698311792255010),(212,1040455772629491847),(214,1693419988130267224),(218,508963386433069073),(220,118211795902578),(221,57181517660198),(223,14315123794700279283746),(224,126035128894307208792604731),(227,120410819158130),(229,120410684416114),(231,50180649000773744003352380055664910346),(232,747788327911460538984306098190),(233,16644178040),(238,118211661160562),(241,72845713686610036628406411),(244,136905641074802),(245,986406529451376754),(253,12550799517),(254,15436898419),(258,128653330301025),(259,1135043460707270770),(260,124258908258418),(261,8338928240844812271730),(263,91282754871981368030912554),(264,9298276030116244635762),(265,1117024663345430617),(266,846853145309220564801958363154),(267,30790016974870),(268,1414199006430904349),(271,20605366691575290431330031572212793372),(273,8781582520977380917383),(274,48384350666807),(276,67103426741923787801411699),(279,1540279456911474710),(280,1058473471284658290),(281,1071978770997993614),(282,52174227238944534428444759335098204166),(283,15772401839),(284,76472638732920062094139546),(290,413),(291,931039717331005828323848421448),(292,432),(294,416),(295,428),(296,113813010628679),(297,424),(298,481935743771099215),(302,931043344219167655751412547668),(303,67103500542410331765948531),(304,9003029041347177382002),(305,1558295504352788506),(306,76472675608380615521681522),(307,8043753311868269699187),(309,4243215057748501389391),(311,74962256311735308865028210),(312,47834259308566),(316,129208120066162),(317,623997044287575771271648575603),(318,6899902032168378056819),(323,927843781712404495),(325,581901641937062285611019812978),(329,563016481593032760),(334,517972787932479526),(335,63779392733266),(337,9297807598024261525520),(338,12027736546106740891654),(339,9298239943588489093232),(340,32989308665882),(341,563012083009683516),(342,409871001766641678),(344,481918149437308975),(349,9335174026812368273522),(350,335),(353,777502516148493539412450148399),(354,15052930516600733884422),(355,206716307021912),(357,463901001410535438),(358,32989308600346),(359,846779546498056307),(364,9335052420824926757018),(365,517946946456313882),(366,1035945575462789254),(367,66527433523256),(368,559616001109942325397215953010),(369,102264245854266),(370,14899863598),(371,14020088505352482938909),(374,1135039063197065312),(375,9335169526510470668403),(376,128102769434758),(379,2028466291749516073564784185065478),(383,8670956116770867437683),(384,119856968769626),(385,12175256455500821782538),(387,1058467972115964046),(392,463901001343385614),(394,623997044287575774020696080499),(395,463919145969901590),(396,1053962173263995018),(397,1139547610493419634),(398,303),(399,517946396431958042),(400,64080595584939869837836428),(403,58830449360938),(404,1745010702),(405,579423041849188856644397875314),(406,1103501769634365555),(407,481917599077490714),(409,1117012560395837527),(411,8892330556458291216526),(413,7261682063565781206096727329161263),(414,4243233054552609906714),(415,102264782725178),(416,343),(417,1245328),(418,517963990832963606),(420,1490998),(421,113813011087502),(422,359),(423,589329282357264529294383136910),(425,517946946456313885),(428,12483526714),(429,85771705991302),(431,80274013634694),(432,4243016879570935824406),(435,138548129792097),(438,517963988953686071),(439,8195009662498524297147389449748519),(443,932356186828841099),(444,990903528989032587),(448,999917329071677587),(451,71939609680754869359984774),(458,1504245711217672239),(460,1085487920612253835),(472,28455182449),(473,563012083009732650),(487,67103316034431699526033555),(496,132503836164271),(498,1507503),(505,1035930179346415643),(509,1121515617918664857),(516,544997684231733304),(517,563013732679901276),(519,130853696299174),(520,91276076326414622486913038),(524,8191349778057432096910),(526,1080990368231374945),(529,122060287959235),(545,1139532216458084546),(546,8080633257327412322444),(548,995415927595483293),(554,999919526887243932),(555,8191286724913870004363),(556,76170517976490847184847002),(559,1040453573605990535),(561,12765628834750780792858),(564,34758831188952601950732314),(575,194620672491619),(576,194621209362531),(577,194621209395299),(579,15705358563),(601,1040450275608486038),(613,1286296),(619,131955221282874),(621,563013732679901244),(623,1080992561818869856),(624,199027308986435),(626,896344759624742151614636867626),(629,1360149213027319825),(639,11437499272096353927190),(642,616566986126441793166385987784),(667,119856431898714),(668,999917878961627271),(669,103367400792108542871592982),(673,986403781007851659),(680,199018785882147),(691,1135020364117450849),(692,1288072927291588630),(694,1058466323049865370),(695,13724918087124272185396),(696,1753174),(697,1080943082922696719),(702,5111783786501183430480466667585686),(711,97317316411540),(714,8781686107067412504746),(719,1121528813870317752),(724,1135026965348057115),(725,67103352950432345711853711),(732,1040451924875927691),(733,1080983769819512859),(742,14351864145614343323654),(744,14499438098204019736582),(745,14647012050793696149510),(746,1747451634491129890),(747,14942159955973048975366),(748,15089733908562725388294),(749,1842027226665910306),(750,3449143),(752,3514655),(753,3547451),(754,15436284006),(755,1053968764360220768),(764,1040455773166624934),(768,3547439),(770,14351864159359312551942),(776,1117024662808625249),(777,3547447),(782,1612398074918617126),(789,124804368777350),(793,15052993570294320398402),(794,3318099),(803,1035908187906162790),(807,3514711),(810,2028466291749516060052333485178886),(812,3514715),(820,3449191),(821,3481959),(826,3416427),(827,1040453573606424718),(828,981886983817895994),(829,1540267),(831,104576695519583047935803407),(832,1053922586415644778),(835,138553096110173),(840,3449203),(848,999912930287149198),(856,132507124498541),(865,1425454),(903,1974429),(912,1058466322848465038),(930,819735405792378934),(932,132506654941360),(936,13577348635934797389872),(939,8191340768109532520602),(940,247607957310063223078670909446),(958,91276150149420264703877134),(959,707150362641645626),(983,12550643851),(995,120409073991837),(1028,196819561537571),(1032,1117019159009239136),(1035,3449209),(1036,102261024579611),(1038,977399330331181209),(1040,1035947773545725979),(1041,8781690632659353026761),(1043,1080990364070625377),(1047,127008023109834),(1054,8855419025868775497821),(1060,11142315338119512449038),(1061,7637848342013284106256),(1069,93693927983656080322551830),(1073,837749804301860922),(1075,184),(1082,122060556427459),(1086,1540271),(1087,2072751),(1088,71939277598838493468090510),(1089,1117010367546597430),(1091,14315123807345938333762),(1095,139100771729562),(1108,8322285614),(1112,13208413754460270542886),(1113,16175161539),(1114,999917324843294791),(1121,119859250946183),(1124,67103463635411935287623830),(1125,8486484158686758821927),(1130,102265051160634),(1133,1071983717994905774),(1134,1040453573606457486),(1137,11142315338119445266446),(1141,842259452384034912),(1146,1035927976296177703),(1148,8781699639858607759502),(1152,1049465171377447046),(1154,1035947225669755014),(1158,3481963),(1164,1630433370859986986),(1169,7969898747490334834823),(1171,139104597278907),(1174,1040449725315760270),(1178,16175055055),(1179,113259361722383),(1180,113259362263136),(1184,9187577558973267247304),(1186,1085489569880162502),(1188,16040878255),(1196,12550750362),(1200,114852565094406983399596124),(1201,2028471242602572963435951522136070),(1206,563003285842837578),(1207,2028466290842674116885172300431366),(1209,70730351792736862400528588),(1210,16980541660),(1212,13356005721448725102666),(1215,16175186152),(1218,12765709902292852490266),(1221,1085464278964977830),(1229,999917878962176135),(1231,1441849),(1232,1950088878576943126),(1238,1396163716999209010),(1247,16175161566),(1250,1121530461929537689),(1253,11811659833),(1255,1040450275608510671),(1258,16175128798),(1259,71939720343215909902057670),(1260,15503966415),(1265,13208332681419566997542),(1270,1441853),(1272,1540153),(1275,130857656139978),(1276,12617908281),(1279,1540279456911474743),(1282,1532080),(1283,1974459),(1284,129207784661199),(1287,1139532215182966941),(1292,1085494518957662409),(1301,923349533773119624),(1305,1071983720075436198),(1309,8523395679932774531207),(1316,16617195862012337906097615701350211602),(1323,8781695141208057626798),(1324,69520872399639044158505094),(1326,1121523315976560841),(1327,130857656139851),(1329,16711393433),(1330,16711549081),(1333,136904768684185),(1334,139104060407965),(1347,1071978770998018063),(1348,121510599155912),(1349,1540241),(1358,1080983771161567322),(1363,1612413468148555814),(1367,116009685147786),(1369,131953610326070),(1374,15089733922307694616582),(1379,1071977121730609294),(1383,1286289),(1385,120956816408724),(1389,132506722099345),(1390,999912930018713742),(1393,1071983720075411495),(1396,224308023312483),(1398,16107815056),(1399,1080992560543703057),(1411,1896078671618916402),(1414,13355929156955920621615),(1420,16912711804),(1424,1071953480082833547),(1425,589330189051624733917454647434),(1426,15503966383),(1427,136901748301977),(1428,109411071762566),(1430,129207314800782),(1432,224308023345251),(1433,9298194954321929101383),(1437,14430101679),(1439,1071977121730117771),(1443,132506990764208),(1446,16174997711),(1456,102815746990234),(1460,11437499272096421175318),(1463,8486430115490425069607),(1464,119857236893723),(1467,981897975645864011),(1471,1396163716999208998),(1476,113256140496911),(1483,12617900177),(1490,767614100285683728870908674075),(1502,1396207697397170198),(1503,1433757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14a41e483bd00a5 0x275a029c46f0542 0x11c0468029030a 0xef41e482290566) (w 0x24e047802b08de 0x4dc1bc80490695 0x5240778678813b 0x274048810f00e2)) (q (w 0x12e40a341498692 0x1dbc4ba894102b6 0x1d943b587670676 0x1c419b834901de) (w 0x524083804f00ae 0x38c2f086590cd2 0x31408886c3049e 0x2d4196826706d2))) (q (q (w 0x8a41ce83a10566 0x23c23783bd0792 0x5dc01580930bf2 0x2c1a02bc08d008e) (w 0x218c23e80e30402 0x18c3a286810c8e 0x2d41b480570632 0xef41e482290566)) (q (w 0x24c2fc808f08de 0x23402381770056 0xc64031800e80af 0x8a415980b50542) (w 0x23c23783bd0792 0x272031c0470056 0x31c0b640938242 0x2b408786870106)))) (q (q (q (w 0x93c32c89270126 0xe841ce805700c6 0x2d41b48229065a 0x23c1e483bd08de) (w 0xe437040578056 0x1b2436a86c10db2 0x22456e40638d8e 0x8ac06480628127)) (q (w 0x49c07a8171036a 0x184c05680930d86 0x13419040938492 0x13604183770612) (w 0x11bc062819f0126 0x6e40f18047077a 0xa8401583c900ae 0xd2405a800301ce))) (q (q (w 0x1ebc0564093811a 0xc073804d0126 0xf2404680b50542 0x13601580570372) (w 0x2d41af80e10685 0x3a02bc02b009a 0xd2c18c8a2b003a 0x13404783c9016a)) (q (w 0xac1508057008e 0x41c5b08862803b 0xd6c1888329032e 0x8c2d586810c8e) (w 0x314361801d00d6 0xef423780b50542 0xac0268053008e 0x15c0c8808d0692))))) (q (q (q (q (w 0x7601583c908de 0x52a011c25104e1 0x266c21182090f5e 0x273c292848705c2) (w 0x1b62015c46f003a 0xd240b881b5053a 0xac567812701ea 0x14941e686c3056e)) (q (w 0x744e7846f0a5a 0x11e02c8a588057 0x11a026c46f1101 0x14b4044804d139e) (w 0x11bc00e8003011a 0x8041718766808f 0x49c1a48171045a 0x16fa029c0e30bba))) (q (q (w 0x2d34237808d0056 0xae046800301da 0x9dc417805302e5 0x1b0c0468135026e) (w 0x2c202bc0610612 0x24b42928053090e 0x15c0278121009a 0xfe440e830906ee)) (q (w 0x1b0c01583c301ee 0x2c062801d008e 0x23400180e701da 0xae3878acf15da) (w 0x11e0708423001d 0x136159830b04bd 0x1d9a029c24b0279 0x14c1f2405786a6)))) (q (q (q (w 0x1660f3840e80a7 0x81a030c1d50219 0x115c007408f90fe 0xf5c17a8b7703ba) (w 0x23c23d84ad12f2 0xcac030859502f2 0x15c40fb80c5000a 0x59c5bf82270456)) (q (w 0x79c11d878300b2 0x19d407185dd0fb2 0x1d34029887f049a 0x3e3e887d3011a) (w 0x1c440fb82190ecd 0xa3c5df820704ea 0x1f640f3800f1292 0x14c43f82490bc6))) (q (q (w 0x3c4f6819c801f 0x1f4c0f3887f0fb2 0x219c02987d70fa2 0x1660ef8750801f) (w 0x1860f783e1051d 0xeec482400f801e 0x1b0c0cb8326811f 0x24e3ae829b052e)) (q (w 0x93433a86b109c1 0x24c0f7851d09ba 0x742594093940e 0x374138409d939e) (w 0x54c37440b58ef6 0x112408f81388193 0x2efc0a7870681cf 0x4406440ef8f02)))))) (q (q (q (q (q (w 0x1e22077c78101de 0xaf41ca40f5937e 0x3d207bc297052a 0x1dda049c0ef0126) (w 0xd3425040ef81ee 0x3de39a80f582e2 0x3d614d829501e9 0x7bc29f81b30b29)) (q (w 0x146c0498221021b 0x1e1414d829501ee 0x19a408541118126 0xa5c14a80e304a6) (w 0x1e2404987850536 0x1e1407b85210222 0x24e14d82950126 0x3d43c2852901dd))) (q (q (w 0x3243c040ef8b7e 0x2cec39a80ef0022 0x2d614c8295016a 0x2d43bb835d0f01) (w 0x62049c0930f1a 0x2343a140b58682 0x1423840938126 0x3be1be82b48193)) (q (w 0xadc16882250ae1 0x3de4ea826e81eb 0x5ec07b859101a1 0xb5c05d82310202) (w 0x4b400280031476 0x30e29180c28177 0x258a063c0c70199 0xab40b68263007e)))) (q (q (q (w 0xdc41f183dd12de 0x278c395403f8126 0x402068c15d02c6 0xa605d802905ae) (w 0x99205dc0e102ad 0x20f4131827f020e 0x1fec12782550cb2 0x2ec1eb836912da)) (q (w 0x1f1417d82d7000a 0xcd400980290fde 0x27643d140298fa6 0xb2a002c0050052) (w 0x1436187e70ae6 0xb3c0f3811d024a 0xa3c33d81df16c2 0x16046875504ee))) (q (q (w 0xa638c814f0fa5 0x212205dc415158d 0x9a412c40f7863a 0x75c0c682888203) (w 0x9e01383288217 0x2088c0930ba5 0x24c2eb40018126 0x48604985d8823b)) (q (w 0x18ca092c093110d 0x24c2e641278126 0x4f604985d0826f 0x1da0a3c0931579) (w 0x24c3ac40778126 0x52e04986048293 0xe2082c0930209 0x24c11a40398126))))) (q (q (q (q (w 0x5b604981a282af 0x73a0b9c093034d 0x24c10f41798126 0xae004802a8127) (w 0x19a0bdc52d0445 0x23413e406788de 0x63628e8504830b 0x2cfa037c52700dd)) (q (w 0x224350418f8a3e 0x742044c30f08da 0x1b6a0cfc06b0106 0x16c04b806380c6) (w 0x1b0c1a582c90472 0x2402a839d0112 0x10942148b2d1566 0xc3c563851f08da))) (q (q (w 0x13ac1534097811a 0x209c23e820e8347 0x1fe20d3c6c30bce 0x1b7a0d1c1a309d6) (w 0xd2a0d1c1a30546 0x68c2be827b0776 0xe7428f80890d86 0x2402a801d084a)) (q (w 0x2b1c29482490c02 0x223c187846d0852 0x69c14f854f03ee 0x1a4404b827d0326) (w 0x2412480e30c02 0xda428f8b2d0112 0x10a40468ac70a52 0xd2a00ec30f08da)))) (q (q (q (w 0x3740114097920a 0x7408a85711566 0x23456383690a3e 0x76187846d0852) (w 0x1d9a011c1b50f9d 0xbb43ec871105ce 0xc544b082c28347 0x2c640148205011e)) (q (w 0x110c0d1852906ee 0xc21580bb0892 0x178c2a186c3061e 0xe6412286a70492) (w 0x2c5968089003a 0x23e187846d084a 0x2404781a104f9 0xb2402a408f811a))) (q (q (w 0x24236808f06ee 0x1162047c01d061e 0xb7417582af00ba 0x2b1c29481eb0006) (w 0x74047846d06ee 0x220c00c405d861e 0x9c412780dd0c9e 0x10a415b857106d2)) (q (w 0x240402e831b03d6 0x2b1c294809706ee 0x11b400e808f03d6 0x66046830f0006) (w 0x1b4a00ec3df0169 0x74011c7d30046 0x92c4bf81d30d86 0xd2404483430206))))))) (q (q (q (q (q (q (w 0xadc04680ed0ae2 0xbac1a389051202 0xc16e800906d2 0x11b421480190106) (w 0xbcc224401d861e 0x92c14084d50276 0xc04680ed0206 0xd0c05689450012)) (q (w 0xc3c00c80490106 0xe236800b003a 0xa0409a80f90519 0x16e236805a803b) (w 0x1545b080a1040d 0xc06b83fb090e 0x69402d82af003a 0x2c2368343015a))) (q (q (w 0x144041830f0012 0x16a001c0190092 0xc29480ad1046 0x64041830f08da) (w 0x76140813a8007 0x18c0cf815511e9 0x180400e844900ce 0x16e40fe8a090492)) (q (w 0x2c05681a5030a 0x20c04486c30012 0x7ac00c804900a2 0x2341a4830f0006) (w 0xc0278b2c8007 0xc027818e8033 0x12ec162829c803b 0x1c8c19d81710242)))) (q (q (q (w 0x12619e876f0ed6 0x9c415b83770159 0x15c406e80b106d2 0x48c18780090166) (w 0x4a400c8349090e 0xd62004c08d0006 0xd242b880dd06c2 0x23404486c3020e)) (q (w 0xc09480090246 0x124101822c80a3 0x1dac3b6807902e2 0x92430983610652) (w 0x5e202ac0e30cd2 0x1f743b6871702a2 0x34c06c80490e5a 0x19a402883ab00aa))) (q (q (w 0x92407186010bc6 0x741a480290012 0x23401e83350032 0x48c08380890d86) (w 0x13c46e80030252 0xe236830f0006 0x2620488b51161 0x6612c804504b5)) (q (w 0xc7a00ec12d0161 0x112c22a403d820e 0x3a4127404590ea 0x142415a4049857e) (w 0x14626580a8809f 0x5c017887f0d0d 0x1f5c45481190402 0xa3c532876704d2))))) (q (q (q (q (w 0x440e187bd140a 0x11bc23580c900a2 0x5c046874c802f 0x5e028801103ce) (w 0x11a202ac87d0021 0x75c0b388d516e2 0xa4411d8281035e 0x39413485bd140a)) (q (w 0x15400881e7011a 0x5c235846f0192 0x9dc1b686e680ab 0xc04054803b04d2) (w 0x32404683490686 0x54c23786eb08d6 0x85a00bc055002e 0xee10082db0236))) (q (q (w 0x1804136819502f1 0xd8412482db063e 0x15604683490126 0x152c09b84930ba9) (w 0x16e0af8201032a 0x96c16681950291 0x92202ec2490bc6 0x295a031c8f51342)) (q (w 0x1c62033c523025a 0xca2041c71f0266 0x8aa044c361050e 0x5c0b88009018a) (w 0xe040ee82108013 0x23e00b8207041a 0x262a049c2050fa1 0x1b0c0a08613177a)))) (q (q (q (w 0x8040b982a90492 0x53c46a86ff0e26 0x1c4204bc08d0692 0x24c04b805780ae) (w 0x9a45a3808d0692 0x6f40d7827503e2 0x2a2c1418acf1632 0x53c5328082812f)) (q (w 0xa0c0f88acf00a2 0x9d402b80971516 0x9a4567808d0692 0x30c03740579516) (w 0x20e04681ed001e 0x23c4088aa70f9d 0x38c3e8866901e2 0x299458c8039020a))) (q (q (w 0x7c414181af037a 0x1ca4134808d0692 0x1c443b381090f9a 0x2a2c02b80830d86) (w 0x20e3e98051159e 0xadc38e83f90799 0x11ec24e84a10972 0x70408780b3022a)) (q (w 0xec412681710cd6 0x3c411b87150d86 0x1440468349002e 0x1a1a047c14f0e32) (w 0x136c2f1842b0332 0x23c04982490556 0xa0c0d781bd1632 0x1c6446a8269002e)))))) (q (q (q (q (q (w 0x2a2c5678083029e 0x15e545827500ae 0x15c0fa8a650149 0x15e54581bd00a2) (w 0x1c005800d06bd 0x37c015835e800f 0x2e02b80ad00a2 0x7ea006c2810159)) (q (w 0xf3a041c8c3036e 0x2e4034801f1652 0x4fc025808306be 0x2b402880170272) (w 0x15c056828100ae 0x48c08f835e803f 0x15c006404b815a 0x8446482b48107))) (q (q (w 0x1a440e80ff0066 0x4e409f804b01c2 0x14400b801f0106 0x7e02b8007015a) (w 0xce1fb80e11245 0x12c006858f051d 0x2b402884490066 0x12e00f8057000e)) (q (w 0x5c1fb82eb07a9 0x2c02b8051006e 0x15c006828e806f 0x1f3c417801280d3) (w 0x1d9c20486c300aa 0x1f3447587d303ce 0x8ec02581310e52 0x74c1fb8a8907b2)))) (q (q (q (w 0xcc409a81070496 0x7c00380ff103a 0x1a40f9800d015a 0x144005803701fa) (w 0x1024413400d80ae 0xa4c2b34055905e 0x3409580550026 0x74c507806903e6)) (q (w 0x92c1ec83f71512 0xdc07e80ff0476 0x1c05680510016 0x1e025801f00ae) (w 0x8ec204815b0f81 0x10ac20c801b01fa 0xb4c1ea83d9020e 0xf5c1b4801701c2))) (q (q (w 0xb4c1ea8a89105e 0x2bb401980e1002e 0x230c593800503a6 0x12c0db81f3026a) (w 0x15c056801f0502 0xa041478051000e 0x1a2002c057015a 0xd9c3ec400783e6)) (q (w 0xf5401082f0801b 0x11a009c0170206 0x92c53580130056 0x1405e801707f2) (w 0x4e02b80ad00a2 0x2e02880e10015 0x2c840ed853906bd 0x554425401b802e))))) (q (q (q (q (w 0x184c334800915da 0x74c1d5824901c6 0xd2400b83d50256 0x8ec0058013011a) (w 0x2efc361800701f6 0x2b4028800510ce 0x14b400d400980ae 0x60c16586c303ce)) (q (w 0x26c04e82d30f9e 0x2341a48aed0132 0x2f400483d50da6 0x3ec02b80ad000e) (w 0x5c028800510ce 0x3dc3b340058016 0x176c09340078fa2 0x6b41b2856b06c6))) (q (q (w 0xb7c34e823f047a 0x2bba004c3df048a 0x81456786d90e1e 0x4e125859e8017) (w 0x2a200dc19b0d85 0x2cc405b401f805e 0x1f42010c2f70242 0x79c037402b8016)) (q (w 0x20643de402f811a 0xde06e84fe8067 0x6b2023c3df13fd 0x2efc056404b896e) (w 0x2625c800880a3 0x75c0b3815916fd 0x2e5c148823b035e 0x15c4028834903da)))) (q (q (q (w 0x5c2de8011011a 0x4843324011803e 0xb1c3f040178906 0x14601c87c2803f) (w 0x8da02ac01113a9 0x18436140578022 0x3d4543832880d3 0xf6404e80ce80df)) (q (w 0x23e00889d88107 0x1ba04bc0111649 0x1b0a037c0110a52 0x2bc00e409b80ae) (w 0x44096820b038e 0x2760088822803b 0x11417780ef12e5 0x1160bb8a190022))) (q (q (w 0x25cc2b88369008d 0x11600882ef008a 0x1ba023c0970d85 0x21c1a7406f820e) (w 0x1dd2050c0110a52 0x1dcc3b6876f033a 0x2a60088adc814b 0xca057c0110321)) (q (w 0x4449a40b1953a 0x14ec06d803e816b 0x178413582bf01aa 0xfe12786590c9e) (w 0x1d418b83e30ca9 0x98c024814500f6 0x2922024c0050ae2 0x100c020827107c6)))))))) (q (q (q (q (q (q (q (w 0x35421b84350092 0x93c32c85e10c9e 0x1d60028571057e 0x118c17d83250091) (w 0x195400a88b080f7 0xebc1f183ad00e2 0xbf406d8020802b 0x1964068807b062e)) (q (w 0xdcc0718669049e 0x54010c0050ae2 0x142b8835705fa 0x19a425c88090bc2) (w 0x1964066815b01c6 0x840244015849e 0xf7c01f83550082 0x196432780050ae2))) (q (q (w 0xecc3994021849e 0x1060af81630e5a 0x2c32024c00f0d85 0x1c63b387d909be) (w 0x86c09b86150485 0xdc158815d0312 0x1ee1008b690226 0x2ba205bc1e91389)) (q (w 0x65c2a883270242 0x1a05cc24d0cea 0x50c003c8490016 0x8ec148803b03be) (w 0x38c2ee80dd16d2 0x142b882490c02 0xa4a005c08d0692 0x2943ba826913e2)))) (q (q (q (w 0x2e00587730106 0x9a4142807d0125 0x8045b4823b051a 0x178c07185dd01ba) (w 0xd2400285710492 0x1bc16c4093811a 0x1d9c4ff88d506d2 0x37400580930106)) (q (w 0x142b8824f0c9e 0x2e008808d0692 0x3d413883710665 0xda037c0dd056e) (w 0x24e0bb852915c6 0x2963b280830689 0x177406e806f0126 0xd24002857101c6))) (q (q (w 0x2e361800b011a 0x8742b6805b0079 0x5bc0b4836906ea 0x1a4401b854f0a96) (w 0x80407182170bba 0x3d4075403d81ba 0xf4037c3490106 0x20e1a480050ae2)) (q (w 0x20a049c08505fd 0x1b0c0468a0908f6 0xa04048400b8016 0x2da411d828d0076) (w 0x15c406e80e30bba 0x20e0468349000a 0x2341a480dd014a 0x2e00580050ae2))))) (q (q (q (q (w 0x3d408b80f300f5 0x5dc01584b5067a 0x3745b485850a52 0x177401b816f02ce) (w 0xd24002857101c6 0x11ec01e407b811a 0x142b8807b1412 0xf6361808d0692)) (q (w 0xb5443180bd15a5 0xe1c012867680f7 0x960088529096a 0x9416a877f00f5) (w 0x10040468a5d0892 0x1dfa012c75f0006 0xc3404e87570126 0x554363802502ee))) (q (q (w 0xf43b3833f11aa 0x2c00884010a52 0xd12012c0830017 0x943b2876708f2) (w 0x15c4046834901ba 0xf92005c00b000a 0x80410b80258476 0x15c4046834901ba)) (q (w 0x1ee005803d800a 0x21c22281b103b1 0x1b1c3bf80a103da 0x23540aa81770352) (w 0x1d7c3b3806f067e 0x2c294808d00f6 0x1be00580530802 0x29403dc02516d1)))) (q (q (q (w 0xd2406e80e30bba 0x2c0028571011a 0x2e005805300de 0x734424847f00b5) (w 0x92430080e30d22 0x714080828880b7 0x8742a5406f83be 0x1bc424805b08fe)) (q (w 0x5bc0b481470cca 0x178c11d80c1006e 0x44c2ee86910c02 0x38c12482170286) (w 0x37424a82010112 0x142b8808d0692 0x16e00584d70016 0x1b0c005803d09ad))) (q (q (w 0x19941b7400b80b6 0x640898147023a 0x1a4410082db00fa 0x57412485e301c6) (w 0x50c3be401982de 0x66037801906c2 0x8ec01b83e50d86 0x85c2ee86010bc6)) (q (w 0x15c406e80e30492 0x2341a48201000a 0xa04073403d892a 0xc22f8863017a) (w 0x440fa87490ebe 0x1dd44cf829280b7 0x6343b980cf008a 0x1d24224864f02ee)))))) (q (q (q (q (q (w 0x1b1c02d875f03ea 0xd24002824f02aa 0x1d9c46a833f011a 0x1112022c00b007a) (w 0x11402682b500ca 0x16c3b08569020e 0x1b0c3af80dd0892 0x7d43a4833f177e)) (q (w 0x178400581550d8e 0xf43b388d5049e 0x2341a480050ae2 0x4c06740458022) (w 0xd143b2401387b2 0x2341a480dd008a 0x1d9c19f80130ae2 0x2e002800b007a))) (q (q (w 0x9242f186010031 0x80406e82170476 0x15c407185dd006e 0x4e0468349000a) (w 0x55c0a581bf1359 0x1c4c0c3816f0292 0x45c06081cd11c6 0x177406e81430212)) (q (w 0x9242f1860101c6 0x660cb80050ae2 0x16a406087bf00a1 0x3740a181190b76) (w 0x26b201ec0050ae2 0x5bc14481490476 0x1efc14281df03c2 0x16ec01e800711c6)))) (q (q (q (w 0x17740a18119022e 0x15c4124860101c6 0xac0468349000a 0x46429b8032800f) (w 0x12441ed8124808b 0x2c3415c89ff05f2 0x8541b484e500e2 0x199432484290902)) (q (w 0x2e40a5814705ea 0x44c06088e302de 0x3740838143022e 0x93c327802b032e) (w 0x93433a82490c02 0x4420080050ae2 0x1e7401c87a8809b 0x10601385690082))) (q (q (w 0x178401580dd009a 0x1360028571049e 0xbd4212844b0031 0x44c471816f0172) (w 0x18040838143022e 0x9ca00cc0110492 0x7fc0a781370c4a 0x1e4039872503f2)) (q (w 0x15a404a832f1712 0x168400c80518652 0x2c06e8495009a 0x178401586c3011e) (w 0xd240028571049e 0xf4020404d811a 0x15c412785e101ba 0x1c048403d800a))))) (q (q (q (q (w 0xf42d08051000f 0xac12785e1009a 0x15c4046834901ba 0xf6361808f000a) (w 0x28cc0b384110459 0x50c4fb830b056a 0x38c2ee852301ba 0x142b882490c02)) (q (w 0x82455781028083 0x8b411581f70476 0xad4519803502ce 0x148c189830b0516) (w 0x54c3758279025a 0xca42b48b89126e 0x4b436180dd0082 0x38c2ee824f0bc2))) (q (q (w 0x236c1a480050ae2 0xf4047801d0a46 0x2c200ec08d0016 0x297c4c240358232) (w 0x196409685230f52 0x12a020c799049e 0x9841ef80670ac2 0xaec14280430f4e)) (q (w 0x2e240a7870b0082 0x178401a83290ad2 0x374122824f0d3a 0x142b8808d0692) (w 0xf409686c3011e 0x42a005c01d0016 0x85c116823b02ce 0x9242f180e30bba)))) (q (q (q (w 0x15404b800a803b 0x55456786c68017 0x2c01ac76711aa 0xf62258a6c8017) (w 0xd240098171006d 0x4e04680050ae2 0x1fb201bc0e30bba 0x109201cc7db0072)) (q (w 0x44225803d1232 0xe601c87e6807b 0x1060cb83110182 0x5c40ef89f90455) (w 0x9a401c80438196 0x50c197809502c2 0x180407185dd0082 0xe604683490492))) (q (q (w 0x65c0a183110031 0x85415283028033 0x191431d86370172 0x4088813d0086) (w 0x1cc0b081ff04d2 0xca4197809500f2 0x37401c80190ad2 0x193c2ee86010692)) (q (w 0x93c07182490bc2 0x23420080b30ae2 0xdc015800b090e 0x53c13940018d86) (w 0x1dc02186290f9e 0x9a42ee86010b42 0xca40b081f903fe 0x25407182490072))))))) (q (q (q (q (q (q (w 0xd2400380dd065e 0x1b0c00080050ae2 0x6015800b011a 0xfcc1428b97104d) (w 0x2efc1f940078016 0x1ea00cc00b0002 0xd24002857101ba 0x12641d94039811a)) (q (w 0x944d68b7f04ae 0x23400283490ae2 0xaac136856e804b 0xf6c1ef86970816) (w 0x854112863508ea 0xd242b880dd004a 0x44c08c824f0c9e 0x1407185dd0072))) (q (q (w 0x2b3c58c4025811a 0xadc0574039801a 0x84c0c582250f46 0x1bdc09580bf0ff2) (w 0x54c0158039004a 0x15c406e8001001e 0x14127864f0692 0xc0a00cc019011a)) (q (w 0x126427184e70646 0x18f43248215057e 0x95c0038175028e 0x26b45bf8b6902c2) (w 0x44c00c83e50476 0x3c0158119022e 0xd242b880dd0002 0x38c2ee824f0c9e)))) (q (q (q (w 0x234002824d0cea 0x6606e803a800f 0x26b40fb8053040d 0x142b883e50476) (w 0x1774243808d0692 0xd24003801901c6 0x40028571011a 0x6000887f0016)) (q (w 0x58c00b400780ae 0x9601b86c2802f 0x2c20e4037805e 0x5c442d83108073) (w 0x2140e5862a8077 0x28240018b2d0ada 0x50c01d86d70072 0xd242b880dd020e))) (q (q (w 0x1b0c000803702aa 0x1400380e30bba 0x90a001c00b011a 0x186424e80ab0972) (w 0x29c0fc8077002e 0x1c945b7822d0456 0x177404680270f3e 0x17842b480e30cd2)) (q (w 0xca40398079049e 0x1ac596802781ba 0x1c36180030652 0x426e8153006e) (w 0x142b880dd0016 0x24e2001c08d0692 0x149c00e81ed1412 0x7f410080130d86))))) (q (q (q (q (w 0x1f4c1a4857101ba 0x23400280e30bba 0x3740a1803a800f 0x1c8201bc0050ae2) (w 0x1cc5c480170c3a 0xdc194806b00f2 0x1b0c03188f503fe 0x1774334800700ae)) (q (w 0x137400187cf01c6 0x15c406e800b0002 0xe0468349000a 0x6400e81ed0089) (w 0x80400986c30a4e 0xd242b880dd0002 0x1407185dd0006 0xec0b54007811a))) (q (q (w 0x3740a180911042 0x177400183490ae2 0x2c046800501c6 0xb344e5822a8027) (w 0x7640ed819302ce 0x15c200cc0e30bba 0xad2004c0050012 0x92c05b805f11f2)) (q (w 0x97201cc0110466 0x10c434b816d098a 0xdac0638077026e 0x89411782b706e6) (w 0xc1c01c87eb07be 0x1cac3f385e50f82 0x193c122869d0fb6 0x1e4035824f0cb2)))) (q (q (q (w 0x15c406e832900e6 0x14940468349000a 0x123c0a440398022 0x29c00b81bb0156) (w 0xe40b8822d0456 0x1b0c013807900e6 0x1c009832900ae 0x137407185dd0cd2)) (q (w 0x15c406e800b0002 0xc0468349000a 0x264369401382a6 0xd24293801903da) (w 0x52200cc06b011a 0x7fc11580170156 0x18c47a807900e6 0x177433480190d86))) (q (q (w 0xcc07180070652 0xc00987cd0f9e 0x374005800109ba 0x2341a480050ae2) (w 0x5cc01e87ec8003 0x232c0b887db07e6 0x41c08c8ba502ba 0x65c046833d0402)) (q (w 0x92430080e30bba 0x1b0c005824d0cea 0x1e0f7801c8007 0x15c406e80010a42) (w 0xc0468349000a 0x2341a482010056 0x15c406e80068007 0x940468349000a)))))) (q (q (q (q (q (w 0x146c04683490402 0x432001c0010006 0x1e005808d0a42 0x5bc0a5860303c9) (w 0x3040e688e302d2 0xd242b880dd0286 0x141248601032e 0x2043cf4013811a)) (q (w 0x1e403980430172 0x15a40ff826900d6 0x4c19780950652 0x9242f085dd0c02) (w 0x1c361824f01c6 0x2c000852f0056 0xd24002857101ba 0x440018155011a))) (q (q (w 0x14fc269804e800f 0x146c12580b70a82 0x604123401383ea 0x52c0a3866f0c92) (w 0x44c08c82c10572 0x642b6879e8033 0xf7c112822f06d2 0x208436b80130fd6)) (q (w 0x193c2ee80370bca 0x93c07180c10d3a 0x15c406e852f048a 0x5540468349000a) (w 0x2c01788b30d86 0x41c0008003000e 0x9a402e40138286 0x5c11d80ab0512)))) (q (q (q (w 0x2dbc0fa80a70456 0x23449b879f0f3a 0x6607186690bba 0x28c174803105b9) (w 0x1b5c0fa8adb06a2 0x7600880050bca 0x6ec03b848f02c9 0x5c0b081f90156)) (q (w 0x5c4053822d0456 0x1e40398019003a 0x1774334806b00fe 0x15c406e80e30652) (w 0x5e0468349000a 0x146c01786c30026 0x554001800709ba 0xb32001c0010016))) (q (q (w 0x65c01b804304d2 0x92436185dd0c02 0x374015800f01c6 0x2341a480050ae2) (w 0x56401b40078f9e 0xd2400080610d86 0x2c00187cf011a 0x8040368016801f)) (q (w 0xbc36180630652 0x1c26e851b001e 0x15c41a480dd0006 0x4005808d000a) (w 0x441724001806a 0x1e0088b228007 0x1b0a005c08b0d85 0x2a4361400f8a5a))))) (q (q (q (q (w 0x4e09786c28023 0x1b0a00bc17d0d85 0xbc361401982f6 0x9602986c2803b) (w 0x22013c0050ae1 0x1c16e402f8d82 0x2003c00f0022 0x1f1c000400f8036)) (q (w 0xc64ac80008037 0x2019c14d0001 0x5c00040138026 0x604f8000802f) (w 0x1c5437f87130011 0x53c0148b190e3a 0x1402480010036 0x9404d8349001e))) (q (q (w 0x4200dc069011a 0x2e0058019005a 0x1e7a007c00f0061 0x5fc00487c10cfe) (w 0x8941948b3309fa 0x2434127865901ba 0x2601383df04a6 0x1f9c3e280210f45)) (q (w 0xf7c00f80090e5e 0x1a7400e802b0c22 0x40138107048a 0x6c00180050692) (w 0x140004003801e 0x1c02c800a8003 0x1a0c035801705da 0x37400082450652)))) (q (q (q (w 0x41c0098005004e 0x1f5c3e9874d001e 0x1600d80030f9e 0x1f6403a803f0029) (w 0x143cd80270002 0x1f3c3e687290f7a 0x41c00187d30fae 0x1a4012801b001e)) (q (w 0x2b2001c047011a 0x298c26540058066 0xcc5764005800a 0x1e01980ad0e1e) (w 0xbc4134009811e 0x4ac1ef8155003e 0x8c0718817004e 0x1400681d30012))) (q (w 0x23400180330692 0x380b50002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h86 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573160 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4167,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1248,Z2276,Z3543⟩,⟨Z329,(R u96 (R u86 Z1540 86) 96),Z2512,Z3823⟩,⟨Z615,Z1872,Z2767,Z3943⟩,⟨(R (R Z966 u81 81) u84 84),Z2094,(R (R Z3016 u90 90) u114 114),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R Z2323 u125 125),Z3595⟩,⟨(R (R Z403 u80 80) u104 104),(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨Z652,(R u34 Z1910 34),(R u127 Z2841 127),Z3983⟩,⟨(R u86 Z1057 86),(R u98 Z2152 98),Z3177,Z4109⟩⟩,⟨⟨(R u1 Z206 1),Z1404,Z2349,Z3686⟩,⟨(R (R Z509 u66 66) u90 90),Z1764,Z2656,Z3898⟩,⟨(R u16 (R u15 Z725 15) 16),Z1997,(R (R Z2910 u104 104) u128 128),Z4034⟩,⟨(R u86 Z1126 86),Z2203,(R u63 Z3265 63),Z4127⟩⟩,⟨⟨Z282,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3765⟩,⟨Z547,(R u40 (R u34 Z1800 34) 40),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2021 40),Z2965,Z4053⟩,⟨Z1189,Z2230,Z3337,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1274,(R Z2299 u61 61),Z3572⟩,⟨Z342,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2538 u81 81) u114 114),Z3830⟩,⟨(R u15 Z621 15),Z1882,Z2782,Z3948⟩,⟨(R u18 Z972 18),Z2106,(R Z3092 u59 59),Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u31 31) u59 59),(R Z2328 u125 125),Z3603⟩,⟨(R u1 Z421 1),(R u98 Z1730 98),Z2630,Z3874⟩,⟨Z664,(R u98 Z1936 98),(R u127 Z2849 127),(R Z3999 u112 112)⟩,⟨Z1064,(R u98 Z2163 98),(R Z3201 u61 61),Z4113⟩⟩,⟨⟨(R u65 Z221 65),Z1430,Z2364,Z3706⟩,⟨Z516,Z1777,Z2670,Z3904⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2005 u104 104),(R (R Z2933 u59 59) u61 61),Z4039⟩,⟨Z1141,Z2211,(R u63 Z3270 63),Z4131⟩⟩,⟨⟨(R u86 Z293 86),Z1500,(R u63 (R u15 Z2402 15) 63),Z3787⟩,⟨(R Z561 u79 79),(R u98 Z1828 98),Z2729,Z3926⟩,⟨Z922,Z2064,Z2972,Z4057⟩,⟨(R u86 Z1211 86),Z2239,Z3463,Z4155⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1285 u81 81) u90 90),Z2304,Z3578⟩,⟨(R Z350 u79 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z628,Z1894,(R u86 Z2789 86),(R Z3952 u112 112)⟩,⟨(R u18 Z985 18),Z2115,Z3111,Z4099⟩⟩,⟨⟨Z172,Z1375,Z2332,Z3639⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),(R Z2642 u123 123),Z3881⟩,⟨Z671,(R u98 Z1949 98),Z2870,Z4013⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1452,(R Z2376 u112 112),Z3724⟩,⟨Z522,Z1789,Z2681,Z3908⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z2009 u104 104),Z2946,Z4044⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2219 u123 123),Z3319,(R Z4136 u112 112)⟩⟩,⟨⟨Z310,Z1519,(R (R Z2430 u79 79) u112 112),Z3799⟩,⟨(R u16 Z572 16),(R u98 Z1841 98),(R Z2748 u125 125),(R Z3931 u112 112)⟩,⟨Z935,Z2076,Z2990,Z4062⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2252,Z3488,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),Z2311,Z3586⟩,⟨(R u40 (R u16 Z362 16) 40),(R u34 (R u1 Z1668 1) 34),Z2610,Z3849⟩,⟨(R u15 Z634 15),Z1903,(R u86 Z2799 86),Z3957⟩,⟨Z1039,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128),Z4104⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1393 u95 95) u123 123),Z2339,Z3651⟩,⟨(R u65 Z450 65),Z1751,Z2652,Z3885⟩,⟨(R Z720 u80 80),(R u40 Z1962 40),(R Z2881 u55 55),Z4023⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2197,(R u63 Z3235 63),Z4122⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u61 61),(R Z2381 u112 112),Z3739⟩,⟨(R u15 Z529 15),Z1794,(R (R Z2697 u84 84) u114 114),Z3913⟩,⟨(R u16 Z795 16),(R u40 Z2016 40),(R (R Z2960 u123 123) u125 125),Z4048⟩,⟨(R Z1179 u95 95),Z2223,Z3327,(R Z4140 u112 112)⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1530 96),(R u40 (R u16 Z2453 16) 40),Z3806⟩,⟨Z605,Z1855,(R Z2752 u125 125),Z3937⟩,⟨Z962,Z2086,Z2997,Z4080⟩,⟨Z1236,Z2259,Z3536,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,Z2281,Z3545⟩,⟨Z330,(R u96 (R u86 Z1541 86) 96),Z2513,Z3826⟩,⟨(R Z616 u80 80),Z1874,(R Z2778 u22 22),Z3944⟩,⟨(R (R Z967 u81 81) u84 84),Z2096,(R (R Z3017 u90 90) u114 114),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1343,(R Z2325 u125 125),Z3596⟩,⟨(R (R Z404 u80 80) u104 104),(R u98 (R u65 Z1695 65) 98),Z2621,Z3866⟩,⟨Z653,(R u34 Z1911 34),(R u127 Z2843 127),Z3985⟩,⟨(R u86 Z1058 86),(R u98 Z2154 98),(R Z3198 u61 61),Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R Z1420 u32 32),Z2361,Z3697⟩,⟨(R (R Z510 u66 66) u90 90),Z1765,Z2657,Z3900⟩,⟨(R u16 (R u15 Z726 15) 16),Z1999,(R (R Z2911 u104 104) u128 128),Z4036⟩,⟨Z1129,Z2205,(R u63 Z3266 63),Z4128⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3773⟩,⟨Z554,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2025 40),Z2966,Z4054⟩,⟨Z1192,Z2231,Z3339,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1280,(R Z2300 u61 61),Z3574⟩,⟨Z345,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2539 u81 81) u114 114),Z3832⟩,⟨(R u15 Z622 15),Z1886,(R u86 Z2783 86),Z3949⟩,⟨(R u18 Z974 18),Z2109,(R Z3093 u59 59),Z4094⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u31 31) u59 59),Z2329,Z3613⟩,⟨(R u1 Z423 1),(R u98 Z1731 98),Z2633,Z3875⟩,⟨(R Z665 u79 79),(R u98 Z1937 98),(R u127 Z2850 127),Z4005⟩,⟨Z1069,Z2170,Z3220,Z4114⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),Z2365,Z3719⟩,⟨(R u15 Z518 15),Z1778,Z2673,Z3905⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z2006 u104 104),(R (R Z2934 u59 59) u61 61),Z4040⟩,⟨(R (R Z1151 u31 31) u55 55),Z2214,(R u63 Z3272 63),Z4132⟩⟩,⟨⟨Z300,Z1506,(R u127 Z2420 127),Z3789⟩,⟨(R Z563 u79 79),(R u98 Z1829 98),Z2739,Z3928⟩,⟨Z924,Z2065,Z2977,Z4059⟩,⟨(R u86 Z1212 86),Z2240,Z3465,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1286 u81 81) u90 90),Z2306,Z3579⟩,⟨(R Z351 u79 79),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3839⟩,⟨(R u15 Z630 15),Z1898,Z2793,Z3953⟩,⟨Z1023,Z2116,Z3112,Z4100⟩⟩,⟨⟨Z176,(R (R Z1389 u95 95) u123 123),Z2333,Z3641⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R Z2645 u123 123),Z3882⟩,⟨Z707,(R Z1955 u104 104),(R u40 Z2871 40),Z4015⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u65 Z233 65),Z1453,(R Z2377 u112 112),Z3733⟩,⟨(R u15 Z524 15),Z1790,Z2690,(R Z3909 u112 112)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2010,Z2947,Z4045⟩,⟨Z1161,(R Z2220 u123 123),Z3321,(R Z4137 u112 112)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1526 u22 22) u32 32),(R u40 Z2446 40),Z3800⟩,⟨(R u16 Z584 16),(R Z1850 u104 104),Z2749,Z3934⟩,⟨Z936,Z2077,Z2991,Z4063⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2253,Z3493,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),Z2313,Z3589⟩,⟨(R u40 (R u16 Z373 16) 40),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z638,Z1904,(R u127 Z2834 127),Z3958⟩,⟨(R u86 Z1051 86),(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128),(R Z4105 u112 112)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1394,Z2341,Z3665⟩,⟨(R u65 Z452 65),Z1752,Z2653,Z3886⟩,⟨(R Z721 u80 80),Z1971,(R (R Z2906 u104 104) u128 128),(R Z4025 u112 112)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2198,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4123⟩⟩,⟨⟨Z244,(R (R Z1470 u31 31) u61 61),Z2382,Z3741⟩,⟨(R u15 Z530 15),Z1795,(R (R Z2699 u84 84) u114 114),Z3914⟩,⟨(R (R u16 Z803 16) u32 32),(R u40 Z2017 40),(R (R Z2961 u123 123) u125 125),Z4049⟩,⟨(R Z1180 u95 95),Z2224,Z3328,Z4141⟩⟩,⟨⟨(R u15 Z318 15),(R u86 Z1534 86),Z2488,Z3809⟩,⟨Z607,Z1866,Z2753,Z3938⟩,⟨Z963,Z2089,Z3003,Z4081⟩,⟨Z1239,Z2265,Z3538,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1254,Z2294,Z3546⟩,⟨Z333,(R u96 Z1542 96),Z2525,Z3828⟩,⟨(R Z617 u80 80),Z1880,(R Z2779 u22 22),Z3945⟩,⟨(R Z969 u81 81),Z2102,Z3071,Z4091⟩⟩,⟨⟨(R u65 Z126 65),Z1355,(R Z2326 u125 125),Z3598⟩,⟨(R (R Z405 u80 80) u104 104),(R u34 Z1719 34),Z2623,Z3868⟩,⟨Z654,(R u40 (R u34 Z1916 34) 40),(R u127 Z2846 127),Z3993⟩,⟨(R u86 Z1059 86),(R u98 Z2157 98),(R Z3199 u61 61),Z4111⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1426 96),Z2362,Z3703⟩,⟨Z512,Z1768,Z2664,Z3901⟩,⟨(R u16 (R u15 Z729 15) 16),Z2000,Z2912,Z4037⟩,⟨Z1130,Z2207,(R u63 Z3267 63),Z4129⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1497 u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3774⟩,⟨Z558,(R u40 (R u34 Z1811 34) 40),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u40 Z2028 40),Z2968,Z4055⟩,⟨(R (R Z1208 u22 22) u32 32),Z2233,Z3341,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1282 u81 81) u90 90),(R Z2302 u61 61),Z3575⟩,⟨(R Z347 u79 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z624,Z1892,Z2787,Z3950⟩,⟨(R u18 Z981 18),Z2112,(R Z3094 u59 59),Z4095⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1367 u31 31) u59 59),Z2330,Z3620⟩,⟨(R u1 Z424 1),(R u98 Z1732 98),Z2636,Z3877⟩,⟨(R Z666 u79 79),(R u98 Z1938 98),(R u127 Z2852 127),Z4007⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2172,Z3222,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1444 u84 84) u90 90),Z2374,Z3721⟩,⟨(R u15 Z519 15),Z1780,Z2678,Z3906⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z2007 u104 104),(R (R Z2935 u59 59) u61 61),(R Z4041 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2217 u123 123),Z3317,(R Z4133 u112 112)⟩⟩,⟨⟨(R u15 Z308 15),Z1507,(R u127 Z2422 127),Z3792⟩,⟨(R Z564 u79 79),(R u98 Z1839 98),Z2745,Z3929⟩,⟨Z926,Z2067,Z2978,Z4060⟩,⟨(R u96 Z1216 96),Z2242,Z3467,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),Z2307,Z3581⟩,⟨(R Z352 u79 79),(R u34 (R u1 Z1663 1) 34),Z2594,Z3840⟩,⟨(R u15 Z631 15),Z1900,(R u86 Z2794 86),Z3955⟩,⟨Z1037,(R u34 Z2119 34),Z3113,Z4102⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),Z2335,Z3642⟩,⟨(R u65 Z447 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2646 u123 123),Z3883⟩,⟨(R Z718 u80 80),Z1958,Z2872,Z4020⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2195 u59 59),(R (R Z3226 u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z237 65),Z1455,(R Z2378 u112 112),Z3735⟩,⟨(R u15 Z525 15),Z1791,(R (R Z2695 u84 84) u114 114),Z3910⟩,⟨(R u16 (R u15 Z786 15) 16),(R u40 Z2013 40),Z2948,Z4046⟩,⟨Z1167,(R Z2221 u123 123),Z3323,(R Z4138 u112 112)⟩⟩,⟨⟨(R u15 Z315 15),(R u96 (R u86 Z1528 86) 96),(R u16 Z2448 16),Z3803⟩,⟨Z594,Z1852,(R Z2750 u125 125),Z3935⟩,⟨Z937,Z2080,Z2992,Z4064⟩,⟨(R u96 Z1228 96),Z2257,Z3495,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1303 18),Z2315,Z3591⟩,⟨(R (R Z401 u80 80) u104 104),(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨Z650,Z1905,(R u127 Z2837 127),Z3959⟩,⟨(R u86 Z1052 86),(R u98 Z2148 98),(R Z3121 u123 123),Z4106⟩⟩,⟨⟨Z194,Z1398,Z2343,Z3670⟩,⟨Z486,Z1754,Z2654,Z3895⟩,⟨Z722,(R Z1984 u55 55),(R Z2907 u128 128),Z4030⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2200,(R u127 Z3260 127),(R Z4124 u112 112)⟩⟩,⟨⟨Z275,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3756⟩,⟨(R u15 Z531 15),Z1796,Z2700,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2019 40),(R Z2962 u123 123),Z4051⟩,⟨(R Z1181 u95 95),Z2226,Z3333,Z4143⟩⟩,⟨⟨Z319,(R u86 Z1535 86),Z2499,Z3810⟩,⟨(R Z612 u80 80),Z1867,Z2755,Z3939⟩,⟨(R (R Z964 u81 81) u84 84),Z2091,(R (R Z3013 u90 90) u114 114),Z4082⟩,⟨Z1242,Z2269,Z3539,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1259,(R Z2297 u61 61),Z3553⟩,⟨Z336,(R u96 Z1643 96),(R (R Z2537 u81 81) u114 114),Z3829⟩,⟨Z618,Z1881,Z2781,Z3947⟩,⟨(R u18 Z971 18),Z2103,Z3086,Z4092⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3602⟩,⟨(R u1 Z417 1),(R u34 (R Z1729 u2 2) 34),Z2624,Z3873⟩,⟨Z663,(R u34 Z1922 34),(R u127 Z2847 127),Z3995⟩,⟨Z1063,(R u98 Z2160 98),(R Z3200 u61 61),Z4112⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1427 96),Z2363,Z3704⟩,⟨Z515,Z1769,Z2665,Z3902⟩,⟨(R u15 Z735 15),Z2003,Z2922,Z4038⟩,⟨Z1132,Z2209,(R u63 Z3269 63),Z4130⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1499 u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3786⟩,⟨(R Z559 u79 79),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z917,(R u40 Z2031 40),Z2969,(R Z4056 u112 112)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2235,Z3462,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1283 u81 81) u90 90),Z2303,Z3577⟩,⟨(R Z348 u79 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z626,Z1893,(R u86 Z2788 86),Z3951⟩,⟨(R u18 Z983 18),Z2114,(R Z3096 u59 59),Z4096⟩⟩,⟨⟨Z139,Z1370,Z2331,Z3632⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),(R Z2641 u123 123),Z3880⟩,⟨(R Z670 u79 79),(R u98 Z1948 98),Z2859,Z4009⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2174,Z3223,Z4116⟩⟩,⟨⟨(R u65 Z231 65),Z1447,Z2375,Z3722⟩,⟨Z521,Z1781,Z2679,Z3907⟩,⟨(R u16 (R u15 Z781 15) 16),(R Z2008 u104 104),(R (R Z2938 u59 59) u61 61),Z4042⟩,⟨(R (R Z1154 u31 31) u55 55),Z2218,Z3318,(R Z4135 u112 112)⟩⟩,⟨⟨(R u15 Z309 15),Z1510,(R u127 Z2425 127),Z3793⟩,⟨Z565,(R u98 Z1840 98),(R Z2747 u125 125),Z3930⟩,⟨Z934,Z2070,Z2989,Z4061⟩,⟨(R u96 Z1217 96),Z2243,Z3472,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),Z2309,Z3585⟩,⟨Z353,(R u34 (R u1 Z1666 1) 34),Z2598,Z3848⟩,⟨(R u15 Z632 15),Z1901,(R u86 Z2795 86),Z3956⟩,⟨Z1038,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128),Z4103⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1392 u95 95) u123 123),Z2337,Z3644⟩,⟨(R u65 Z449 65),Z1746,Z2647,Z3884⟩,⟨(R Z719 u80 80),(R u40 Z1959 40),(R u40 Z2873 40),Z4022⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2196 u59 59),(R (R Z3227 u125 125) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z238 65),Z1464,(R Z2379 u112 112),Z3738⟩,⟨Z528,Z1792,(R (R Z2696 u84 84) u114 114),Z3912⟩,⟨(R u16 Z790 16),(R u40 Z2014 40),(R (R Z2959 u123 123) u125 125),Z4047⟩,⟨(R Z1177 u95 95),(R Z2222 u123 123),Z3325,(R Z4139 u112 112)⟩⟩,⟨⟨Z316,(R u96 Z1529 96),(R u40 (R u16 Z2450 16) 40),Z3805⟩,⟨Z595,Z1854,(R Z2751 u125 125),Z3936⟩,⟨Z961,Z2083,Z2994,Z4079⟩,⟨Z1235,Z2258,Z3496,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1306 18),Z2320,Z3594⟩,⟨(R Z402 u104 104),(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨Z651,(R u40 (R u34 Z1906 34) 40),(R u127 Z2840 127),Z3960⟩,⟨(R u86 Z1053 86),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128),Z4108⟩⟩,⟨⟨(R u1 Z205 1),Z1403,Z2345,Z3684⟩,⟨Z498,Z1763,Z2655,Z3896⟩,⟨(R Z723 u80 80),Z1996,(R (R Z2909 u104 104) u128 128),Z4032⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2201,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4125⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1473 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3763⟩,⟨Z542,Z1799,Z2710,Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2020 40),(R (R Z2964 u123 123) u125 125),Z4052⟩,⟨Z1182,Z2229,Z3335,Z4145⟩⟩,⟨⟨(R u15 Z320 15),Z1536,Z2511,Z3817⟩,⟨(R Z613 u80 80),Z1868,Z2761,Z3941⟩,⟨(R (R Z965 u81 81) u84 84),Z2093,(R (R Z3015 u90 90) u114 114),Z4084⟩,⟨Z1247,(R Z2275 u112 112),Z3540,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
