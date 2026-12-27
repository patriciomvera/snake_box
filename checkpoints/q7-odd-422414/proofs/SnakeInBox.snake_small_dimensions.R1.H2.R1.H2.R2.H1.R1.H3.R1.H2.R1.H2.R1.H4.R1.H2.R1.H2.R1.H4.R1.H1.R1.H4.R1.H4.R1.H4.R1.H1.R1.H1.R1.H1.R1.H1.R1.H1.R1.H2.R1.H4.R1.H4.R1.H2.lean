import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772698647) (lf 1859787) (lf 12214640694)) (node (lf 1543675923) (lf 1876181) (lf 3293443) (lf 1543675923)) (node (lf 19193348110) (lf 63228026200147) (lf 3277145) (lf 19193348110)) (node (lf 4094042157) (lf 9150593986187708924056) (lf 10200834072) (lf 4094042157))) (node (node (lf 9597689991) (lf 66524279021593) (lf 132506990739632) (lf 14362001475)) (node (lf 810733705035423890) (lf 15638012103) (lf 3359007) (lf 810733705035423890)) (node (lf 1400995) (lf 14564368595) (lf 3457383) (lf 1400995)) (node (lf 96768768688294) (lf 1843297) (lf 10940022812) (lf 96768768688294))) (node (node (lf 2885902347) (lf 1414163272302936090) (lf 134705476960436) (lf 126458199326806)) (node (lf 118209782145159) (lf 14832771277) (lf 3522863) (lf 118209782145159)) (node (lf 56628540203047) (lf 118761685926086) (lf 3342709) (lf 56628540203047)) (node (lf 16174686383) (lf 1876195) (lf 475171) (lf 16174686383))) (node (node (lf 3154239499) (lf 581699) (lf 1711438234930479196) (lf 136354475212896)) (node (lf 50031738724379) (lf 5436416017) (lf 3178821) (lf 50031738724379)) (node (lf 11879653543) (lf 53332287234073) (lf 3441023) (lf 11879653543)) (node (lf 1482805) (lf 1908841) (lf 11677491246) (lf 1482805)))) (node (node (node (lf 1597575) (lf 1396146124410372118) (lf 7584194637) (lf 136351656640566)) (node (lf 5570256915) (lf 6912811079) (lf 3482023) (lf 5570256915)) (node (lf 1286297) (lf 102157552558725185994768402) (lf 3539291) (lf 1286297)) (node (lf 15906218155) (lf 1558295504352788506) (lf 10201022488) (lf 15906218155))) (node (node (lf 11208417415) (lf 136901614297269) (lf 1666395641519816786) (lf 1876163)) (node (lf 1677910023) (lf 15638143177) (lf 3490079) (lf 1677910023)) (node (lf 1417379) (lf 16443449557) (lf 3285391) (lf 1417379)) (node (lf 1450033) (lf 1585337444088873040) (lf 13087506460) (lf 1450033))) (node (node (lf 13624270987) (lf 4094124077) (lf 13872528070710125068344) (lf 15033172058)) (node (lf 31337759301641) (lf 8707854109071898132620) (lf 3424567) (lf 31337759301641)) (node (lf 100617059377319) (lf 1777753) (lf 3449251) (lf 100617059377319)) (node (lf 11879653521) (lf 1892455) (lf 14362632278) (lf 11879653521))) (node (node (lf 385039) (lf 1630403) (lf 1711431637323710524) (lf 933989)) (node (lf 6107127819) (lf 62127843385361) (lf 3359055) (lf 6107127819)) (node (lf 15637815465) (lf 123709622509781) (lf 83572547584016) (lf 15637815465)) (node (lf 7852171315) (lf 66528037642281) (lf 123156980039726) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 101167352135830) (lf 16175177901) (lf 737338)) (node (lf 12013723795) (lf 127008023060679) (lf 3424519) (lf 12013723795)) (node (lf 1843353) (lf 116562394103954) (lf 3490145) (lf 1843353)) (node (lf 8707709976289488486540) (lf 6510321755) (lf 10201284632) (lf 8707709976289488486540))) (node (node (lf 22541666230281) (lf 136901614297241) (lf 2007157) (lf 16107724912)) (node (lf 3691175955) (lf 112163810721930) (lf 3309861) (lf 3691175955)) (node (lf 1482925) (lf 48934106587207) (lf 3482023) (lf 1482925)) (node (lf 62125695688745) (lf 1859683) (lf 15369207836) (lf 62125695688745))) (node (node (lf 24740957921293) (lf 12685058205) (lf 136905641107641) (lf 16107044954)) (node (lf 10330573011789929414664) (lf 183623811153990) (lf 3211577) (lf 10330573011789929414664)) (node (lf 127005875364007) (lf 66526963769431) (lf 3391869) (lf 127005875364007)) (node (lf 1466419) (lf 1612345298024710182) (lf 15033720928) (lf 1466419))) (node (node (lf 95667176464518) (lf 11953940565911115726914) (lf 1056865) (lf 15435972710)) (node (lf 10478020865789331144716) (lf 132506252353737) (lf 3277139) (lf 10478020865789331144716)) (node (lf 10994466657705893576714) (lf 136903762043081) (lf 117657408552976) (lf 10994466657705893576714)) (node (lf 12685058227) (lf 136904835915945) (lf 131953073193006) (lf 12685058227)))) (node (node (node (lf 2617368583) (lf 66524279136309) (lf 13577380161131920359472) (lf 15435874362)) (node (lf 1220629) (lf 5436416071) (lf 3424537) (lf 1220629)) (node (lf 352291) (lf 6241820755) (lf 3309923) (lf 352291)) (node (lf 1360113478899417102) (lf 6510321749) (lf 126454038577176) (lf 1360113478899417102))) (node (node (lf 2885787659) (lf 33539064422427) (lf 8121131061) (lf 14362034262)) (node (lf 5838921751) (lf 5436448781) (lf 3309867) (lf 5838921751)) (node (lf 1368103) (lf 1540279456911376406) (lf 3424627) (lf 1368103)) (node (lf 11879702701) (lf 827491) (lf 136349911810076) (lf 11879702701))) (node (node (lf 1140973575) (lf 1548473) (lf 136905573990584) (lf 15369764960)) (node (lf 7969822186296669536392) (lf 1712209) (lf 3506491) (lf 7969822186296669536392)) (node (lf 8486322021408760414342) (lf 66526963769429) (lf 3539325) (lf 8486322021408760414342)) (node (lf 63225878437907) (lf 127558852821190) (lf 16107462768) (lf 63225878437907))) (node (node (lf 10035389090457605750796) (lf 1745097) (lf 3162371) (lf 16643981426)) (node (lf 8117414155484147122316) (lf 1080987069898653840) (lf 3424599) (lf 8117414155484147122316)) (node (lf 11745452171) (lf 136904298930377) (lf 131951059927056) (lf 11745452171)) (node (lf 16443187381) (lf 9150634525732254580904) (lf 12214362166) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 1396146674501828646) (lf 1859755) (lf 126456051843126)) (node (lf 3422724115) (lf 1026937276964864194) (lf 3326211) (lf 3422724115)) (node (lf 19193315342) (lf 63228026216531) (lf 3359067) (lf 19193315342)) (node (lf 7315365933) (lf 1558296054712647754) (lf 10939990040) (lf 7315365933))) (node (node (lf 10134610055) (lf 11511025036863824265240) (lf 132506990543024) (lf 1597530)) (node (lf 954862087519248530) (lf 14564335817) (lf 3408159) (lf 954862087519248530)) (node (lf 1466531) (lf 14832804051) (lf 3539303) (lf 1466531)) (node (lf 96768768688270) (lf 12987084341976316444752) (lf 95667980976156) (lf 96768768688270))) (node (node (lf 9597722763) (lf 1414162721943142426) (lf 2039929) (lf 131955757547606)) (node (lf 819738705199775878) (lf 15906513101) (lf 3326259) (lf 819738705199775878)) (node (lf 56628003266567) (lf 118761685926038) (lf 3252619) (lf 56628003266567)) (node (lf 132503030849681) (lf 1908965) (lf 1335354) (lf 132503030849681))) (node (node (lf 122891) (lf 614467) (lf 1711438234930479164) (lf 15436914790)) (node (lf 3959644179) (lf 7584096337) (lf 3260741) (lf 3959644179)) (node (lf 12416524455) (lf 66526963769369) (lf 3473791) (lf 12416524455)) (node (lf 3825639475) (lf 66528037642343) (lf 13087653934) (lf 3825639475)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 7584194605) (lf 548922)) (node (lf 5570453523) (lf 6912925767) (lf 3514795) (lf 5570453523)) (node (lf 1286289) (lf 102158438020455122562727954) (lf 3318163) (lf 1286289)) (node (lf 12685025453) (lf 1810525) (lf 10201096216) (lf 12685025453))) (node (node (lf 13355901063) (lf 12416639145) (lf 1666395641519816754) (lf 15435874371)) (node (lf 3691192343) (lf 1663051) (lf 3522847) (lf 3691192343)) (node (lf 1417385) (lf 16443482325) (lf 3375473) (lf 1417385)) (node (lf 26941189365777) (lf 15101305041) (lf 117658213859356) (lf 26941189365777))) (node (node (lf 7453250302387237781643) (lf 4094124061) (lf 13872528070709319761976) (lf 827482)) (node (lf 48929945346057) (lf 5436432455) (lf 3473719) (lf 48929945346057)) (node (lf 100616656707719) (lf 53332287348821) (lf 3187075) (lf 100616656707719)) (node (lf 16174686377) (lf 1612345848116297798) (lf 737315) (lf 16174686377))) (node (node (lf 96216999387275) (lf 1663171) (lf 3129472) (lf 1876082)) (node (lf 6107389979) (lf 62128917192721) (lf 3440975) (lf 6107389979)) (node (lf 1400875) (lf 136903762043093) (lf 85771570872336) (lf 1400875)) (node (lf 4094107701) (lf 108807751488355205353373736) (lf 11677769774) (lf 4094107701)))) (node (node (node (lf 1597587) (lf 101167352037526) (lf 1974385) (lf 15033172026)) (node (lf 14161207443) (lf 127008023044231) (lf 3244301) (lf 14161207443)) (node (lf 1843345) (lf 117661905731730) (lf 3514795) (lf 1843345)) (node (lf 1433647) (lf 53332555816989) (lf 123155503644696) (lf 1433647))) (node (node (lf 40133852274697) (lf 16711622837) (lf 8121131123) (lf 933955)) (node (lf 5838659603) (lf 1679437) (lf 3326245) (lf 5838659603)) (node (lf 1876141) (lf 48934106587159) (lf 3506545) (lf 1876141)) (node (lf 62125695688721) (lf 13060754226330580041762) (lf 126454307012636) (lf 62125695688721))) (node (node (lf 9887797121270329483274) (lf 12684992669) (lf 136904835801273) (lf 933978)) (node (lf 10330573028832560988180) (lf 183623811153934) (lf 3359035) (lf 10330573028832560988180)) (node (lf 127005875298439) (lf 53332287348761) (lf 3416479) (lf 127005875298439)) (node (lf 32439284441139) (lf 128108608643271) (lf 15435874339) (lf 32439284441139))) (node (node (lf 1187857) (lf 1646787) (lf 8658034801) (lf 136354877866086)) (node (lf 10478164980977407000588) (lf 132505178546321) (lf 3342675) (lf 10478164980977407000588)) (node (lf 96218878664843) (lf 136903762043033) (lf 9664413712) (lf 96218878664843)) (node (lf 12148170901) (lf 136905372803273) (lf 11677876270) (lf 12148170901)))) (node (node (node (lf 4764852231) (lf 66524279136297) (lf 132507057856689) (lf 16107044922)) (node (lf 15944596496403) (lf 7047028807) (lf 3391773) (lf 15944596496403)) (node (lf 417827) (lf 7852433491) (lf 3342691) (lf 417827)) (node (lf 1360113478899384334) (lf 6510321741) (lf 131951596797976) (lf 1360113478899384334))) (node (node (lf 1812062219) (lf 32439015923739) (lf 112434528969722038816768052) (lf 123159664394326)) (node (lf 100615582834835) (lf 7315496973) (lf 3440943) (lf 100615582834835)) (node (lf 30239724216359) (lf 1540278906820018198) (lf 3473779) (lf 30239724216359)) (node (lf 132503030849709) (lf 860261) (lf 11677319203) (lf 132503030849709))) (node (node (lf 3154255887) (lf 1548465) (lf 136904768684216) (lf 126458870415456)) (node (lf 1946378251) (lf 6510223437) (lf 3522875) (lf 1946378251)) (node (lf 3825541159) (lf 53332287332377) (lf 3359103) (lf 3825541159)) (node (lf 92487031301390908245950482) (lf 127558852821158) (lf 1335410) (lf 92487031301390908245950482))) (node (node (lf 10035389090457605750792) (lf 1876169) (lf 3187075) (lf 10035389090457605750792)) (node (lf 1812127759) (lf 1080987069898621072) (lf 3473751) (lf 1812127759)) (node (lf 783720904639398026) (lf 136904298930329) (lf 9664610320) (lf 783720904639398026)) (node (lf 16443220149) (lf 9150666052578913616040) (lf 117659958689846) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146674501828630) (lf 129757540335786) (lf 131953610063926)) (node (lf 1812127763) (lf 1630279) (lf 3350935) (lf 1812127763)) (node (lf 157231907782670) (lf 50033618214931) (lf 3391835) (lf 157231907782670)) (node (lf 7315234829) (lf 1558296054712647706) (lf 95667712540696) (lf 7315234829))) (node (node (lf 11208351879) (lf 12416639157) (lf 132506722107568) (lf 15033172035)) (node (lf 1237015) (lf 15638077641) (lf 3440927) (lf 1237015)) (node (lf 1859747) (lf 16443416787) (lf 3178857) (lf 1859747)) (node (lf 96768768655502) (lf 1585337444088905816) (lf 100066027552796) (lf 96768768655502))) (node (node (lf 10403045515) (lf 1548349) (lf 13872528070710125199448) (lf 14362230870)) (node (lf 963853893275631750) (lf 14027432077) (lf 3359031) (lf 963853893275631750)) (node (lf 88859811084653856798556166) (lf 118761685827734) (lf 3375481) (lf 88859811084653856798556166)) (node (lf 16174686381) (lf 1941733) (lf 1597603) (lf 16174686381))) (node (node (lf 3154239495) (lf 680003) (lf 1711438234930348092) (lf 16107044965)) (node (lf 6107127827) (lf 6510223377) (lf 3293509) (lf 6107127827)) (node (lf 15637749927) (lf 66526426767385) (lf 3506559) (lf 15637749927)) (node (lf 4094074931) (lf 62129454243913) (lf 117659421818926) (lf 4094074931)))) (node (node (node (lf 1335435) (lf 100617327796375) (lf 13429734148748914294828) (lf 1597498)) (node (lf 12013707411) (lf 5839052807) (lf 3547567) (lf 12013707411)) (node (lf 1843357) (lf 118211795902611) (lf 3375457) (lf 1843357)) (node (lf 11879686285) (lf 53332555817045) (lf 13087473688) (lf 11879686285))) (node (node (lf 13356032135) (lf 12416639129) (lf 1666395641519685682) (lf 15436636262)) (node (lf 5838675991) (lf 6107537483) (lf 3178789) (lf 5838675991)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3441009) (lf 1482921)) (node (lf 62125695688749) (lf 15101272273) (lf 10469720092) (lf 62125695688749))) (node (node (lf 1155085) (lf 4094074909) (lf 136905641238745) (lf 1876058)) (node (lf 48932092846103) (lf 5436432399) (lf 3506487) (lf 48932092846103)) (node (lf 127005875314855) (lf 48934106603545) (lf 3219847) (lf 127005875314855)) (node (lf 16174686353) (lf 1612345848116297766) (lf 1335386) (lf 16174686353))) (node (node (lf 79174434898054) (lf 1728707) (lf 1056889) (lf 16644874360)) (node (lf 10470252690) (lf 132506252353741) (lf 3457359) (lf 10470252690)) (node (lf 32438747504683) (lf 123709622509769) (lf 95667175669776) (lf 32438747504683)) (node (lf 7852204085) (lf 136905372803303) (lf 15369355310) (lf 7852204085)))) (node (node (node (lf 873787397950750854) (lf 100617260679318) (lf 13577380161132188991568) (lf 827450)) (node (lf 12013756563) (lf 963880284776317062) (lf 3457297) (lf 12013756563)) (node (lf 123155772539024) (lf 1744981) (lf 3539297) (lf 123155772539024)) (node (lf 26941189316623) (lf 6241869909) (lf 10201374744) (lf 26941189316623))) (node (node (lf 900812294115631238) (lf 16711622825) (lf 66528306159669) (lf 1597554)) (node (lf 3691175943) (lf 5436448843) (lf 3211559) (lf 3691175943)) (node (lf 1876149) (lf 1540279456911474758) (lf 3539313) (lf 1876149)) (node (lf 62125695672337) (lf 13060808269526108487714) (lf 131951865233436) (lf 62125695672337))) (node (node (lf 95117487743115) (lf 103915929829532) (lf 136905574121688) (lf 16643981402)) (node (lf 10330573028832560988168) (lf 183623811121166) (lf 3391803) (lf 10330573028832560988168)) (node (lf 6715398561535624495238) (lf 48934106505241) (lf 3441021) (lf 6715398561535624495238)) (node (lf 32439284424723) (lf 128108608643239) (lf 15436374118) (lf 32439284424723))) (node (node (lf 44531361882121) (lf 1679555) (lf 8658034785) (lf 16107061360)) (node (lf 10478164998020038606868) (lf 132506252353681) (lf 3359063) (lf 10478164998020038606868)) (node (lf 11745468587) (lf 136904298930389) (lf 123154966773776) (lf 11745468587)) (node (lf 16443154611) (lf 136905372803241) (lf 136351119769646) (lf 16443154611)))) (node (node (node (lf 2617434119) (lf 66524279136281) (lf 132506789224625) (lf 933946)) (node (lf 29139004497941) (lf 5973352521) (lf 3490077) (lf 29139004497941)) (node (lf 811043) (lf 5704933397) (lf 3408231) (lf 811043)) (node (lf 1360112928808026126) (lf 6510321693) (lf 10201481240) (lf 1360112928808026126))) (node (node (lf 2885804043) (lf 1414163272303001642) (lf 136905641074869) (lf 14362124374)) (node (lf 118209782161559) (lf 14027432139) (lf 3457327) (lf 118209782161559)) (node (lf 56628003282983) (lf 119311441748119) (lf 3539315) (lf 56628003282983)) (node (lf 11879702697) (lf 893029) (lf 11678277678) (lf 11879702697))) (node (node (lf 139279) (lf 1515697) (lf 8658002013) (lf 131956428636256)) (node (lf 3959660571) (lf 5436448785) (lf 3350935) (lf 3959660571)) (node (lf 3825606697) (lf 66526426865689) (lf 3383707) (lf 3825606697)) (node (lf 100617462112403) (lf 127558852591782) (lf 16644333688) (lf 100617462112403))) (node (node (lf 114908697059465) (lf 1745101) (lf 3195139) (lf 114908697059465)) (node (lf 157231907782670) (lf 1728595) (lf 3490135) (lf 157231907782670)) (node (lf 4094009387) (lf 136903761928345) (lf 136349106503696) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 1941731) (lf 12214550582) (lf 9002857885867424759956))))) (node (node (node (node (lf 1335431) (lf 1396146674501730326) (lf 1941613) (lf 12214747190)) (node (lf 3422773267) (lf 5839069255) (lf 3449251) (lf 3422773267)) (node (lf 10537345169) (lf 63228026183699) (lf 3490139) (lf 10537345169)) (node (lf 12684992683) (lf 1558296054712582170) (lf 100065759117336) (lf 12684992683))) (node (node (lf 13355835527) (lf 101717107974297) (lf 64329148424243) (lf 15033983072)) (node (lf 1677910035) (lf 14027399305) (lf 3473695) (lf 1677910035)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3309933) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 1585337444088905808) (lf 10469457948) (lf 96218677297294))) (node (node (lf 11476787339) (lf 4094124085) (lf 13872528070710125199416) (lf 136353804124246)) (node (lf 1253401) (lf 15906611405) (lf 3408183) (lf 1253401)) (node (lf 88859811120682653817520134) (lf 118211594469526) (lf 3424633) (lf 88859811120682653817520134)) (node (lf 132503030833297) (lf 2007269) (lf 14362001443) (lf 132503030833297))) (node (node (lf 122887) (lf 811075) (lf 1711438234393477180) (lf 16108003440)) (node (lf 3959644171) (lf 7583965201) (lf 3342661) (lf 3959644171)) (node (lf 12416589993) (lf 103972048137830297584173128) (lf 3539327) (lf 12416589993)) (node (lf 3557187605) (lf 66528037642313) (lf 11677679662) (lf 3557187605)))) (node (node (node (lf 1597579) (lf 101167352135846) (lf 16175177933) (lf 14362001466)) (node (lf 14161191059) (lf 6912794631) (lf 3383707) (lf 14161191059)) (node (lf 1253521) (lf 963886882651390098) (lf 3408225) (lf 1253521)) (node (lf 15906349229) (lf 53332555817037) (lf 117657945423896) (lf 15906349229))) (node (node (lf 13745036271623) (lf 16711622839) (lf 1666395090623021106) (lf 16107044931)) (node (lf 47832447000599) (lf 6107521035) (lf 3195173) (lf 47832447000599)) (node (lf 1876137) (lf 1761367) (lf 3457393) (lf 1876137)) (node (lf 26941189333009) (lf 123709823844560) (lf 123155772080156) (lf 26941189333009))) (node (node (lf 15944059559947) (lf 4094009373) (lf 136905641238713) (lf 15435874394)) (node (lf 48932092846101) (lf 5033746447) (lf 3522871) (lf 48932092846101)) (node (lf 100617059360903) (lf 53332287348809) (lf 3375485) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 1612345848116068390) (lf 15033172003) (lf 8855234388183685070992))) (node (node (lf 95667176464522) (lf 1859779) (lf 1056881) (lf 131956831289446)) (node (lf 10470252682) (lf 132505178579089) (lf 3490127) (lf 10470252682)) (node (lf 32438747488267) (lf 136904298930391) (lf 9664151568) (lf 32438747488267)) (node (lf 12416622771) (lf 132506789404873) (lf 126455514972206) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 1515577) (lf 13577380161132188991536) (lf 1876026)) (node (lf 14161436819) (lf 1035937878814244998) (lf 3522833) (lf 14161436819)) (node (lf 319523) (lf 5973385299) (lf 3162467) (lf 319523)) (node (lf 1360113478899417126) (lf 6241869853) (lf 15369175064) (lf 1360113478899417126))) (node (node (lf 1006739467) (lf 16711622809) (lf 8121131093) (lf 16644595832)) (node (lf 5838659591) (lf 6241787981) (lf 3244331) (lf 5838659591)) (node (lf 1026919682631073954) (lf 1540279456911474710) (lf 3391859) (lf 1026919682631073954)) (node (lf 62125695639569) (lf 1035953273856082082) (lf 10469916700) (lf 62125695639569))) (node (node (lf 1171471) (lf 12685090993) (lf 136905574121656) (lf 15033213024)) (node (lf 14563877015) (lf 183623408467982) (lf 3440955) (lf 14563877015)) (node (lf 8486285992611741450374) (lf 66526426882073) (lf 3473789) (lf 8486285992611741450374)) (node (lf 63225878470707) (lf 128108608413863) (lf 16107044899) (lf 63225878470707))) (node (node (lf 10035244958226898321416) (lf 1679561) (lf 8657969249) (lf 136355548954736)) (node (lf 10478164998020038606860) (lf 1008921229187940496) (lf 3408215) (lf 10478164998020038606860)) (node (lf 11611234443) (lf 136903762026649) (lf 126453501706256) (lf 11611234443)) (node (lf 12685090997) (lf 8855486620552901755048) (lf 12214288438) (lf 12685090997)))) (node (node (node (lf 79187223900077411688054791) (lf 66524279119897) (lf 132506990739664) (lf 16643981370)) (node (lf 46731190542357) (lf 14564270279) (lf 3522845) (lf 46731190542357)) (node (lf 1368227) (lf 7852433429) (lf 3424615) (lf 1368227)) (node (lf 792729753094504590) (lf 6241820701) (lf 136349643374616) (lf 792729753094504590))) (node (node (lf 5033287691) (lf 1414163272303001626) (lf 136355885383860) (lf 15369683030)) (node (lf 118209782145171) (lf 14832738507) (lf 3506479) (lf 118209782145171)) (node (lf 30239724199943) (lf 119311441649815) (lf 3309941) (lf 30239724199943)) (node (lf 11879702673) (lf 958565) (lf 12214255651) (lf 11879702673))) (node (node (lf 3154255887) (lf 12617973936) (lf 8657805373) (lf 15033319520)) (node (lf 6107144219) (lf 6510223433) (lf 3547567) (lf 6107144219)) (node (lf 7046897705) (lf 66526963769417) (lf 3408255) (lf 7046897705)) (node (lf 98968060313746) (lf 127008761233574) (lf 11677417518) (lf 98968060313746))) (node (node (lf 14026940559) (lf 1876173) (lf 3227907) (lf 14026940559)) (node (lf 19193348118) (lf 50033618231379) (lf 3539287) (lf 19193348118)) (node (lf 3020251149) (lf 8265118743802991411352) (lf 85772107743256) (lf 3020251149)) (node (lf 1499191) (lf 1941675) (lf 123157516910646) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee2ba81b30bd1 0x98613082670795 0xf2e08b811d0799 0x128233ec2a30505) (w 0x152425d44a18aba 0x196c1f186608977 0x1a061b185988cff 0x19dc32e83630b35)) (q (w 0x1a1607580fe8d07 0x19ce33986810cb5 0x184a2a3c5490a8d 0x12842a2468181d6) (w 0x1a261f184448d0f 0x1a2e32780eb0c31 0x40c346c4a10a19 0x123c2ad846a8d1f))) (q (q (w 0x1a462ae8544891f 0x1434349c55d0ab5 0x1a5e1d4869588d6 0x15da269c55d09a5) (w 0x148234cc66f05d6 0x1a4c2a245218912 0x131234dc46b0d27 0xaf433e44c58d22)) (q (w 0x12ae24684aa8cfb 0x11aa0cbc141032d 0x12a424586918aca 0x12f429884a68d3b) (w 0x1a8605282108d3f 0xfe2351c0eb0201 0x40a352c2a107ae 0xdcc22d46a78156)))) (q (q (q (w 0x15442a9850e8d53 0x1ab628985108d57 0x158c357c53109d9 0x13ba358c46b05aa) (w 0x121c26444ef8a26 0x1ad634683a68d67 0x157428146b781fa 0x1ae62a984d48a07)) (q (w 0x173400a46bb8946 0x140c2a745cd8c46 0x174431380148d7b 0x18342e180148ba3) (w 0x9c424284e68b87 0x158423544858966 0x158624484bc8967 0x3b6077800b01d9))) (q (q (w 0x1294077c54909f1 0x13d235fc33909f3 0x1acc25246c18aba 0x106424685348d87) (w 0x12f429885628d8b 0x1b260cd86c788d6 0x68a365c48d0981 0x1b0428646cd82e6)) (q (w 0x1b3e2a985508d83 0x1162245c48b0951 0x6e409b46d186e6 0x3f635f80fc8da7) (w 0x172631f85c9026d 0xce236ac4e104e1 0x6f436944f589ea 0x9a413683468da7))))) (q (q (q (q (w 0x1b660e0825e8daf 0x8fc263c6b9098d 0x157427446db8412 0x1b7616a850d09d3) (w 0xf3a36fc5530a09 0x1abc25346e18a3e 0x1b82372c2d50dc7 0x11b43304487890e)) (q (w 0x12ec26446e188e2 0x1326237859a8977 0x1b9e08f8123041d 0x12f424484a70205) (w 0x1ba60f8820e897b 0x1b4a35fc6bf0205 0x1b4e37381510dd2 0x69a373c15107b9))) (q (q (w 0xc0c32746e982a2 0x9bc1ef46eb8ce2 0xf8c1e746ed84d2 0x16f42f180148ddf) (w 0x28e0f980a28b7b 0xd0a25ec4bd0335 0x47c0ab46f1861a 0x108415283f882af)) (q (w 0x7d40ef46f38846 0x5240de81a48deb 0x186406e85b28def 0x159628985648df3) (w 0x1a7408144a98952 0xf0c1e384568df7 0xa8c15484248dfb 0x1226244852e8dff)))) (q (q (q (w 0x14be2d783970c91 0x135c29cc5490a71 0x17f40a0864e89af 0x12ee25d819c8e03) (w 0x12b4381c54b08f1 0x1122382c1270002 0x154c29b470786c6 0x14dc2a9851c8e13)) (q (w 0x11ec23c80008a3b 0x8f4263820888f3 0x95412f447b83ae 0x4ac09684c78396) (w 0x123624684da8a6f 0xeda26dc21d0e0d 0x10ba1dbc1250782 0x62c0d1470783ae))) (q (q (w 0x75c11f470b830e 0x1c3e115825e8e1b 0x147a388c407083d 0x5a41fc451f8a92) (w 0xa0a1fcc41f0846 0xa0a389c36906da 0xa7c141437986f2 0x116c0fc84408e2b)) (q (w 0xd5c224471788aa 0x1c6e0bc81a68e33 0x55a260c6c50981 0x1b1610a821102c6) (w 0x160e2c685830029 0x9c4000870309c1 0x26c019802f09c3 0x1c0e06980d5013e)))))) (q (q (q (q (q (w 0x7560e981d50e09 0x49a38ec2f10505 0xa7c14a4485890a 0x14ce28985328e3f) (w 0x3fa390c68d0749 0x92c1204723815a 0x1c9e0ee82108e4b 0x1122394c5530945)) (q (w 0x1126219846b0d26 0x157a349c6950749 0x11ac1c1872b8dbe 0x1382396c4710722) (w 0x902397c2ad055e 0x37439187318d76 0x81436181028e67 0x1cde0e584208e6b))) (q (q (w 0x141239cc3ed0849 0xbfc27045058e52 0x158c23542ff860a 0x1092394c5310ac7) (w 0xdd41bc473b87c2 0x1c76176871c86f3 0x19f414182c30809 0x1a341d442a38546)) (q (w 0x1cf606e80fe8d1b 0x12a623584a90201 0x14cc288473f80d2 0x14ce17183a68a23) (w 0x3fa394c72909d9 0x1b0c10247418d3a 0x1bea3a1c0ff0d87 0x1a3407f474580ba)))) (q (q (q (w 0x1d1e16f83a88d1b 0x11aa3a4c16102ad 0x1d362a9874b8abe 0x159427e474f8aa2) (w 0x1d4619c856588d6 0x13d23a9c39d0d25 0xe4434944f58aba 0x15442a9855e8eab)) (q (w 0x157e3a784608aa3 0x13f2273c4e704e1 0x154423344fd8a26 0x12342b3455188d6) (w 0xd023abc46b0486 0x137c2674759852e 0xd040158342899f 0x1d76125823e8eb7))) (q (q (w 0xeba3acc75b0eb1 0x1a6c344475f86de 0x84401481568ec3 0xa2c19a4763841e) (w 0x1d9e05c80fe8ecb 0x1da616382c3075d 0x116a3b5c69b0895 0x1db61f883db02c6)) (q (w 0x90426ac74d09a9 0x1dbe1f684548e9b 0xe9a34ac6950745 0xdbc3ac47718a1a) (w 0x156c2ae87708ee7 0x15761c8855b88d6 0x116c3b8c16507ed 0x139627282708eeb))))) (q (q (q (q (w 0x13b429884a70201 0x1dde02e82d509db 0x8fa283c5130a0d 0x1cac1c244d589aa) (w 0x5ac392472b88d6 0x1de602e81008e4b 0xeda3bdc22f08b1 0x23405143b784de)) (q (w 0x77e09181de8147 0xc3a0aac11f02a9 0xf1c220430f84da 0xa5613482948883) (w 0x5ea188c26d0621 0x9ac158417b8242 0xc4e13683128563 0x1a920acc11f02b1))) (q (q (w 0x9a414b46a58786 0x10fe1e3843e852f 0xfda135c26b0cf9 0xf0c1fd43f78786) (w 0x19f609186f487f7 0x5c237ac2690e3d 0x11cc34441718232 0xfae1dd83ea8d13)) (q (w 0x76a21dc3bf0875 0xef420641db8236 0xc2e132830a881b 0x51a184c2650611) (w 0x45c0a24147822e 0xece08e83b2828b 0x136a1dac11d0769 0x95c36944db88ea)))) (q (q (q (w 0x98e131872e84af 0x217fc26505fd 0x120c00044818902 0x11f623e80008907) (w 0x7a000c47f0001 0x12b4093401f8922 0x1246257812688ff 0x9c2093c4b1024d)) (q (w 0x159c235427189c6 0x126e2a9849a88d7 0x7a24cc5490931 0x14c424a401f8a92) (w 0x1276289849c892b 0x127a24bc4df092d 0x152c28b449f89be 0x11f62a6847c895b))) (q (q (w 0x2248c54d0921 0x14a413840018a86 0x1206285848084e3 0x130a257c50b09c9) (w 0x137424144b189ba 0x47e08f80148907 0x52092c1250029 0x48c00a41218242)) (q (w 0x4a609480148247 0x52261c5d50029 0x176400a44dd8bb6 0x138e2d0801489bf) (w 0x4da00ac5dd0029 0x3409b4007800e 0x460088136801b 0xeca09bc5c5026d))))))) (q (q (q (q (q (q (w 0x99c1da43b384ce 0xece1dc83b2876b 0x1a921dac3b90769 0x9bc09244e582ca) (w 0x4de3148136824b 0x1372261c62d0985 0x18c426f44dd8c6a 0x138e2d484e289bf)) (q (w 0x1d5200ac6370029 0x3ec16b450b88e2 0x3bc35783890676 0x1d2c25985630dbe) (w 0x145e070875c8a27 0x14d4294c4ab0d09 0x3400381228a63 0x152614e84848a87))) (q (q (w 0x1b122a5c74f08c9 0xb5a2a6c0050126 0x24c18742d789da 0x4400385bc861f) (w 0x37c39144ed801a 0x4342c285a30aa7 0x1a7439145678222 0x16414782d48b43)) (q (w 0x16a6183826280b3 0xe122dec385070e 0x8d427645c58d7a 0xe122eac5ed0466) (w 0x161406f87230a0a 0x171423245d98222 0xe122e2c24b01c2 0x176e2328517084e)))) (q (q (q (w 0x1a822eec1d70e85 0x13f419b462983a2 0x16141a480ad0d22 0xec421884288c5b) (w 0x103425785268c63 0xa2c02e80fc8d43 0x1a9634e877881fb 0x168c35ec0dd0ef1)) (q (w 0x12ac089810d0ada 0x1712362c5df08d6 0x102424245c5872e 0x3742d046d38816) (w 0x1ac614586b08e3f 0x1bea397c48d0a2d 0xbf41a14743815a 0x1d7620884208eab))) (q (q (w 0x176e1cb80e10bb5 0x1df606f83970709 0xd1a2a6c0970a99 0x17b4276477f850a) (w 0xe0c16583a289db 0x3bc36f86ad066a 0x1e06259874b0d22 0x1e0234ac2e30d29)) (q (w 0x71c27647818606 0x10640ae8446838f 0xf8c1d9478387d2 0x7940f5842b088e) (w 0x12bc28c8783024e 0x1184232840b0812 0x1b3c244835f06b2 0x158c34a85390a8e))))) (q (q (q (q (w 0xb8c21984b30e96 0x17842dd85f50722 0x24c18841e58bd6 0x1032204c3450682) (w 0x103623084650306 0x1d0408080170b79 0x15b408385a301be 0x16ec2f583a705ca)) (q (w 0xd7c1ac83630b0a 0x1a4435685070916 0xf8438841078bea 0x151c219844508c2) (w 0xb643a586cf0966 0x41c34886ad0746 0xe440f285f10bea 0xa9421041078be6))) (q (q (w 0x5c24141e58846 0xfe16a82d1007e 0xa9625785270819 0xa9615282db074d) (w 0x362083c1070bcd 0xa841ed40a38146 0xa4c1a242d187be 0xe8e35a80fe8527)) (q (w 0xe0c07280b704c5 0x102205bc3850676 0x1d521c1c2790522 0x1b142f4440d814a) (w 0xecc2144107820e 0x128c36f877c8a4f 0x1a5637182d28b0b 0x119a388c22f04bd)))) (q (q (q (w 0xb40aa46ab8d56 0x77a0aac3db07b2 0x1d5610a821303de 0xa4614883710689) (w 0x107c0b381c705ed 0xdac14141678842 0x30414941c786e2 0xdf41bb828286e3)) (q (w 0xdf61a4869286ef 0xfb43b7832b0e2d 0x9e41f987168f07 0x1e1e207841e8f0b) (w 0x40a3c4c23708b5 0xcea065c07b0196 0x17c414682e3007e 0x10c4043876f04c6))) (q (q (w 0xf241d98429085e 0x146427383030b76 0x17842f582ad095e 0x13f42838539070a) (w 0x1a44259872d09de 0xc0c3c0834f0696 0x179c1c885f3020e 0x1db4276403f8bd2)) (q (w 0x9f40b383fd0822 0x1dbc38b845b087a 0x1572043c5ed07da 0xe0c04385f105c6) (w 0x179c083803f0bca 0xd2c05b403f8bd2 0xc0c3c0828b069e 0x141c27e85bb0bd6)))))) (q (q (q (q (q (w 0x21e2f985e70d22 0xbf42f887850eb1 0x3ac2ae838505c6 0x1a4428380870bca) (w 0xe442ef803f0bde 0x179c08385ed0bc6 0x16a201fc6c50bd2 0xd2428540878602)) (q (w 0x109205bc5e7007e 0xac37a416785b2 0x2de05b85e88707 0x1e1a277c3030ec9) (w 0xdec316455d8e3a 0x2dc1b785e50606 0x179c2f9803f020e 0x2de2b284ee807f))) (q (q (w 0x176a083c0ab01fd 0x103c14145658496 0x10f621e84588b53 0x13b60e285d509da) (w 0x55a2edc3250505 0x11922f0c3f507da 0x2e4081462d8866 0x12bc29f843a8d8b)) (q (w 0x1c5e1a883a88a7f 0xc42396c3210621 0x144420c476d86d6 0x1e0618183368a23) (w 0x17a23c3c1d1041d 0x12ac2b345e988e2 0xdbc2f284ef09fe 0xfb42f985ef0692)))) (q (q (q (w 0x11bc2f8846d0bea 0x1c942ef44ef807e 0x1de425184050d72 0xa0c2d182bf01be) (w 0x13bc1d784ed021a 0x178c21181cd0ada 0xedc1fa85e70bda 0x17d41f683f30bd2)) (q (w 0xfc23785f108da 0x179418185d8857f 0xa0c2d183230ee6 0xebc3b4810d0716) (w 0xfcc2f982bf09de 0x179c2f685e307da 0x17d423785f10bd2 0x157215fc03f08da))) (q (q (w 0x116c277c37906ea 0x10940e285d50acf 0x17a42f685e3057e 0x11b42fa846f0be2) (w 0x1b7c2de42bf807e 0x1ddc251828f0512 0x168c1cb80df0ef2 0x17bc2dd85eb021a)) (q (w 0xc5416c85e707da 0x17d42f685e30e3a 0x17cc17a856d08da 0x11bc2f885e9057e) (w 0x13b43ae4289807e 0x17c422d82350baa 0x11b42fa837508de 0xafc38e8289007e))))) (q (q (q (q (w 0x17b42f1846f0be2 0x1dda01fc03f0bd2 0x2ac39a42898516 0xafe11a845a851f) (w 0x110218ac6ab0749 0x15b622b84ed8652 0x47a2d1c1fb08ad 0xe9a2ddc0290126)) (q (w 0xfa436945bd85ca 0x39c24145d587ce 0x3a424045d981c6 0x70c0d145df81ca) (w 0x178e0dd81a28387 0x108a2f3c0ad0d7d 0xc8418745e987fe 0x17ae0b28158861f))) (q (q (w 0x4022f6c3ed07b9 0x4e40cd45ef81be 0x16ec1a245f18d96 0x13040cd45bb8682) (w 0x1aae15e82f68983 0xa5a35fc0910245 0x1c961a38343053e 0x69a39ac1510425)) (q (w 0x8423b4c121023e 0x55c096816303be 0x4f438241638eaa 0x6cc2b7413d8286) (w 0x1e2e0eb842c8287 0x10b23c6c6fd0cd9 0x75c101478f8e12 0xaa415083448f23)))) (q (q (q (w 0x1e5602f819a8f27 0x14e000849300a5 0x9e012802707bd 0x1cea249c1390f0d) (w 0x91c11e473b85b2 0x1bfc2d441d383a6 0x11f425a8146848f 0x13c0288704828f)) (q (w 0x16a614582d4809f 0x67237fc2e70831 0x1a437d46c78d8e 0x1e1e0a086c88e0b) (w 0x16d23cbc2e70ae9 0xe923ccc61b01ba 0x121c275479b873a 0x13ae0df857a890f))) (q (q (w 0x19ac006800709b9 0x6f40dc800689bb 0x6f40dc85428f3b 0x3400385c28f3f) (w 0x47c0d047a18c2e 0x4dc00680070242 0x1e8600887a08f47 0x17123d1c0110f45)) (q (w 0x104437945c58866 0x9f417b47a58266 0x16e41b1857e8f4f 0x19541b185908f53) (w 0x1eb638e84248f57 0x169a027c031009d 0x1a3d7c6130726 0xea23d8c233046a)))))))) (q (q (q (q (q (q (q (w 0xe742d647b385ca 0x10cc2bd47b58722 0x13d614584f48f6f 0xab615782ad05fd) (w 0x69217fc7b50a5d 0x1012297c0230052 0xaa43b847b5876e 0x1dd23b8c45708b2)) (q (w 0x1dc4220832904f2 0x7ac15b85488eeb 0x118420a818102ba 0x606237841708c6) (w 0xbea20ac2790f4d 0x105a17cc2f904ee 0xfb421042fb87c6 0x1e9e38e83ae8a93))) (q (q (w 0xa5a27bc6cf09ed 0x1ee61888409000a 0x12123ddc52b0dfd 0x83a019c0330062) (w 0xb42dd47bd845e 0x1efe117845a8b77 0x1f061a883570b25 0x1f042cf83530cc1)) (q (w 0x18ec1b1858e8f87 0x7d404b81de8f8b 0x1f2614583ce8f8f 0x1f2e3e187c50c8d) (w 0x8423e6c1f5041d 0x1dec1a187cf8f8e 0xa843ac47d1845e 0x63c3d142a18682)))) (q (q (q (w 0x11c0d047d38846 0x83c04881de808f 0xa5c1a247d58426 0x11e02381a48faf) (w 0x116c22b8329048d 0x5a40b281a4848f 0xd2422d87ca82d3 0x1f6e03481028fb3)) (q (w 0x7f23eec0690201 0x119404c81d10862 0x1ae436780f5047e 0x120a04cc24b0936) (w 0xc3a0fec4e700c2 0x1f043e2430f867a 0x150e0088542867b 0x1e12316c46d0c59))) (q (q (w 0x11dc299478584f6 0x14fe1df853e8a67 0x1e923b8c6fd0ee1 0x11cc3b047a58256) (w 0x112623684488ec3 0x1752369c3bd0da5 0x45c09e45d58776 0x1bc0018070827b)) (q (w 0x1c609b854280df 0x10822a1c6170f41 0xb942b5461788a6 0x1f06112825e8f43) (w 0x6923e2c0c50421 0x55a3efc0570272 0x163ea81df000a 0xf1421047e183e2))))) (q (q (q (q (w 0x52437947e38786 0x1b40d247e582a2 0x8c10947e7808e 0x1dc23f3c7e70fd3) (w 0xfea3f5c21302a2 0x1b9a1edc3db05a2 0x115a1fdc3e1050a 0x7d410846e787da)) (q (w 0x92c31647ed88ae 0x19c41f186788fdf 0x3400887688fe3 0x6e40de81370f3a) (w 0x3400880148ed3 0x18ea3cec66d000e 0x1fce32f86490f02 0x1c3a3fac4330c89))) (q (q (w 0x2f4108470f8396 0xba617486d28fef 0x19b633684330cd5 0x4400a843309b9) (w 0x19b63368007001a 0x1c00680110249 0xc9422043c18782 0x1fee21986748ff3)) (q (w 0x1ff62dc83970ca9 0x1fa23ffc3e3088d 0xdec06247e9804a 0x53c0d3480186de) (w 0x200e05f8210834f 0x18b2402c151041d 0x1efa3a7c46d0e9e 0x20261fa88078ada)))) (q (q (q (w 0x116a405c439024d 0xfc4276c45709da 0x75c102480d846a 0x340088582840b) (w 0x160e2cb80070b2e 0x174407c69d0d45 0x4400381209023 0x204e06e85ac8243)) (q (w 0x55240ac1010d46 0x2bc36d415587da 0x204e07588128db7 0x205e05c80ab0b1d) (w 0x3400880070ba1 0xc00485ba8ba3 0x16ee06f85a68013 0x20662c480ad0c1d))) (q (q (w 0x205c2c380ad0bf5 0x174632c85d08b0f 0x3400880070985 0x4426e44c38cc6) (w 0x16c0a084bc89bb 0x198e0e887628cb3 0x206e29980690d1d 0x41a40ec46f0ac5)) (q (w 0x1a40cd410781ba 0xfc61f882be903f 0x1e2a3f9c4fd0fe5 0x12c42a0478b8606) (w 0x76e0f481db0876 0x1f6153807d0069 0x7a61e383c308a9 0xa9e2fd85870bb9)))))) (q (q (q (q (q (w 0x3ac21dc05b0201 0x150634d84468963 0x17761cd839909cd 0xa523a3c35f0e8d) (w 0xa5616883df004e 0xb52168c391074d 0x39c23c43fb87f6 0x208e17186969043)) (q (w 0x16aa412c0a50df5 0x3ac26a482781ba 0xb942ad48298c72 0x161a415c5ab073a) (w 0x18ec24586850222 0x20a411f847109b2 0x190a414c63901d6 0x1d0410b846f0db2))) (q (q (w 0x16ac0848587054e 0x3ac41482450496 0xa9e2fd81d70c72 0x374414c10d0b55) (w 0x183c1538644905b 0x20be35d8104854f 0xbac16848318482 0x2d423c42d188de)) (q (w 0x5c14e84e09067 0xae401b831f0102 0x3fc1d283a708ca 0x153c07b80f50202) (w 0x134c24e848b0d5a 0x3741ce823f09b2 0xe8a01bc4710496 0x20623880eb0722)))) (q (q (q (w 0x7be0f881ef0db1 0x1eb215cc0250bd5 0x75c26a431f87e6 0x145425587788747) (w 0xbac2ad449d874e 0x20d635c870c89a7 0xfaa41bc0b50205 0xa6e1e683d10536)) (q (w 0xf460ce80fb0411 0x1f721f5c0e31041 0xfac23f42398472 0xf44124813f0276) (w 0x1b2c3ab823d03a6 0x4ee235848d099e 0x1c3406e81090b55 0x1a9c2c7846b091a))) (q (q (w 0x11c4348848b00d2 0x1a44245813b0472 0x18ec238864503ae 0x17ec2e3863d0c42) (w 0x4ee30782a70bca 0x20ca09fc24b1051 0x4fc11f41d38162 0x20b408084a30d72)) (q (w 0x17ec034864503ae 0xa9c307813b0bca 0x4fe1c884648277 0x49c1d984350855) (w 0x1a7408242398a32 0xa9e24082388493 0x83c023852f0d7d 0x1dd21e8c1510e6a))))) (q (q (q (q (w 0x8fa21ac77103ea 0xbcc21245198c52 0x209c30742f387de 0x7c40fb820e87df) (w 0x17ee03486a28bcb 0x12415846a78956 0x20860a487d48fbb 0x40c09c80a50425)) (q (w 0x1c842584827833a 0x1082390c4710722 0x6140294247848e 0x29c05482bb0072) (w 0x1cf407b824108ce 0x12ac24f848d0d9e 0x37412585150a1e 0x14e21985b68073))) (q (q (w 0xea20c2c2e50d2d 0xa141ee42bb8d1e 0x40c34f819c9053 0x6540d2803e8d3f) (w 0x6560d480570272 0x1b0e05c86c30ecd 0x62e0c7818b0a91 0x16f41d283510af9)) (q (w 0x16e43d087168b7b 0x15e22dec5bd073a 0x1df238bc2e505c6 0x11bc32e47678606) (w 0xc9c154837e8f43 0x152a416c45908ae 0x4e4414454b8722 0x20ce05687da9053)))) (q (q (q (w 0x48609b800d0241 0xcce28383330709 0xc5c15a806503f9 0xe141c385ef060e) (w 0x1a4c36f829d0956 0xe4c3a5855b08d6 0xccc3a041fd81be 0x1372199c6930d22)) (q (w 0x47c10743938cd6 0x20e6003800d09bb 0x14ca41dc0a50e09 0x15ca41ec2e30a22) (w 0x37c328483f8722 0x17c62f882129083 0x1d02199c0eb0665 0x135c3c5484381d6))) (q (q (w 0x2942f844d78e1a 0x13522f8c6fb08d6 0x37425444d583a2 0x140c36785648f17) (w 0x5360a687d4908b 0xeee1df83bb0889 0x17f2423c3ed08b5 0xf62424c6390172)) (q (w 0x17da137c26f04d2 0x1c441c484b81d6 0x48e09184dc9073 0x137608c81170339) (w 0x66a25dc4bb0411 0x21c1c244938926 0x5043e44087870e 0x1c00884e2909b))))))) (q (q (q (q (q (q (w 0x4426f484f801a 0x121226fc00d000e 0x12162eb86650c5e 0x402428c18f0841) (w 0x20ac2b8485381ba 0x1aa611b86a89057 0x215630880691029 0x186430d87ff0c3d)) (q (w 0x215e25581008fff 0x20e242cc5ef10a9 0x1fda09bc1370022 0x73a051c0bd0146) (w 0x186a41cc12d0262 0x1a7440a41438286 0x20d641a84a290b7 0x122c42a88150f5d))) (q (q (w 0x169a3d7c6910ab6 0x217640a885990b2 0x15aa42fc67f0dfd 0x1e640d9856f01ba) (w 0x1a438b87ae90c3 0x1e5c23786b08f5f 0x1ac632e863b0cb6 0x76a144c0dd0511)) (q (w 0x15942328083063a 0x1b3c07a85170efa 0x128c24d86b90dbe 0x20e125805b0bde) (w 0x76e2c885fb0b11 0x4400680070b99 0x137e33384de863b 0x17362b785fb0ae5)))) (q (q (q (w 0x66c1f48117028d 0x194208bc1b30832 0x187a0a3c61b0bf6 0xc72431c65501d6) (w 0xd8c30f431d8c9a 0x1eac0ed85fb10cb 0x15f41b1856890cf 0x21a61d283a705ca)) (q (w 0x32e25584970195 0x1a4a42cc06910b1 0x21942c4486b85fe 0x21b61ce85b890cb) (w 0x16d2437c05b0205 0x1a9c28a4871873a 0x21ce1c888688d4f 0x15a2437c0ad10dd))) (q (q (w 0x21d6080872300b6 0x202a43bc43b0ae1 0x1704305861f0bbe 0x40c08086a30152) (w 0x10d410943bf877e 0xe9c17186828bbf 0xe4a405c3a1074a 0x17943ea48798892)) (q (w 0x191c3fa846490f7 0x206e052881a90fb 0x1c1243fc78d00e1 0x94418e4881815a) (w 0x1c5c15d488384a6 0x94c2d542bb80d2 0x183c0e2803704be 0x17242e386210c7a))))) (q (q (q (q (w 0xd1c01687248b93 0x72408a48858426 0x4ac096825504be 0x97c0c680f88393) (w 0x6cc0a3418d84a6 0x1b2c255819b0b9a 0x1a9c42a41478a2a 0x1a9e28a84ab10b2)) (q (w 0x1eca405c2ff1016 0x21a4439883f0f56 0x1a3e034868f0f67 0x97a42ac06910b9) (w 0x722428c1c510a2 0x51c3d941c98216 0x42c2d5414780d2 0x1c841d285710072))) (q (q (w 0x188430787cb0722 0x31c1d086390b8e 0x2fc060812490d3 0x45412887c0824b) (w 0x18e20e7c131039e 0x16ac08585710e42 0x188431e860f006e 0x16c37d48738b8e)) (q (w 0x1ea42b28678910f 0xe9443283630f56 0x1b3c286810b05fe 0x128c25086b90dbe) (w 0xe8434780690206 0x21e43ce468f818e 0xea417188708f57 0x1f841f6880690cb)))) (q (q (q (w 0x2212438c22f03e2 0x1b9c1a488730eda 0x1c40fa81dd0ef6 0x64c4388711038a) (w 0x8bc10881d10dfa 0x20b419584408edb 0x23404b818d068e 0x21fc0ef83d7012a)) (q (w 0x110c0e78115100e 0x84c10886fd086a 0xc441a3408d845e 0xf5c1a4887306d6) (w 0x7d40ee87ed0ef6 0x8bc10881d10426 0x183c01b85aa812b 0xd1c2e386210c7a))) (q (q (w 0x77c1eb810b012e 0x10d40468095100e 0x1bf41d081930eda 0x8bc10881d10426) (w 0x636172857a812b 0x91444183bf027d 0x6a40d781ab04be 0x1b3c42e85cd0336)) (q (w 0x145428786cb0956 0x25406380690f66 0x84c09c80c71102 0x13941a3413f9076) (w 0x77c2e48851012e 0x97c3f181f100e2 0x220404a813f039a 0x8440e88213018e)))))) (q (q (q (q (q (w 0x3ec121413f9076 0x12ac246885d10b2 0x42c202851502d6 0xf4c34782b10752) (w 0x108c21082d905ee 0x1c40e284110de6 0xd241c0828104fa 0x7441a38343053e)) (q (w 0x1d5410a800b012e 0x4fc11288690742 0x2204063883b012a 0x64416282f680e3) (w 0x94c0b581e50846 0x1eac0ce81c50822 0x1b2c255886710ba 0xe843d980690a2a))) (q (q (w 0x9640c841ab8272 0x3402a81770822 0xd1a02ac1cd0fc6 0xbbc2728283061a) (w 0x4420884230842 0x54c1798055023e 0x7343f186d7044a 0x1bcc20880068023)) (q (w 0x7343f1801102ae 0x64c43480710356 0x31c440883b012a 0x1e09f8225042e) (w 0x1a438b86dd0f65 0x156085880a8023 0x21a41a382850022 0x85404b80c70742)))) (q (q (q (w 0x220441d80950eaa 0x51a008c007018e 0x1c09c83a100aa 0x31c440883b012a) (w 0x21941d240078022 0x14c34485b28023 0x11e416f86d480ab 0x18bc2eb86650732)) (q (w 0x402038c2e3056e 0x19da020c19d0082 0x1b2c02040959046 0x184348846b0916) (w 0x187410b84488083 0x40409c80e70426 0x122c03880610082 0x1a5c34980a70152))) (q (q (w 0x10604a87050d22 0xea2030c12d0299 0x40c250850d02ce 0x22140c2857080e3) (w 0x1c405281630a9a 0x184440819300d2 0xe8406381cb0392 0x8ac3ea81650296)) (q (w 0x102038c007025a 0x1c409787751076 0x8ac09687d500c2 0x15341a14041800e) (w 0x16c37d80a502c6 0x5943ec87bf0afa 0x4b40c987d50296 0x7241a4822b00c2))))) (q (q (q (q (w 0x1c02083630456 0x15f2003c0c70742 0x1a4c172886d0216 0x177c3b140418d2e) (w 0x1a22038c22f0dfa 0x15f434c85790f6e 0x8ac0968808812b 0xac19f86f4818f)) (q (w 0x4fe085857e825f 0x21120a3c3ef10ed 0x1434287857f091a 0x15a41d2810b0a2a) (w 0x16742c883910e42 0x37c308414b8b12 0x40440a814d8b4e 0xbfc35383a482a7))) (q (q (w 0x1c0a583a10212 0x59602d84a88297 0x1efa05dc0bb0e4d 0x1434152416787da) (w 0x12c425184a10d9e 0x7f43d441858722 0xd7c0c285690216 0x167c2c8843306b2)) (q (w 0x16042c585890b3a 0x21520c8c4130b2a 0x4240cec6910916 0x195406e80828357) (w 0x20e30f857d0b72 0x18f430787f50309 0x6162b886390c42 0x59c00381ab0321)))) (q (q (q (w 0x209a0a5c14b0692 0xbac35b419180b6 0x2342b480a500b6 0x42c2cd83a10326) (w 0x16242c8839101d6 0x7408b408d80c2 0x1bec0cd816f010a 0xbac0d981910202)) (q (w 0x14ac1e481ff00b6 0x1b2c348848b091e 0x42c2b4401d88d6 0x162c046859f003a) (w 0x1c0a5859b0b12 0x74440d8210803b 0x742bf839d006e 0x16042c585890b36))) (q (q (w 0x760a580070b2a 0x21641c81fb0e21 0x7408483a10f5d 0x7600e810f0296) (w 0x19dc43684d30af9 0x164434e84b0811b 0x45e00385890ad2 0x21fc0fa837d0ef5)) (q (w 0xbfc4388711038a 0xe8406381090ec6 0x218440f414b8886 0x12ac10981010272) (w 0xaec28a80a50d96 0x95438841918752 0x1bf43ba87d48357 0x1c406b877a835f))))))))) (q (q (q (q (q (q (q (q (w 0x52c0d7812d010a 0x1c600e8193022e 0x1d8c0e88037027d 0x16042c585890392) (w 0x1c408783a10b2a 0x1c600e80070326 0x84c016809702c5 0x2f43fb83450686)) (q (w 0xd7c1a88185005b 0x20c349834906b2 0x7fc209810905fe 0x1c408b83a10326) (w 0x1c5c0c84083803a 0x20c08b810900d2 0x51c1a8808c817b 0x2f41a4802d0212))) (q (q (w 0x64c04186910916 0x7600e8071022e 0x15fc01b86290e79 0x42c2c585810b2a) (w 0x1c2c486910916 0x143b1402d803a 0x74087802c800b 0x8b40858116803b)) (q (w 0x1d3c2ce402d803a 0xb42bf839d0496 0x8b411785890b3e 0x16b2003c007003a) (w 0x4200ec73d0d0a 0x14ca008c48f0a1a 0x16c2f8402d90da 0x14342de882a806f)))) (q (q (q (w 0x16c44274071891e 0x23609584c68107 0x2f62b582eb0b69 0x195208bc4330ec1) (w 0x187c2dc86790aca 0x86010807c827f 0x1fb203ec27f0ab9 0x4b4406414b8452)) (q (w 0x61623982fa82c7 0x1a820c8c7e30de5 0x9e418f41c9877a 0x46e08d81d48397) (w 0x201a0e7c4710a95 0x1bf43ba41d5845e 0x85637e843483fb 0x1f2123c7e3048d))) (q (q (w 0x11d43a3407d84ea 0x72e13981ca84eb 0x252139c4771079 0x1fec38c409585d6) (w 0xa7e2cd86770c86 0x118a152c1890241 0x1b3c1cf84450baa 0x1d2c3a7821f0a8e)) (q (w 0x10cc12584490966 0x10dc11082e88577 0x112c20b84190872 0x20cc2c942c5888a) (w 0x164c08485ae85c7 0x1d0a174c0ad01ba 0xbce2b5857f00b6 0x15ba17bc2450e9d))))) (q (q (q (q (w 0xbee06e8819110e 0x122c37d82e90201 0xbec43a42e98d22 0xbce34882f30916) (w 0x16c174c2e90c25 0xb8a17dc0070aea 0x1a4424582fb021e 0x1cf2171c0070c76)) (q (w 0x43417942fb815a 0xbce17181110226 0xbcc348848b028d 0x51e1718113021a) (w 0x612171c5650c91 0xe5c2d341858912 0x154c2db42f38c22 0x1d3a18fc59d0c8a))) (q (q (w 0xcae330865f05fe 0x16dc19fc05b0bdd 0x1e721a3c57b0ca6 0x193a1a8c25104a6) (w 0xce619c87810516 0xfa1afc2e70b51 0x8ac0a3812d1042 0xdf6224865e86d7)) (q (w 0x196a1c0c15107b5 0xe6632f865d022e 0x1c434b81090679 0x217c2ba40718e2e) (w 0x123c29580710cba 0x21b219ec25f0352 0x1a5c2ad87c30212 0x191c33b857d05d6)))) (q (q (q (w 0x97c0df833d0cc2 0x1c40858010867b 0x8b43e5821706fa 0x460a3803f067a) (w 0x1f2c00880410cc1 0x51c01f833d045a 0x10641287348023 0x1ba40d0805704ba)) (q (w 0xcf60a883db0806 0xdac0a3803f0022 0x190c1ab859a8023 0x1dac22487f08743) (w 0x19041ab8598877b 0x10cc18f8652877f 0xf4e219859c863f 0x15121ebc71f0b71))) (q (q (w 0xd5c219868909ea 0x187430d86191032 0x105e30f85890c1e 0x1d8424787bb0f6d) (w 0x1a942bb443587c6 0x10d621a84378df2 0x166c3cc80ad01f9 0x10d433786430af2)) (q (w 0x15fc3f7859c886b 0x16ac125887c8873 0xebc1c5843906ae 0x14ac2a7841905b2) (w 0xe841a483e3091e 0xe8620b8435077e 0x1e6414f86870e45 0x111a14fc6430b36)))))) (q (q (q (q (q (w 0x1a442a2848b063e 0xef41df83e3091e 0x6a412f8217053e 0xf5c2cf429f8742) (w 0x105c14f831f8c8e 0x440898111021a 0x1fa404880c4853f 0x68412e8735041e)) (q (w 0x5441c084030dd2 0x44088829f007e 0x184a008c36b028e 0x19742c985af0576) (w 0x1c431285cf0cbe 0xaec2c9429f8f96 0x1d4c31285cf0cbe 0xf5e247854500aa))) (q (q (w 0x16d41ce80390749 0x19742eb862f0b36 0xa7c039841707ae 0x1742ba40398f96) (w 0xe408780710d62 0x94c03885d08073 0xe601c810b04a2 0x123c286802d0ced)) (q (w 0xb601c866106a2 0xb401cc15110f5 0x9641b58147007e 0xbec111402d8022) (w 0x7b40da849109a2 0x1540ae87f50f6e 0x15141de87610776 0xf2c348848b091e)))) (q (q (q (w 0x1c6259851f07c6 0x18ac33882bb0b31 0x151402a80710ba6 0x3743524071891e) (w 0x6d61ab85690afe 0xd74111c3650da5 0x118c22381b7043e 0x9843fa85710b1e)) (q (w 0xefc1f181b50796 0x15142a7851f00e2 0x1c620b848f0966 0x190c2cd87990b41) (w 0x105c18f83a100e2 0x1bb41e84071848a 0x1c401f81b582a2 0xb408681110226))) (q (q (w 0x7fc008825904b6 0x1b6401f4011828e 0x1a5c1be402d845a 0x1dac1f0842505b2) (w 0x191c3a1859e80e3 0x6240d1805700e2 0x8940c887e30f46 0xfc36c81c1042e)) (q (w 0x4401687cb0e1e 0x100c14a402d828e 0x5440e081a1034a 0x440a3802d007e) (w 0x19844368314805b 0x153c029846280e3 0x184a0dbc48f0ea6 0x18ec2c985af0e66))))) (q (q (q (q (w 0x101c0d1816b036e 0x6dc174863a83ff 0x1c420381ff00ae 0x96c1228191080e) (w 0x14dc3e58147007e 0x1c6008802d04b2 0x1e8c0a487e70ded 0x1c4085825104a6)) (q (w 0xfc01c825b0fc6 0x440168259028e 0x101c17f855080e3 0x1c408485370322) (w 0x96412d803f0072 0x440a3802d048a 0x1c60ba81a0805b 0x1e8c03884110fc9))) (q (q (w 0x7043f1870f0f82 0x1c60088147007e 0x1f120dbc7e70349 0xffc0d1806d0016) (w 0x9540f781b7029e 0xe429b8191031e 0xfc0e0807104b2 0xb408681110226)) (q (w 0x16ca008c1470022 0x1a5c3a986990216 0x2094108402d8cb6 0x10cc33f85408073) (w 0x1ec064844a80e3 0x125c06585470206 0x1bfc29a852d0956 0x16742bd87f105ce)))) (q (q (q (w 0x197403886608193 0x6142ab40718cbe 0x111c1f184c2828f 0x120c2c4df0cda) (w 0xb20dbc7d502c2 0x1dfc1e7402d8ce6 0x77c09c820d012e 0x1cf204bc1f10faa)) (q (w 0x16cc30c86f90a32 0xd8c175856883ff 0xb6086802c841b 0x15bc175851105a1) (w 0x97a14ac1a9037e 0xfc308829505ee 0xf8c30e8007073a 0xfc0a18036852b))) (q (q (w 0x6a437f40378ade 0xc041108222853f 0x151c3be87ff0d12 0xa7c295852d0a06) (w 0xf8c21985c10c16 0x88e308861b0c32 0x784111814708c1 0x6a40dc81bd0a86)) (q (w 0x51e21986190c36 0x3d43ff80cf0d11 0x15642aa849f0a8e 0x51c12f82450c5a) (w 0xdc30882f301be 0x44408985890ade 0x10cc2d382950c26 0x33e30c861b0c3a))))))) (q (q (q (q (q (q (w 0x92c3db81cf0ae5 0x16ba05ec0bd05d6 0x10e20a3c65f05c6 0xe9405e8363021e) (w 0x123417f8147074e 0x123c2a7850d08d6 0x2f6067874b0dbe 0x9520a3c839036d)) (q (w 0x25c3b1812d0256 0x15ca0a3c14704be 0xe4a0dbc57b0aca 0x15941cb80e10132) (w 0x33422341cf8dbe 0x1644219873d058a 0x12240db81cf0ca6 0x1a120dbc6df103a))) (q (q (w 0x15fc2d68447019a 0x6da029c05500a6 0x6a412d81b9037a 0x844052801c80ab) (w 0x14c02a825f012e 0xf8c13083cb028e 0x1234255881d0a42 0x123c2a7854508d6)) (q (w 0x92c0ff40538e96 0x44408980530b66 0x11ac255848d017a 0x15e2029c0cf0022) (w 0x15608987990ef2 0x1d3c255839d0cba 0x16d412585b508d6 0x33c0298675012f)))) (q (q (q (w 0x10cc34d87fe80a7 0x2f602982170c3a 0x1edc0d9805b0191 0x10ec2bb40c98866) (w 0x32422383e30df2 0x12ac00380710226 0x326247854508d6 0x19c42d985c50c9d)) (q (w 0xd1417e82850dde 0x68409c820b0686 0x614064803f02ea 0x123c29083490a8a) (w 0x4405e881d077a 0x8ac1168225042e 0x186a029c05304ba 0x14e0298675012e))) (q (q (w 0x208204bc1750345 0xd8c3b040bd825a 0x97a064c66d0b06 0x252066c2530372) (w 0x97c0d48419041a 0x2f406680c904a2 0x15141f18007007e 0x1b4c0c04095891e)) (q (w 0x88410f836506ba 0x195c2c983990866 0xf2c04a80710cbe 0x14841f1854f04c2) (w 0x2074016848f0912 0x256086810b0212 0x1c4223836307a5 0xf8c2a28217077a))))) (q (q (q (q (w 0x424016848f012a 0x1942016c053021a 0x42432e86830a16 0xb6029802d021a) (w 0x12e02682ab0095 0x153c235848d027d 0x1d2c026c6df091e 0xb4432a4053805a)) (q (w 0x43408586610afa 0x123c286805300e3 0xcaa016c02d0cee 0x14e2d786130496) (w 0xfc034885b006d 0xfc00380530226 0x50c17380ca806f 0x76c224885b0b9a))) (q (q (w 0x1a423584ab068e 0x85c11680530226 0xde01f8007006e 0xda029c22b00c1) (w 0xde0168053067a 0x44c3cc81650af1 0x18601f80070cba 0x1f5404c84a30d45)) (q (w 0x95c12e839701c2 0x1ba40d0865100ae 0x1840a883810806 0xdc333861b0b6a) (w 0x8fa01bc02d00a6 0xa9a029c24b01ba 0x5bc0b6823b07d2 0x29c0cc8101088e)))) (q (q (q (w 0x151438482170152 0x17c437d86cb0956 0x10cc235848f0e96 0x15d433d805b0cbe) (w 0x18942e7865d0b26 0x42c08486130cae 0xdc01683c9021a 0xf42030c03f000e)) (q (w 0xfea04ac22b037a 0x1c5c286827309d2 0x204432440998f66 0x264053c6130aea) (w 0x1c5c075868c8133 0x186c32e86830ca2 0x10c07c838b0132 0x29409281f3008a))) (q (q (w 0x42439a820f0faa 0x97412d81bf021a 0x1ba40d080570352 0x2541c080370806) (w 0xb400881510dda 0x134251401180c2 0x15f406e805b0202 0x187c08681130b72)) (q (w 0x442fa80070cc2 0x1434038813e806f 0x128435c86df0d9e 0x195402b86a30946) (w 0x19dc20186e90c3e 0x18dc04a815107b6 0x4601680370022 0x1922016c19d007d)))))) (q (q (q (q (q (w 0x15d4348848b0962 0xb4086810b0c26 0x232016c03f000e 0x15ba01bc12d0456) (w 0x11630885a7067e 0x7bc11280570071 0x1e941ff87a30346 0x13611580bc8073)) (q (w 0x1340c887e30071 0xe6008802d0382 0x1fc201802700d9 0xf4411282a50846) (w 0x1bb40d28047012a 0x1f8c01c81510342 0x46008802d0382 0x16ca013c10d00a9))) (q (q (w 0xc843eb402d8e7a 0x70a01cc31104f2 0xe4392405580d6 0x18619387588073) (w 0x363b486cd0019 0x1c613682690681 0x107a046c2310145 0x81204ac3c3078a)) (q (w 0x2740194099898a 0x19da019c0d301aa 0x15ca051c46d08de 0x2f642186fb00ba) (w 0x1a1428280eb0709 0x32e0a086c68193 0xfe2067c2e50939 0x1922069c2c1058e)))) (q (q (q (w 0x1aec12140d58bf6 0x169c2c2804481f3 0x2ac38240458c22 0x1861918060824b) (w 0x1ee209fc4710f41 0x69a030c75900c2 0x9742b340238046 0x3f433883ed084a)) (q (w 0x44c2bd86350cd6 0x3f6088859d015a 0xa2c3388783075d 0x11a20a1c3490cd6) (w 0x79c0bf853f0392 0xc2c1cb80f501ee 0xb74045827109e2 0xd340a187770676))) (q (q (w 0x37439980fd06aa 0x110c20980530496 0x1ae424d86330cd2 0x129407784a30d9e) (w 0x4442ce80ad0206 0x1874089857b00ba 0x1e143c180608117 0x19ac322836f0ebe)) (q (w 0x16da045c08b0c6a 0x1912045c08b021a 0x3d619282a10512 0x10f207ec3f5057d) (w 0x3d422c41438466 0x96433883750c6a 0xbd42bd82d90842 0x62c0c7810d0b6e))))) (q (q (q (q (w 0x3f40a183930c3a 0x19ac045871d06ea 0x50c1c981c50c6a 0x22c38e837501fa) (w 0x30a07ac6350cd6 0x1dcc1a2830d0a5e 0xa2c0a08645007e 0x181c1ba86350ce2)) (q (w 0x4e414285ed050a 0x1acc357820705aa 0x2ac08184a5094e 0x97c38882170c0e) (w 0x3f40a18393038a 0xdd4088859d05e2 0xb6431a866b0e3a 0x15ec02e808b01ea))) (q (q (w 0x3f2045c08b05ea 0x4b41fa82350ada 0x7bc3e986d881eb 0x12ea0a3c03f0382) (w 0x13e419d41658282 0x6063f0876282ff 0x5620c2c6950205 0x7d4002419d804a)) (q (w 0x8bc0b3877b0ec6 0x50c20887a2834f 0x109416187ad06f2 0xfb40b1854904de) (w 0xeb422c41638fc6 0x43412a81fb0bd2 0x8cc3d141b78db2 0x3d40ac41c3846a)))) (q (q (q (w 0x6dc0d081a3004a 0x960b187e30386 0x5660d082b90345 0x9420881750842) (w 0x161c0c2402582c6 0x44403480c30072 0xaac15880030016 0x15243da82d905da)) (q (w 0x9401f84110846 0x2b41cb80c882c7 0x160c2a18303030b 0x69a041c31d0106) (w 0xcec19a85870692 0x6dc42b84fe836f 0x3d4181804501d6 0x10443da41b78326))) (q (q (w 0x1ccc16b816b0556 0x1644308824b01ba 0x6120dbc1b70b5a 0x193c30c85b30dd6) (w 0x1a40db828b0b32 0x4ea041c0f50106 0x3d40c98083000a 0x2c0ef87c48107)) (q (w 0x9438587e900da 0xfc0e087a30db2 0x44c088810d0106 0x108a041c0f50dfa) (w 0xeb40098283081e 0x53c3bd80c506ea 0x9443d81fb0422 0x70436c81ef0396)))))))) (q (q (q (q (q (q (q (w 0x17ba009c6fd0222 0x16ac30785170d76 0x4c04141858c72 0x22c0b381a70027) (w 0x20e0868037045e 0xd2419c83ed09dd 0x3bc38685fd0106 0x2b425184a50d72)) (q (w 0x16b42c882fb0496 0x204c19786230c9a 0x6de08681110116 0x8bc04186fd09dd) (w 0x16ea0e1c3ed04de 0xf620e4c0ff0d0a 0xd24142876f0c62 0x1c2407787810676))) (q (q (w 0x161c0e484a3094a 0x44419783ed0386 0x73e0458303021a 0xc0c145877d0b65) (w 0x129436f80ef0676 0xc0c0e781c90946 0x18420e7c10d0116 0x1cbc28441b7836e)) (q (w 0x15fc108877d03a2 0x161c40c80ad045e 0x6dc18181cf014a 0x22c088810d065e) (w 0x61402d8146836f 0x20c10883ad03a2 0x15c409d822f006e 0x6dc089810d0c7e)))) (q (q (q (w 0x8bc3e7877a828f 0x76e03087a6839f 0x116c22c83ed064a 0xdbc3c281e900e2) (w 0x76e03881da83cf 0x1120f9c6af05a9 0x1a40f984a70d46 0x1d7c16c8025007e)) (q (w 0x1fe43b781db0646 0x73c0f3823304ba 0x7a43c2828505fa 0x51c1b783450686) (w 0xe120a3c113021a 0x1ae436f824108be 0x5ac07580ff0946 0x1ec401f8163008a))) (q (q (w 0x116420e80c3004a 0xc943af877b08aa 0xc4c18882810646 0x43417e830f0126) (w 0x51c05281130222 0x97420181628127 0x55422d81f90782 0xa5c1f681670ede)) (q (w 0x1d6c1a080f50f0a 0x30c041813a8187 0x70c3314083836e 0x4ec0c2822f006e) (w 0x64c034808306de 0x4a041c1b7021a 0x22c388887b02a2 0x4e0e08025045e))))) (q (q (q (q (w 0xa5c009836f0681 0x8bc388887b02a2 0x14bc3f181cb004a 0x51c041803f0382) (w 0x1fe43b940138126 0x1dec0d386d903f6 0x1e1407a822f02ce 0x20d4083402586de)) (q (w 0x37412580250bfa 0x16b431c85910c22 0x4340db80130c46 0x40a009c08b0222) (w 0xd84273402580ba 0x20a416a408386b6 0xf4401f40938336 0x92061c1a90366))) (q (q (w 0x1f3422c40ff814a 0x3fc10941478452 0x130429a81390956 0x200a07fc0690dfe) (w 0x2fc378416383ba 0x11641f985da817f 0xe3c1d3416788b6 0x15408f418585b6)) (q (w 0x7bc3fb8803022a 0xfda02ac14f04a2 0x1cc0c6411f8f26 0xc6404484e0831b) (w 0x69e0b5874c8113 0x4120dbc6e306bd 0x374361417f82fe 0x14141c441c383ae)))) (q (q (q (w 0x76e02e8578839f 0x920eec19b007d 0x9ba0f3c05d0dca 0xab416941e987da) (w 0xa1c07786af066e 0x79c25284a7051a 0x135a077c05d0206 0x73c35141e781c2)) (q (w 0x72430841cf81d6 0x1e3c3a5401d803a 0x524023806c8393 0xb3c19d40478dee) (w 0x183a0f9c389020a 0x116a0fcc05d0d46 0x168a0ffc2130706 0x6740d041f783ee))) (q (q (w 0x1b043c0419d8346 0x1d42105c3530752 0x10cc2af420d8516 0x76e08981da843f) (w 0xcc018815d00ed 0x934127809f090a 0x175c31780f701e6 0x20e412f40318cca)) (q (w 0x1de1c386508067 0x36c03b83970ca1 0x128c36f810d0b6a 0x16d40ed80db0202) (w 0x179a04fc65d021a 0x1da06dc29d0532 0x1b7c08685b5073e 0x8860ed81010946)))))) (q (q (q (q (q (w 0x190c3af838b00ed 0x128c36f82d900ef 0x19740ed80a30202 0xcc43be86508447) (w 0x3c2114c0ad01a2 0x8a403a80f308be 0x88c14684790136 0x175c31786d505ae)) (q (w 0x16d408985790cca 0x27c088859b021a 0x126425186df0936 0x8840ed8101094a) (w 0x36c03b40758cba 0x40425186df05b2 0x1dc16e807480ef 0x166c089857903b6))) (q (q (w 0x1e64051865d0222 0x1e6203ac65d021a 0x18203bc65d021a 0x19d2030c75f06de) (w 0x5fc32886430606 0x121204dc643015a 0x344028815b013a 0x14041b380310e06)) (q (w 0x2a4017801f04e2 0xe1433a80870602 0xcbc3af838b0ca2 0x18bc17082cb0136) (w 0x15e416c86650bae 0x166c08685b50226 0xad405184430222 0x128c36f849b00ea)))) (q (q (q (w 0x129c24a84a50932 0x19740ed80770202 0x1d41578650803f 0x4e4364401f803e) (w 0x1944075861a805f 0x146290884c8063 0x14a03ac1d70ead 0x75c08380778d76)) (q (w 0x14c06e882e810f 0x27615483f68137 0x11b433a808b0cf1 0x16c25e409f88de) (w 0x34623880068153 0x36e0e383770189 0x3c610686eb066d 0x1cb422c83250621))) (q (q (w 0x1c5c35a810281e7 0x1e2a0bfc71b00ae 0x1e3409b41db80ae 0x84209bc443045e) (w 0x1cf2110c0a509aa 0xdbc3e8407780ee 0x21bc2d542238022 0x952114c56b0afe)) (q (w 0x4b40b0825f021a 0x1da0b0c22b0256 0x1ef410981d1014a 0x11b43ce422b845e) (w 0x122c4298228845b 0x42114c19b097e 0x8843a042318dc2 0x94408580328443))))) (q (q (q (q (w 0x9f403e4033844a 0x72e13d81ca80fb 0x2ea11fc4710f35 0x2541fc40bb844e) (w 0x89e0388758812b 0x34a046c3730119 0x9b40b340d384ee 0x226132808882cf)) (q (w 0x1b62063c0c70301 0xf54202405580aa 0x1243da84210303 0x5d40d084110bc6) (w 0x9fc06940498376 0x6ee236821e81a7 0x31a023c1bd008d 0xfb412340c7845e))) (q (q (w 0x2b418180c8837b 0x167c32387fd0c3e 0x11b432a40c988da 0x1a404b803e843f) (w 0x1174214409780ae 0x1c2420283850762 0x73c25182ab0dbe 0xfc02280eb0bf6)) (q (w 0xcb4024817705fa 0x1c7405f80a10252 0x25c064837100e2 0x10fc21183ad0756) (w 0x71420887a5013e 0x43408881310266 0x87c05182310226 0x12c1c340458022)))) (q (q (q (w 0x1ff400a80df01ee 0x1bc0b5846d0b72 0x3b410f81930d3e 0x40c25186df0936) (w 0x1df42138468802b 0x16e43fe861f00a6 0xfc3f2840708da 0x1ae436f86cf002a)) (q (w 0x29406081030946 0x7c42f282110272 0x87c08987c1048a 0x8b41128163026a) (w 0x114118810d006e 0x14a00ac0110146 0x129c35c85610926 0x16e430f85ef0946))) (q (q (w 0x6a40e0803f08da 0xdc1168225043e 0x44118810d0146 0x8c404f8015008a) (w 0x11b42be40158022 0x27c36f8766806f 0x16e432385ef0946 0x5410f810d08da)) (q (w 0x44c008803700ba 0x11b430f40118462 0x18e40fc8570802b 0x12e09b8010808b) (w 0x1942037c46f1081 0xd241b7864301de 0x15e42eb86650022 0x13a04bc0a50226))))))) (q (q (q (q (q (q (w 0x19bc03d807900b2 0x97c0a881d90352 0x7840fd8085013e 0x175c332862f0096) (w 0x58424a81110b36 0x84411580970ef6 0x1ae430d805303a2 0x129c357822f0946)) (q (w 0x44c2bc805d004e 0x11bc09f8471003e 0x6e40ee404f8022 0x5440fe40598352) (w 0x1d8a03cc011045e 0x1c440c780790302 0x116c027813100b2 0x7440b58211012e))) (q (q (w 0x14c120813902c2 0x1bc30d824b0456 0x158435782d30556 0x9c25184a70d72) (w 0x44c00f857900ba 0x44117813f08e2 0x11bc2da401f88de 0x7c09f810d004f)) (q (w 0x13e3a28570803f 0x7c027820d086d 0xdbc1a4810d0226 0x854109404f8022) (w 0x8bc02780a50422 0x1f24016404f8022 0x4e42458521014a 0x51c34885630422)))) (q (q (q (w 0x1dec00f81af03ea 0x44117845b07c2 0x88a016c04f021a 0x4341f7804f904a) (w 0x88202cc05d0d4a 0x1e606e806f8496 0xb411780590ad6 0x4400f8113021a)) (q (w 0x13e00f804e805b 0x206430781b70049 0x15bc30c805d009e 0xb60898111005a) (w 0x16d430d879900dd 0x44117802d009f 0x13a016c10d003e 0x434008801f045e))) (q (q (w 0x14d42558024809f 0x30c05283e10dfe 0xdbc038822308b6 0xb400f8011045e) (w 0x8bc0204059809e 0x7fc1ee406f8022 0x3fc11483e10272 0x174037803f0366)) (q (w 0x44400f822f00b2 0xb408681130022 0x75202cc04f05ce 0x1be1f08457010a) (w 0x44c00f803f01fe 0x13c30680c305ce 0x1040168011045e 0x44117805900ba))))) (q (q (q (q (w 0xf7a016c02d003e 0x15ba011c0230806 0x8bc016856b00f2 0x4340898011003e) (w 0x15d433d8794805b 0x42c02985ae8083 0x1d2c2b086b90082 0x1f52020c613103a)) (q (w 0x1a404d85af0066 0x84c0e88613014a 0x1c008822f0f7a 0xce016801f007e) (w 0x1c32e81d10081 0x4e4016801f007e 0x10441d82108083 0x44117803f0066))) (q (q (w 0xac0114041803e 0x201439a86ed0d7e 0x8e008822f02a2 0x7d40a3809d08ad) (w 0x8c11781af009a 0xae00887bd0082 0x1874307820b0c21 0x200c05d80bd0b12)) (q (w 0x8440538717014a 0x97c0df801f042a 0xac3b881af03f6 0x44117802d0046) (w 0x2f42e1404d8082 0x2940a7801f009a 0x97c0df82150422 0xac3b881af03f6)))) (q (q (q (w 0x104008822f0046 0xae394835e8047 0x1bec052811f0295 0x4411781af025a) (w 0xac31d8041803e 0x19742ba865b00ba 0x1662026c02d003e 0x7c08486fb015a)) (q (w 0x16a4022404f8c82 0x216c357848b009e 0x7c02085630d22 0x1faa022c04d0e2e) (w 0x8bc10887250f8e 0x13e01180030022 0x15c2022c05d0089 0x20419980a5009e))) (q (q (w 0x1c5c0228573107e 0x7c0268007007e 0xac020860e808b 0x17430c861b003e) (w 0x32015c0450ade 0x1e343b8814903f6 0x1c44011806b0886 0xac008822f037e)) (q (w 0x67c0b98254801b 0x1c44085800d0bca 0x8c00881bf00d6 0x1dc2d7400d8056) (w 0x84c0e880a50216 0x184c008822f0f7a 0x4ac08581aa8083 0x1040ab8749025a)))))) (q (q (q (w 0xac006803f000e 0xc016801f0022 0x14c437f400d8046 0x197430985750c92) (w 0x10c164838b02fe 0xff4200871b01b6 0x115c09783e107be 0x1e7c33e82f9028e)) (q (w 0xcc0da81a9037e 0x1e343de8213014a 0x7c008822f0886 0x2c0078003005a) (w 0x1302011c00d0046 0x15d43cb805f00de 0x4e4008822f0cf6 0x54401f80070cba))) (q (w 0xb400f800d0046 0x1b3c171865e8057 0x214c25186b90dbe 0x42c2d7861300d2) (w 0x54401f80070056 0x7c016800d0046 0xf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(2,8486331036855224877224),(3,1966263),(4,118761685573767),(8,2031799),(9,136905372737665),(10,16644055098),(14,19194413078),(16,114910240563337),(18,19193315345),(19,131951865372700),(23,752171509736661006),(24,16107044891),(27,136349106577424),(28,1035946121862725766),(31,1425454),(32,1008906932986191968),(35,824254950418808966),(36,132502896615563),(37,100617394946216),(40,15680200893645053157423),(42,40047537165144665229593056971301666983),(48,75264118786712700137832642),(58,4722884429266077171738),(59,32438948700182),(62,132506722246861),(65,123314123386405014953541657),(67,517946396431851545),(68,2028471242300489109506482273075206),(69,136905372737650),(70,75263565325826098019377288),(73,827035228702344553834146553870),(74,9150670557827942711496),(76,13909362977973501091862),(77,265739867751890958),(79,15100551282),(81,16644964481),(84,216198623187353617),(91,4722884453457749278807),(94,79173427617814),(99,9187564042674075263150),(101,4722830383870988599310),(102,101166815223965),(103,576514084791599121),(104,12281716783),(105,1117025214175879373),(106,1288152645173207087),(120,12618608844706278989846),(121,136903359135890),(122,16712081577),(124,1292565532004139034),(126,136905372663977),(131,1288061932712206361),(139,544998784414572632),(141,2028404386284037923462673126735878),(144,1026919682631098536),(145,7158165463545855164550),(146,70372435550233),(147,14905419600110310195234),(157,14362787926),(158,2089335797133173826439968242941962),(159,16107962497),(161,136903694917813),(162,10847144907794660253702),(166,10469457947),(169,19194413070),(170,75264524642109965081100456),(172,8597218666330316988586),(177,968375087236817043),(178,31131869222130632009891854),(179,75264524628593670587252920),(180,128104850071694),(184,1342097980676988938),(189,95669055742090),(194,1585337444088897613),(197,1121528813870096557),(198,62678673006609),(200,9150670557827942449320),(202,3288653839),(203,11142297321521979711530),(206,8486322025807343861928),(211,770185909051547674),(218,1040432681274704047),(221,66528171884636),(222,9187564043224166629552),(225,4243142982560129671197),(227,9187505488733838868674),(228,576524531696025650),(229,1121528813467541680),(231,409872651033993230),(233,14351864157160289263626),(237,78623671803933),(239,12081062034),(242,132506990485680),(243,287236849089221411937397956637),(244,136905372786883),(247,132503299317935),(249,856757880895007686586844528662),(251,136904768463029),(258,11437499272096421175318),(275,1035946675981140168),(284,67133518578307852587661242631723483170),(287,193520556769309),(291,9187564043773922443440),(292,70370489188366),(305,247615514018863101733507317766),(309,1026940026280878283),(314,193522167455817),(327,252231819058159630),(328,1121523315238314134),(329,1040450275608019079),(333,891425031574052344718489354278),(337,68917110623752861074866346),(344,13691871370),(383,15033663581),(388,12470404365078758055954),(443,9187505488733100589209),(465,4722884429816101527578),(473,23757373539),(474,23757471843),(475,1884387),(501,14351864159359312551942),(504,136904701575337),(516,118761685942470),(518,118761684885527),(522,123159598211216),(544,16443408564),(548,66528171720760),(565,3539072),(572,14351864145614343323654),(573,34758831188952051322503190),(574,14499438098204019736582),(575,14315123789751604543522),(576,14942159955973048975366),(577,15089733908562725388294),(579,1508763056686546982),(581,3514655),(582,3547451),(583,3383424),(592,3383583),(597,3547423),(598,3187043),(599,14942313105852063088706),(601,3440768),(612,131951596937240),(615,3547447),(621,13872496542762679066649),(622,166029410197518),(625,702641815480746012),(627,15052993570294320398402),(629,97318524043280),(630,136904768422068),(635,3121495),(638,3514711),(643,3514715),(645,6510305368),(649,4722776358269995270214),(654,3039591),(655,3449191),(656,3481959),(659,13652184952592550117458),(660,238050374803478),(665,193521630584924),(667,132503500562588),(668,3449203),(676,1121528814205984944),(685,70375254491216),(688,3481903),(690,940939013525417476616874319901),(724,1504258906229702670),(744,1008905284121591904),(746,299615645683329272013247643682),(748,15089733922307694616582),(750,15052993577442286829634),(752,9187564044322335940742),(753,1085463729074946190),(756,132505111232683),(757,1049465169229701254),(765,157236270161967),(779,9187564045974489211056),(812,3800277003555106373649),(830,16443138194),(832,123151745507355),(834,157236270161942),(837,15435874331),(840,3506304),(841,70375254491224),(843,70375254458448),(845,3088512),(850,8590147601),(852,136904768675993),(853,1008921229120831632),(854,3514721),(855,3481935),(857,3449143),(860,3416379),(862,157234122432529),(866,157236001693710),(869,3547439),(872,1121530462063755417),(874,14315123807345938333762),(876,132503769120943),(877,215419702899913913437641719833),(879,3416411),(880,16644833409),(883,1121530463808970936),(891,100617059377294),(892,126454307012635),(893,8590114830),(896,1035927975893524519),(898,8590319638),(899,13651108582383788974135),(901,103915594293390),(904,136901815623856),(905,8412728726839155589314),(906,8412692695292619317442),(910,8892357587952331268290),(917,576511335945879578),(920,1292566082363932698),(921,3210003717241516040217),(923,132506990739625),(924,1121528813870252208),(925,132502963167313),(926,157234122432534),(927,8590319642),(928,8590147606),(930,8590114833),(933,3408000),(934,576493741612023834),(936,576509136654090262),(942,132506721845421),(945,8486331036855090659496),(946,1540287703315832914),(953,75264118786712700272050370),(955,43985162944529),(957,136905573990583),(960,12618090910408166268950),(962,136905372664009),(963,4722830383871055749134),(964,136904768684185),(966,15369437304),(968,11437499272096421175334),(986,129757808771242),(990,136901480038566),(991,136904768684215),(1002,101167352152230),(1005,19193520150),(1006,13691871375),(1007,96768767614991),(1009,16175112368),(1012,101167351849095),(1017,15828315339213513621526),(1024,9187491977930661314694),(1025,968375087236792467),(1031,70374851567630),(1033,10469466139),(1035,117657945169943),(1048,2213875024314650247182),(1051,157233853874183),(1053,10134487087),(1057,70374851567638),(1059,1121528813870317752),(1060,117659958722583),(1061,100061665476635),(1062,13208337187767973240879),(1064,132506721910957),(1065,157234122432526),(1073,16643981339),(1077,1008892087028686936),(1085,103916198355110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c11781bd018d 0x189c006c0110e22 0x184a00fc19301a2 0x12fc245802381aa) (w 0x4e42ba805f0336 0x7c00381cd0352 0x129c011401f81a2 0xc1c0e7402381a2)) (q (w 0x5bc202813d0556 0x66c0cc816b02da 0xedc20d80230ac2 0x1b9c22b81e10cb6) (w 0x1f5432f81a90c92 0x15d402f800d0cfa 0x189431386130082 0x84c04880d10cae))) (q (q (w 0x8bc0c9801f0f7a 0x48a006c0070022 0x18ec0b1805502f2 0x7dc1f083cf0516) (w 0x7040da865b0c4e 0x1b6443d814f0272 0xfc008822f000e 0xbbc355401f801a)) (q (w 0x12421184050562 0x12c1f9841102ea 0x6d41db80f509da 0x3401f80070382) (w 0x14a2011c011045e 0x7c1088523014a 0xfc324802303de 0x441178007001a)))) (q (q (q (w 0xe74067401f8c26 0x16ac23880dd0047 0x121c2d4402b8ae2 0x11c4011402d8516) (w 0x8e37c85770b66 0x8c016802b0c1d 0x8420a8115011a 0xf8409c82d900fe)) (q (w 0x214402b81a10846 0x3343858187031e 0x7040da86d90256 0x44117800d007e) (w 0x138a010c007003e 0x8fc2d54023847e 0x128428680231006 0x1fa402b801f0206))) (q (q (w 0x441178211014a 0x3c427b84668047 0x101c01182ff08e2 0x454035807f0846) (w 0x1dec052834901ae 0x9540f781fb0422 0x70436c8245036a 0x44117800d007e)) (q (w 0x8e0108007003e 0x42c12880470095 0xfc36c87e90046 0x441178007001a) (w 0xd2443540238042 0x11c412881fb0ef6 0x8c0d186f70242 0x1b64221878d0042))))) (q (q (q (q (w 0x1c006803f0382 0x3600f8011045e 0x7e00381ef03bd 0x1843b982ed02cd) (w 0x7c1088801018a 0x6d4036800f0016 0x1e340e081130396 0x3408880070886)) (q (w 0x3e008822f0fd2 0xfc00880131075 0x7e003800d0382 0x1a400f802f0425) (w 0x8bc0d481c1007e 0x1c00680110026 0x1c00785e2803f 0x4400f8711030e))) (q (q (w 0x8bc29b80048043 0x7c408682550042 0x3400f80110e22 0x7c412a818b000e) (w 0x1c44006810d000e 0x6f2002c011003e 0xeb4212402383d2 0x7c00680070f7e)) (q (w 0xeb42f4402b8022 0x3c0fd81a30ef6 0xac1fa85e10096 0x7c388800d000e) (w 0x14108820f0052 0x1d8a006c011045e 0x8c006812b0042 0x8bc003801f000a)))) (q (q (q (w 0x2ac2fe40058022 0x43c01a40078b22 0x2ac37d400d81b2 0x2541b683ae801f) (w 0x7e1bb87888023 0x1772010c0050275 0xa61d283a905be 0x17f2015c8130299)) (q (w 0x4c013402d9096 0x57c0ad83cc805f 0x152416187388067 0x1a4434b87f2806b) (w 0x10e0f182388083 0x11b42d7808b0b71 0x27c32f404588e2 0x3c303404788e2))) (q (q (w 0x3e0348471000a 0x122c42981090b6d 0x1a4007859d0d22 0x3e2f9861d08e2) (w 0x4442ce809f0249 0x14303800f0cbe 0xb7c273400f8be6 0x20c3498697071a)) (q (w 0x12634886ad030a 0x92c00781a70345 0x187402385b701ba 0x3c35284ea8097) (w 0x16dc023804b01ba 0x16dc02381db0c3a 0x2cc0f9400f8c3a 0xe44329404b860a)))))) (q (q (q (q (q (w 0x3a026c4710ab6 0x1340c6857b0216 0x1360028606801f 0xf5417687dd0809) (w 0x1d12027c4210846 0x16742bd80ab008e 0x3c32f81110226 0x3ac082400f809a)) (q (w 0x167c08b800e808f 0x1361b785990692 0x1c74069840f0021 0x1c4c1b7804d0b36) (w 0x461b485970b1a 0x10cc236869b0889 0xdbc2cf8349001e 0x1634389807d07c2))) (q (q (w 0x12b4293404d8b2e 0x60c2ea847f0602 0x4342bf40538866 0x14c0dd839700ab) (w 0x16542c5858103d6 0x57c23984b30a72 0x1754257804280a7 0x119423183950816)) (q (w 0x16542c5858100a6 0x14e4247854f0866 0xf9c0af84730966 0x123c2a284450b22) (w 0xd2400784330892 0x165c2c687130566 0x167c23980110792 0x46026859b06de)))) (q (q (q (w 0x44c2bf86bd0ad1 0x11b423584ab021a 0x152021c5890b3e 0x153c36f85890aca) (w 0x11ac247874b091a 0x10c009800f0b22 0x29423782488087 0x3743bb8285068a)) (q (w 0x15fc2b482e700ba 0x166c008810d0226 0x1b52008c5890086 0x164a021c38d071e) (w 0x11c4309404d88e2 0x14237860480a7 0x16623885d080ab 0x167a030c4710cb5))) (q (q (w 0x1b84088806b88da 0x1be238857480db 0x17fa038c46d0c11 0x2e403cc00508e2) (w 0x46055801080f7 0x1b402d828f00e1 0x1b60898005006e 0x16ba038c00500e1)) (q (w 0x1cc4083407d88e2 0x944029807d01ba 0x186a03fc24500f2 0x37407c408188de) (w 0x21600984c88107 0x21e00780870101 0x214009810d004e 0x1cea042c01300aa))))) (q (q (q (q (w 0x66c2d4884d0352 0x13ec36586af0a42 0x3a045c14109fe 0x82400a808d83ae) (w 0x2ac08184a50d66 0x1ac089803700b6 0x1da035c08500e2 0x43403685b90402)) (q (w 0x3c00a81d700e2 0x11b4035808500e2 0x1e14141406b8222 0x144265406d8286) (w 0x211c38a83dc80a3 0x4e40a0806103d2 0x192203bc06b00f2 0x11c4313408588e2))) (q (q (w 0xa0c19282268123 0x71420881e50a92 0x71c07e806d00b2 0x2561e3806b0122) (w 0x1f423881e70c91 0x97c029824504a6 0x1b402c81c5001e 0x24403c844f07ea)) (q (w 0x4ec1e3843100d6 0x1d72036c005012a 0x8cc02c4097838a 0x25c22d809d846a) (w 0x2a2036c06b00da 0x734057806f00ee 0xddc123804d0352 0x1b42288329089a)))) (q (q (q (w 0x1e400280950276 0x1b61e3806b0122 0x14c03481d70135 0x1e41bf810900fa) (w 0x1b413e827700d6 0x19640304077801e 0x1bc03c8847012b 0x1ec12f81a9039a)) (q (w 0x1ac04e80050276 0x1409d807b00ee 0x24a03bc06b03f6 0x14f429d86cb0d5e) (w 0xa8c3da83b10856 0x18203dc26b05b2 0x5ac201816502aa 0x17c02981d700f6))) (q (q (w 0x64c002841f08b6 0xf1c218809100f2 0x3c036840f04fa 0x97c0e6806f0352) (w 0x1ac02c809d03f6 0x24c1f680948127 0x73403781a900f2 0x16404e81fb04be)) (q (w 0x1474216409380d6 0xd0c14282fd079e 0x14a04ac00f0812 0x1840a0809503ae) (w 0x1e41f0844d07da 0x1b413e843100d6 0x2c01c4095801e 0x100c0bd81550006))))))) (q (q (q (q (q (q (w 0x17c02981d700f6 0x29404a841f08b6 0x73403780770126 0x7ec007825f0352) (w 0x64c002809d00b2 0x10c4035809100f2 0x1b4207827d078e 0x9f409884408007)) (q (w 0xc1fa87368017 0xe036840f0016 0x1ac001809d08ad 0xe603480468017) (w 0x824266848b010a 0x1ac03c814103ae 0x274373806100a6 0x11e007800300d6))) (q (q (w 0x1d94037805f0115 0x4ec1bf8303021e 0xd240308079000a 0xfcc13e8085001e) (w 0xc04e86e70016 0x2ac026405f80d6 0x27403c805f0da2 0x17e023806b0006)) (q (w 0xddc09d80af0099 0x14023805f038e 0xf0c035809100f2 0x1ac04e84590016) (w 0x1b6c026400b8006 0x71c1bb80e10276 0x3c0eb8459010a 0x4cc0018091000a)))) (q (q (q (w 0x14c03c80610282 0x1ac129807d048a 0x97c0c387b5057a 0x71420884230a92) (w 0x1443c840038016 0x1840a08053001e 0x7142a4809707c2 0x1ac00580790822)) (q (w 0xe2023c003042e 0x4ec0428345014a 0x122c1e78285008e 0x1e4426584cd0a42) (w 0x85c2298053001e 0xf8403081410006 0x71420880970a92 0x1ac00280790016))) (q (q (w 0x1ac370806b027e 0x2e00888168007 0x4610b8205001d 0x2c00a810d0a6e) (w 0x28c370811100e2 0x9201cc4a50d66 0x1c408980370016 0xe601c86e10222)) (q (w 0x68409c808d0411 0x3740eb8044808f 0x4340518831047a 0x17408184a30d72) (w 0x1b840058113006e 0x5ac023404580e2 0x7041228015008a 0x1acc001803f0146))))) (q (q (q (q (w 0xdc02e8103094a 0x1c4370800b0226 0x4e41ff81a0808f 0x11c36c8217040e) (w 0x17408184a50d66 0x1b840058113006e 0xfc05181c100e2 0x4436c40478006)) (q (w 0x5ac00a8045048a 0x17408184a50d66 0xdc001803f0146 0x1c4370800b0226) (w 0x68402781a28023 0x1b8402381910022 0xc01f80a30382 0x4637081110072))) (q (q (w 0x5640ce8235048d 0xfc0e08011000a 0x85c01140158006 0x40c25286b3040e) (w 0xd400f804d0156 0x1f8c008801507da 0x68c02b81a10272 0x1e4001803f0382)) (q (w 0x5600880130122 0x54264808700a9 0x54086813e803f 0x9c088801e8047) (w 0x5600a813f0046 0x5ac0eb80830e79 0x2c0078081002a 0x154088810d005e)))) (q (q (q (w 0x5200fc011027e 0x8e001803f02ea 0x116407e81fb00b1 0x44009809d04be) (w 0xc01f801f0382 0x1b143ef847a805f 0x75c11e84d90916 0xfc0e0801502d6)) (q (w 0x4c03c80b90006 0x8c01740358022 0x62430b86d88047 0x44001803f030e) (w 0x202017c023002a 0x91408680270e66 0x4ec00a816b04be 0x4fc1bd84c9000a))) (q (q (w 0x16201bc0110046 0xdcc07a804d00fe 0x97c00a816b0046 0x44009802f013a) (w 0x5401a813a802b 0x27412f824500a6 0x44002802f0026 0x70c0134013801e)) (q (w 0xdc10b8081021a 0x4fc02a836f0276 0x8c00880050026 0x70400f4011801e) (w 0xe001803f0022 0xc34840118e7e 0x56072804a8027 0x106200fc003074d)))))) (q (q (q (q (q (w 0xc37d40238006 0xbe0018692804f 0x123a01ac0030a25 0xc23540378006) (w 0x11600184b28073 0x1592023c0030e81 0xc05b404b8006 0x13e0018696809b)) (q (w 0x1e1a028c0030ab5 0xc38240538006 0x166001874c80ab 0x210a02fc0030745) (w 0xc06540618006 0x1ae001872a80d3 0x612036c0030179 0xc03a406f8006))) (q (q (w 0x1d6001824880e3 0x72203bc0030ea1 0xc40740798006 0xa6001802880f7) (w 0x102024c0030091 0x2e410440038006 0x444005404183ae 0x1e0427e80128017)) (q (w 0x16e02d805280fb 0xfa03fc5390089 0x6cc02d405580aa 0x994133870680b7) (w 0x1fe305800f00fe 0x1fe03f80050bf1 0x20603180e90201 0x10a041c089066d)))) (q (q (q (w 0x122c16f808103a6 0x1fc009804f005e 0x216008803e809f 0x1202000c07f0001) (w 0x1fc241408780fe 0x22e03f86d48113 0x11e2046c07f09cd 0x1fc23e409180fe)) (q (w 0x25603f85d88127 0x74a04bc07f0bb9 0x1fc08d409b80fe 0x27e03f83ea813b) (w 0x122014c07f0051 0x1fc021404980fe 0xd3c1a582628087 0x1341818015006a))) (q (q (w 0x141c27e848b0516 0xd6401740158026 0xd6404540358116 0x122c040809b009e) (w 0x1034035404d8026 0x19c04a406b808e 0x22e072804680ff 0x6c01d82b70105)) (q (w 0x9c01784fd0532 0x19240098077008e 0x1f42e5864b0006 0x6e34086488007) (w 0x24c03180e700e9 0x82410d8145096a 0xe426781d7040a 0xed4044851a8077))))) (q (q (q (q (w 0x144166838680eb 0x17dc13a804c80a3 0x1ab403786150c3e 0xe44028404d8026) (w 0x146009848b0202 0x142026c04d0c25 0x14607580130a0e 0x7e16d839b003d)) (q (w 0x1de0b880870971 0x9d404683590051 0x1fc023401f803e 0x2c40444029804e) (w 0x11fa014c029016a 0x1f6075809f0c96 0x1aa031c0630201 0x1ae1c8850b0692))) (q (q (w 0x1aa033c067106d 0x1ac010407f81d6 0x434005801c80d7 0x12a005c0130916) (w 0xe42a78507091a 0x16942fe80370026 0x2c2fb8005021a 0x15ca005c00f000a)) (q (w 0x12e342801d0216 0x4c245806d00e6 0x1c285859280db 0x18a039c34906e6) (w 0x192c00f8029012a 0x143402886550b96 0x7e009848b006e 0x17fc2fe80510bed)))) (q (q (q (w 0x1c03f85928053 0x10b42188459046e 0x14039834305fa 0x2ac05280450a72) (w 0x2e4010805183ae 0x18e007800b00da 0x15bc024810f0b11 0x185404580250112)) (q (w 0x4c24580810b82 0x3404780f28093 0x8dc1f883430526 0x842c483490522) (w 0x29405c80ab009e 0x184c30880670092 0x2c03186150b82 0xea006c0130916))) (q (q (w 0x218c07185cb0032 0x11c03087db0412 0x1acc009848b004e 0x5c201dc1d7008a) (w 0x5f4009848b0bf6 0xf400084b700be 0x46405880b500f6 0x1922000c0eb00e2)) (q (w 0xec05a8001003e 0x34007800b0792 0x24402180348003 0x19c040804d0116) (w 0x184c308827500de 0x430a85c10c3e 0x4c286848b001a 0x60058005006e)))))))) (q (q (q (q (q (w 0x4006c0050051 0x43c2b740018016 0x87404c84da803f 0x1c32a85910866) (w 0xd6084802a8053 0xee0d881ad0139 0x10bc215831b0611 0x22404b85328087)) (q (w 0x136000868a8093 0xbac02483e50045 0x8240258019032a 0x14ac2868051004e) (w 0x1acc009848b006e 0xa2011c1d7008a 0x172c00280230212 0x13407180e70c96))) (q (q (w 0x8e075802b0062 0x1041a780190091 0x8442480030d8a 0xc42e5864b0046) (w 0x143407180e701d6 0x1acc009848b006e 0x140168005008a 0x1da001c01b001e)) (q (w 0x2c408c803d02fa 0x6600b805f00e2 0x642ff806b0bf9 0x11c009848b0202) (w 0x17f400a80050326 0x180c30085bf0bfe 0x122c08080170032 0x40028013008e)))) (q (q (q (w 0xe00780030326 0x8242b9810f000d 0x1a2c018870100b6 0x1acc01f800501d6) (w 0x440eb8001008a 0x65a00ac003007e 0x1aa200bc23b0076 0x8641e6886307c2)) (q (w 0x146c101807d076a 0x25411d816d0362 0x2124003806900a6 0x147c35980fb016a) (w 0x4380868b008a 0x6607585cb000a 0x9c1048065002d 0xc4380864b0032))) (q (q (w 0x1407580e70d16 0xe436580450d66 0x47403a40178002 0x5400b80108033) (w 0x4200ac003007e 0x1400bc03f005a 0x1a001c0150006 0x114c0c84007806a)) (q (w 0x17ac0b486d90012 0xffc02c8421048a 0x15c0d181a502d6 0x122c05c81010042) (w 0x7040028013008e 0x1a432740098002 0x14003401581f6 0x1f7c104400781d6))))) (q (q (q (w 0x1c02286b3004e 0x3c00181c103ae 0x1e00680030012 0xc2418b8319005d) (w 0x57409381ed00f2 0x1a4029879102da 0x10c1dc83b30282 0x254043851b09e6)) (q (w 0x75c05a80fb09ba 0x1acc07180e701d6 0xe436580450a72 0x4401f80550172) (w 0xa6a004c007007e 0x80c01981270432 0x149402286b30a3e 0x21c00c823b02da))) (q (q (w 0x193c32580150136 0x3ac07387010b96 0x1404280b50162 0x15401f84130002) (w 0x5c00180070012 0x600d8005000e 0x600080070109 0x4240a9805d003d)) (q (w 0x2ac2c480130916 0xe00080050bee 0x942b7810b0039 0x400180130916) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h62 h79 h80 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1349,(R u125 (R u117 Z2743 117) 125),Z4042⟩,⟨(R u1 Z408 1),(R u98 Z1742 98),Z3325,(R u1 Z408 1)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2070,Z3729,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),Z2275,Z3920,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1414,(R (R Z2907 u119 119) u128 128),Z4081⟩,⟨(R Z506 u66 66),(R u98 Z1828 98),Z3460,(R Z506 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3789,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2435,Z3942,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1471 u31 31) u61 61),(R (R Z3016 u121 121) u126 126),Z4118⟩,⟨Z558,(R u98 Z1942 98),Z3543,Z558⟩,⟨Z935,(R (R Z2217 u111 111) u123 123),Z3849,Z935⟩,⟨(R u96 Z1217 96),(R u98 (R u82 Z2577 82) 98),(R Z3985 u93 93),(R u96 Z1217 96)⟩⟩,⟨⟨(R u15 Z314 15),(R u34 (R u1 Z1663 1) 34),(R u62 (R Z3198 u61 61) 62),Z4139⟩,⟨Z628,(R u39 Z2018 39),Z3632,Z628⟩,⟨(R u82 Z997 82),Z2241,Z3883,(R u82 Z997 82)⟩,⟨Z1288,Z2647,Z4020,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1367 u31 31) u59 59),(R u62 Z2767 62),Z4048⟩,⟨(R u1 Z424 1),(R u39 Z1752 39),Z3335,(R u1 Z424 1)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2086,Z3741,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1109 82),(R (R Z2302 u47 47) u61 61),(R Z3924 u93 93),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1424,(R (R Z2933 u59 59) u61 61),Z4090⟩,⟨(R u15 Z517 15),(R u98 Z1839 98),Z3465,(R u15 Z517 15)⟩,⟨(R u82 Z902 82),(R u98 Z2157 98),Z3823,(R u82 Z902 82)⟩,⟨Z1182,(R (R Z2460 u16 16) u47 47),Z3948,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u62 Z1509 62),(R Z3094 u59 59),(R Z4124 u109 109)⟩,⟨Z573,Z1955,Z3575,Z573⟩,⟨Z948,Z2223,Z3861,Z948⟩,⟨(R u96 Z1225 96),Z2594,Z3996,(R u96 Z1225 96)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 (R u65 Z1689 65) 98),(R u62 (R Z3202 u61 61) 62),(R Z4147 u121 121)⟩,⟨(R u15 Z633 15),Z2030,Z3680,(R u15 Z633 15)⟩,⟨(R u82 Z1009 82),Z2250,Z3895,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2665,Z4025,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2783 117),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u65 Z446 65),Z1780,Z3343,(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z2115 u109 109) u121 121),Z3762,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1126,(R u62 Z2332 62),(R Z3930 u109 109),Z1126⟩⟩,⟨⟨Z158,Z1430,Z2965,Z4096⟩,⟨(R u15 Z524 15),(R (R Z1900 u103 103) u109 109),Z3495,(R u15 Z524 15)⟩,⟨(R u82 Z910 82),Z2172,Z3830,(R u82 Z910 82)⟩,⟨Z1189,Z2488,Z3954,Z1189⟩⟩,⟨⟨Z261,(R u96 Z1538 96),Z3113,(R Z4129 u109 109)⟩,⟨(R Z587 u16 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3582,(R Z587 u16 16)⟩,⟨Z961,Z2229,Z3874,Z961⟩,⟨Z1235,(R (R Z2620 u55 55) u59 59),Z4000,Z1235⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u34 (R Z1729 u2 2) 34),(R u63 (R u62 Z3267 62) 63),(R Z4155 u121 121)⟩,⟨(R Z692 u16 16),Z2054,Z3703,(R Z692 u16 16)⟩,⟨(R Z1046 u53 53),Z2257,Z3907,(R Z1046 u53 53)⟩,⟨(R u82 Z1319 82),Z2682,Z4030,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1398,(R Z2884 u55 55),(R Z4059 u93 93)⟩,⟨Z459,(R u34 Z1800 34),Z3434,Z459⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u62 Z2341 62),Z3934,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z200 1),Z1455,(R u62 Z2978 62),(R Z4114 u109 109)⟩,⟨(R u15 Z531 15),(R u34 Z1918 34),Z3524,(R u15 Z531 15)⟩,⟨Z917,(R (R Z2195 u47 47) u59 59),Z3837,Z917⟩,⟨(R u96 Z1210 96),(R u34 (R u18 Z2551 18) 34),Z3959,(R u96 Z1210 96)⟩⟩,⟨⟨(R u39 Z307 39),(R u96 (R u80 Z1644 80) 96),(R (R Z3120 u123 123) u128 128),Z4134⟩,⟨Z615,Z2011,Z3595,Z615⟩,⟨Z967,Z2235,Z3879,Z967⟩,⟨Z1254,(R (R Z2641 u119 119) u123 123),Z4010,Z1254⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1736 98),Z3317,(R Z4165 u121 121)⟩,⟨Z722,(R Z2061 u103 103),Z3719,Z722⟩,⟨(R u117 Z1065 117),Z2266,Z3914,(R u117 Z1065 117)⟩,⟨(R u82 Z1329 82),Z2697,Z4036,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1363 u31 31) u59 59),(R u125 (R u117 Z2744 117) 125),Z4044⟩,⟨(R u1 Z414 1),(R u98 (R Z1745 u66 66) 98),Z3327,(R u1 Z414 1)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2076,Z3733,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R Z2297 u47 47) u61 61),Z3921,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1415 u32 32),(R (R Z2909 u119 119) u128 128),(R Z4084 u109 109)⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z3462,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3792,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2456 u47 47),Z3943,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1473 u31 31) u61 61),Z3071,Z4120⟩,⟨(R Z559 u79 79),(R u98 Z1943 98),Z3561,(R Z559 u79 79)⟩,⟨Z936,(R (R Z2219 u111 111) u123 123),Z3854,Z936⟩,⟨Z1218,(R u98 (R u82 Z2583 82) 98),(R Z3986 u93 93),Z1218⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u34 (R u1 Z1666 1) 34),(R u62 (R Z3199 u61 61) 62),Z4142⟩,⟨(R u15 Z630 15),(R u39 Z2019 39),Z3637,(R u15 Z630 15)⟩,⟨(R u82 Z998 82),Z2242,Z3884,(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),Z2652,Z4021,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,(R u62 Z2768 62),(R Z4051 u93 93)⟩,⟨(R u1 Z426 1),(R u39 Z1763 39),Z3337,(R u1 Z426 1)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2089,Z3756,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u82 Z1113 82),Z2329,Z3926,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1425 96),(R (R Z2934 u59 59) u61 61),Z4091⟩,⟨(R u15 Z518 15),Z1852,Z3467,(R u15 Z518 15)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3826,(R u82 Z906 82)⟩,⟨Z1185,(R u80 Z2476 80),Z3950,Z1185⟩⟩,⟨⟨Z244,(R u62 Z1510 62),(R Z3096 u59 59),(R Z4125 u109 109)⟩,⟨Z574,(R u39 Z1959 39),Z3577,Z574⟩,⟨Z951,Z2224,Z3866,Z951⟩,⟨(R u96 Z1226 96),(R (R Z2615 u55 55) u59 59),(R Z3997 u109 109),(R u96 Z1226 96)⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1692 65) 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4148 u121 121)⟩,⟨(R u15 Z634 15),Z2031,Z3683,(R u15 Z634 15)⟩,⟨Z1023,Z2252,Z3896,Z1023⟩,⟨(R u18 Z1299 18),Z2673,Z4026,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u95 95) u123 123),Z2859,(R Z4056 u93 93)⟩,⟨(R u65 Z447 65),Z1792,Z3375,(R u65 Z447 65)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2116 u109 109) u121 121),Z3763,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1129,Z2333,Z3931,Z1129⟩⟩,⟨⟨Z159,(R u96 Z1433 96),(R u62 Z2966 62),(R Z4097 u121 121)⟩,⟨(R u15 Z525 15),Z1905,Z3496,(R u15 Z525 15)⟩,⟨(R u82 Z912 82),Z2174,Z3831,(R u82 Z912 82)⟩,⟨Z1192,(R Z2511 u53 53),Z3955,Z1192⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1540 96),Z3117,(R (R Z4130 u109 109) u121 121)⟩,⟨(R Z588 u16 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3589,(R Z588 u16 16)⟩,⟨Z963,Z2230,Z3875,Z963⟩,⟨Z1236,Z2623,Z4005,Z1236⟩⟩,⟨⟨Z353,(R u98 Z1730 98),(R u63 Z3269 63),Z4156⟩,⟨(R Z693 u16 16),Z2056,Z3706,(R Z693 u16 16)⟩,⟨Z1052,Z2259,(R Z3908 u109 109),Z1052⟩,⟨(R u82 Z1322 82),Z2690,(R Z4031 u121 121),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1403,Z2898,(R Z4061 u93 93)⟩,⟨Z460,(R u34 Z1802 34),Z3452,Z460⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u62 Z2343 62),Z3936,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1464,Z2989,Z4115⟩,⟨Z541,(R u34 Z1924 34),Z3539,Z541⟩,⟨Z922,(R (R Z2196 u47 47) u59 59),Z3839,Z922⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3981,Z1212⟩⟩,⟨⟨(R u15 Z308 15),(R u96 (R u80 Z1646 80) 96),(R (R Z3122 u123 123) u128 128),Z4135⟩,⟨(R u15 Z620 15),(R u39 Z2013 39),Z3596,(R u15 Z620 15)⟩,⟨(R u18 Z972 18),Z2236,Z3880,(R u18 Z972 18)⟩,⟨Z1259,(R (R Z2642 u119 119) u123 123),(R Z4012 u121 121),Z1259⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1737 98),Z3318,(R Z378 u16 16)⟩,⟨(R u15 Z735 15),(R Z2062 u103 103),Z3721,(R u15 Z735 15)⟩,⟨(R Z1070 u93 93),Z2268,(R Z3915 u121 121),(R Z1070 u93 93)⟩,⟨(R u82 Z1332 82),Z2699,Z4039,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1364 u31 31) u59 59),(R (R u117 Z2749 117) u119 119),Z4046⟩,⟨(R u1 Z417 1),Z1746,Z3328,(R u1 Z417 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2077,Z3735,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1095 18),(R (R Z2299 u47 47) u61 61),Z3922,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1421 96),(R (R Z2910 u119 119) u128 128),Z4085⟩,⟨Z512,(R u98 Z1837 98),Z3463,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3793,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2458 u16 16) u47 47),Z3944,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1500,(R Z3092 u59 59),(R Z4121 u121 121)⟩,⟨(R Z560 u79 79),(R u98 Z1944 98),Z3572,(R Z560 u79 79)⟩,⟨Z940,(R (R Z2221 u111 111) u123 123),Z3858,Z940⟩,⟨(R u96 Z1223 96),(R u98 (R u82 Z2586 82) 98),Z3992,(R u96 Z1223 96)⟩⟩,⟨⟨(R u15 Z317 15),(R u34 (R u1 Z1668 1) 34),(R u62 (R Z3200 u61 61) 62),Z4145⟩,⟨(R u15 Z631 15),(R u39 Z2020 39),Z3639,(R u15 Z631 15)⟩,⟨(R u82 Z1000 82),Z2243,Z3885,(R u82 Z1000 82)⟩,⟨(R u18 Z1293 18),Z2653,Z4023,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1381,(R Z2776 u53 53),(R Z4052 u93 93)⟩,⟨(R u65 Z440 65),(R u39 Z1764 39),Z3339,(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2094,Z3758,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u82 Z1114 82),Z2330,Z3927,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1426 96),(R (R Z2935 u59 59) u61 61),Z4092⟩,⟨(R u15 Z519 15),(R u39 Z1854 39),Z3488,(R u15 Z519 15)⟩,⟨(R u82 Z907 82),Z2166,Z3828,(R u82 Z907 82)⟩,⟨Z1186,(R u80 Z2479 80),(R Z3951 u109 109),Z1186⟩⟩,⟨⟨Z247,(R u62 Z1519 62),Z3111,(R Z4126 u109 109)⟩,⟨Z575,(R u39 Z1962 39),Z3578,Z575⟩,⟨Z952,Z2227,Z3868,Z952⟩,⟨(R u96 Z1228 96),(R (R Z2616 u55 55) u59 59),(R Z3998 u109 109),(R u96 Z1228 96)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 (R u65 Z1694 65) 98),(R u63 (R u62 Z3265 62) 63),Z4150⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z2051,Z3684,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z1025,Z2254,Z3900,Z1025⟩,⟨(R u18 Z1303 18),Z2678,Z4027,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1393 u95 95) u123 123),(R Z2880 u55 55),(R Z4057 u93 93)⟩,⟨(R u65 Z449 65),(R Z1794 u103 103),Z3395,(R u65 Z449 65)⟩,⟨(R u80 (R Z825 u79 79) 80),Z2117,Z3764,(R u80 (R Z825 u79 79) 80)⟩,⟨Z1135,(R u62 Z2335 62),Z3932,Z1135⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1438 96),Z2969,(R Z4098 u121 121)⟩,⟨(R u15 Z529 15),(R u34 Z1906 34),Z3500,(R u15 Z529 15)⟩,⟨(R u82 Z914 82),(R (R Z2191 u47 47) u59 59),Z3832,(R u82 Z914 82)⟩,⟨Z1198,(R Z2513 u53 53),Z3957,Z1198⟩⟩,⟨⟨Z276,(R (R Z1551 u93 93) u126 126),(R (R Z3118 u123 123) u128 128),(R Z4131 u109 109)⟩,⟨(R Z590 u16 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3591,(R Z590 u16 16)⟩,⟨Z964,Z2232,Z3876,Z964⟩,⟨Z1247,Z2624,Z4006,Z1247⟩⟩,⟨⟨Z366,(R u98 Z1731 98),(R u63 Z3270 63),(R Z4162 u121 121)⟩,⟨(R Z694 u16 16),Z2057,Z3716,(R Z694 u16 16)⟩,⟨(R u117 Z1053 117),Z2261,Z3909,(R u117 Z1053 117)⟩,⟨(R u82 Z1323 82),Z2691,Z4032,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1404,Z2904,(R (R Z4062 u93 93) u121 121)⟩,⟨Z471,(R u34 Z1810 34),Z3456,Z471⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2126 34),Z3786,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u62 Z2345 62),(R Z3937 u121 121),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1469 u31 31) u61 61),Z3007,Z4116⟩,⟨Z548,(R u98 Z1932 98),Z3540,Z548⟩,⟨Z924,Z2200,Z3841,Z924⟩,⟨(R u96 Z1213 96),(R u34 (R u18 Z2560 18) 34),Z3982,(R u96 Z1213 96)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u96 (R u80 Z1649 80) 96),(R u62 Z3189 62),Z4137⟩,⟨(R u15 Z621 15),(R u39 Z2015 39),Z3613,(R u15 Z621 15)⟩,⟨(R u18 Z981 18),Z2239,Z3881,(R u18 Z981 18)⟩,⟨Z1264,(R (R Z2645 u119 119) u123 123),Z4014,Z1264⟩⟩,⟨⟨Z386,(R u98 Z1739 98),Z3319,Z386⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2064,Z3722,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u18 Z1081 18),Z2269,Z3916,(R u18 Z1081 18)⟩,⟨Z1337,(R u125 (R u117 Z2731 117) 125),(R Z4040 u109 109),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1366 u31 31) u59 59),Z2753,(R Z4047 u121 121)⟩,⟨(R u1 Z423 1),(R u39 Z1751 39),Z3333,(R u1 Z423 1)⟩,⟨(R u80 Z814 80),Z2083,Z3739,(R u80 Z814 80)⟩,⟨(R u82 Z1107 82),(R (R Z2300 u47 47) u61 61),Z3923,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1423,Z2922,Z4086⟩,⟨(R u15 Z513 15),(R u98 Z1838 98),Z3464,(R u15 Z513 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3816,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2459 u16 16) u47 47),(R Z3945 u93 93),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u62 Z1507 62),(R Z3093 u59 59),Z4122⟩,⟨Z565,(R u98 Z1948 98),Z3574,Z565⟩,⟨Z941,(R (R Z2222 u111 111) u123 123),Z3860,Z941⟩,⟨Z1224,(R u98 (R u82 Z2587 82) 98),Z3995,Z1224⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u34 (R u1 Z1669 1) 34),(R u62 (R Z3201 u61 61) 62),Z4146⟩,⟨(R u15 Z632 15),(R u39 Z2021 39),Z3641,(R u15 Z632 15)⟩,⟨(R u82 Z1007 82),Z2244,Z3886,(R u82 Z1007 82)⟩,⟨(R u18 Z1296 18),Z2664,(R Z4024 u109 109),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1389 u95 95) u123 123),(R u117 Z2782 117),(R Z4054 u93 93)⟩,⟨(R u65 Z441 65),(R u39 Z1765 39),Z3341,(R u65 Z441 65)⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z2112 u109 109),Z3759,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u82 Z1120 82),Z2331,Z3929,(R u82 Z1120 82)⟩⟩,⟨⟨Z146,(R u96 Z1427 96),(R (R Z2938 u59 59) u61 61),Z4095⟩,⟨Z522,(R u39 Z1867 39),Z3489,Z522⟩,⟨(R u82 Z909 82),Z2170,Z3829,(R u82 Z909 82)⟩,⟨Z1188,(R (R Z2482 u111 111) u128 128),Z3952,Z1188⟩⟩,⟨⟨Z249,(R u62 Z1520 62),Z3112,(R Z4127 u109 109)⟩,⟨Z581,(R u39 Z1971 39),Z3579,Z581⟩,⟨Z960,Z2228,Z3873,Z960⟩,⟨Z1231,(R (R Z2619 u55 55) u59 59),Z3999,Z1231⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 (R u65 Z1695 65) 98),(R u63 (R u62 Z3266 62) 63),Z4154⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z2053,Z3686,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z1037,Z2255,(R Z3902 u93 93),Z1037⟩,⟨(R u82 Z1316 82),Z2679,Z4028,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1394,(R Z2881 u55 55),(R Z4058 u93 93)⟩,⟨(R u65 Z452 65),(R Z1795 u103 103),Z3399,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3765,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u62 Z2339 62),Z3933,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1439 96),(R u62 Z2977 62),Z4100⟩,⟨(R u15 Z530 15),(R u34 Z1916 34),Z3521,(R u15 Z530 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2193 u47 47) u59 59),Z3835,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1201,(R Z2538 u121 121),(R Z3958 u121 121),Z1201⟩⟩,⟨⟨Z300,(R u96 Z1643 96),(R (R Z3119 u123 123) u128 128),Z4133⟩,⟨(R u80 Z598 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3593,(R u80 Z598 80)⟩,⟨Z966,Z2233,Z3877,Z966⟩,⟨Z1248,Z2630,Z4009,Z1248⟩⟩,⟨⟨(R Z374 u16 16),(R u98 Z1735 98),(R u63 Z3272 63),Z4163⟩,⟨(R Z695 u16 16),(R Z2059 u103 103),Z3718,(R Z695 u16 16)⟩,⟨(R u117 Z1059 117),Z2265,Z3912,(R u117 Z1059 117)⟩,⟨(R u82 Z1325 82),Z2696,(R Z4034 u93 93),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z113,Z1410,(R (R Z2906 u119 119) u128 128),(R Z4063 u93 93)⟩,⟨Z472,(R u98 Z1827 98),Z3458,Z472⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3787,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),(R u62 Z2348 62),Z3938,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1470 u31 31) u61 61),(R (R Z3013 u121 121) u126 126),Z4117⟩,⟨Z554,(R u98 Z1936 98),Z3542,Z554⟩,⟨Z934,Z2205,Z3848,Z934⟩,⟨(R u96 Z1216 96),(R u34 (R u18 Z2561 18) 34),Z3983,(R u96 Z1216 96)⟩⟩,⟨⟨(R u39 Z310 39),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u62 Z3193 62),(R Z4138 u121 121)⟩,⟨(R u15 Z622 15),(R u39 Z2016 39),Z3620,(R u15 Z622 15)⟩,⟨(R u18 Z985 18),Z2240,Z3882,(R u18 Z985 18)⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2646 u119 119) u123 123),(R Z4018 u93 93),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1740 98),Z3321,(R u80 Z388 80)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2065,Z3724,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1082 18),Z2271,Z3918,(R u18 Z1082 18)⟩,⟨Z1341,(R u125 (R u117 Z2735 117) 125),Z4041,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
