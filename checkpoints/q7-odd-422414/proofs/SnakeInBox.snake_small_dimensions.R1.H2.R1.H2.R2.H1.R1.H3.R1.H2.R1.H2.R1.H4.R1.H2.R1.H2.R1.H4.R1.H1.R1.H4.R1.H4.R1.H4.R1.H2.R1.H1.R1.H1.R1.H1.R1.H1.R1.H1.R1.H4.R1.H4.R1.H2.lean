import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 1548473) (lf 136355549880520) (lf 131951059927056)) (node (lf 79724123619464) (lf 106115557187741) (lf 16712114419) (lf 12214362166)) (node (lf 102814874558603) (lf 7315497035) (lf 3522847) (lf 15704342629)) (node (lf 58827831861259) (lf 1117012018828214424) (lf 3539291) (lf 58827831861259))) (node (node (lf 11208351879) (lf 101167352037526) (lf 62129722712109) (lf 131951596797976)) (node (lf 14161436819) (lf 106115490054320) (lf 13872528070709319761976) (lf 12483076154)) (node (lf 990895282651824268) (lf 7583948877) (lf 3162419) (lf 136355683172466)) (node (lf 1360113478899417126) (lf 16980353181) (lf 3260777) (lf 1360113478899417126))) (node (node (lf 10403029131) (lf 106115288719513) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 100615582834823) (lf 56630687948871) (lf 139104664527069) (lf 136352327729216)) (node (lf 811043) (lf 7852433491) (lf 3522875) (lf 811043)) (node (lf 62125695688721) (lf 860261) (lf 3506547) (lf 62125695688721))) (node (node (lf 5301739535) (lf 846779546229620890) (lf 134706483585203) (lf 100067235512366)) (node (lf 972878684850667656) (lf 15638143177) (lf 3187075) (lf 737366)) (node (lf 126456052433063) (lf 1540279456911376406) (lf 3490127) (lf 126456052433063)) (node (lf 11289920813158002606098) (lf 127008761233574) (lf 3383707) (lf 11289920813158002606098)))) (node (node (node (lf 1204363) (lf 2007229) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 1204243) (lf 139100906021021) (lf 139104933028053) (lf 12214640694)) (node (lf 102264984453258) (lf 14832738507) (lf 3260709) (lf 128658296356966)) (node (lf 129204361715851) (lf 1558296054712582170) (lf 3318163) (lf 129204361715851))) (node (node (lf 13356032135) (lf 35737953558553) (lf 110016824881924623227781164) (lf 10469269532)) (node (lf 10537345173) (lf 581699) (lf 136905574121688) (lf 133053390143546)) (node (lf 1812127759) (lf 1513271052548505616) (lf 3408183) (lf 1812127759)) (node (lf 97318524510375) (lf 1810649) (lf 3441003) (lf 97318524510375))) (node (node (lf 11476787339) (lf 16711688377) (lf 16175169712) (lf 11677319203)) (node (lf 100065692762246) (lf 15436677319) (lf 139104597410012) (lf 737347)) (node (lf 56628540153895) (lf 14564368595) (lf 3440961) (lf 56628540153895)) (node (lf 106114751783057) (lf 57731273482311) (lf 3252619) (lf 106114751783057))) (node (node (lf 3154239495) (lf 102816283967642) (lf 134156727763122) (lf 11677581358)) (node (lf 6107144219) (lf 1663051) (lf 3350935) (lf 16107044950)) (node (lf 3825541159) (lf 48934106603545) (lf 3359063) (lf 3825541159)) (node (lf 16308953267) (lf 66527500754985) (lf 3506559) (lf 16308953267)))) (node (node (node (lf 4764852231) (lf 31339772796951) (lf 130307900137643) (lf 102264782405656)) (node (lf 5570453523) (lf 16980091037) (lf 2039929) (lf 133053121708086)) (node (lf 121506572230797) (lf 14832738445) (lf 3326247) (lf 138553901154406)) (node (lf 128655344099466) (lf 68725718605901) (lf 3309923) (lf 128655344099466))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 139104396091597) (lf 105563585773596)) (node (lf 47830433718279) (lf 11953940565911115726914) (lf 2072701) (lf 12885540928)) (node (lf 532509) (lf 63228026200147) (lf 3522871) (lf 532509)) (node (lf 96768768688270) (lf 106993846205060452603936802) (lf 3285391) (lf 96768768688270))) (node (node (lf 13624500363) (lf 33539064487979) (lf 64329148424243) (lf 704547)) (node (lf 5973155865) (lf 598087) (lf 3129472) (lf 737358)) (node (lf 56628540137479) (lf 16443449557) (lf 3178821) (lf 56628540137479)) (node (lf 131954281685166) (lf 1612345848116297766) (lf 3449251) (lf 131954281685166))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 66528306159701) (lf 126455514972206)) (node (lf 6107127827) (lf 50033081278475) (lf 3547567) (lf 827482)) (node (lf 7046897705) (lf 12691900403601361141784) (lf 3490135) (lf 7046897705)) (node (lf 102816619585683) (lf 108807751488355205353373736) (lf 95667175669776) (lf 102816619585683)))) (node (node (node (lf 79187223900077411688054791) (lf 1396146674501730326) (lf 129207784521898) (lf 10201284632)) (node (lf 12013723795) (lf 4362575921) (lf 66527500640313) (lf 12482797626)) (node (lf 990878240020267148) (lf 5302214671) (lf 3440943) (lf 138554169589866)) (node (lf 1433647) (lf 16980353237) (lf 3457383) (lf 1433647))) (node (node (lf 5033287691) (lf 11511056563710617518104) (lf 1974385) (lf 10469720092)) (node (lf 3691175943) (lf 14228750536) (lf 14020102025498824900700) (lf 126456722931776)) (node (lf 4362280977) (lf 102158438002440724053245970) (lf 3391803) (lf 4362280977)) (node (lf 35737416622125) (lf 15705358563) (lf 3482023) (lf 35737416622125))) (node (node (lf 112160656171146) (lf 1414163272303001626) (lf 1666395641519685682) (lf 16107044899)) (node (lf 119309428007049) (lf 860233) (lf 8658034801) (lf 16107044942)) (node (lf 127005875364007) (lf 48934106587159) (lf 3162439) (lf 127005875364007)) (node (lf 63225878470707) (lf 128108608413863) (lf 3391869) (lf 63225878470707))) (node (node (lf 1187857) (lf 68723839311901) (lf 13724936101522781798484) (lf 136351119769646)) (node (lf 50031738707987) (lf 13691871370) (lf 3408159) (lf 16241279066)) (node (lf 58827831877675) (lf 16711885001) (lf 3391835) (lf 58827831877675)) (node (lf 1515699) (lf 136905372803273) (lf 9664315408) (lf 1515699))))) (node (node (node (node (lf 9518817198302440800262) (lf 1515669) (lf 1925227) (lf 133050571571216)) (node (lf 96766755192972) (lf 139101174472891) (lf 139104664576213) (lf 12214452278)) (node (lf 85772310036618) (lf 761933) (lf 3178789) (lf 16107044965)) (node (lf 90068884478223274941366282) (lf 50033349713947) (lf 3178845) (lf 90068884478223274941366282))) (node (node (lf 13355835527) (lf 100617260679318) (lf 68726792478765) (lf 133051108442136)) (node (lf 7748434236364146507923) (lf 12953551032) (lf 136905641238745) (lf 126456320278586)) (node (lf 221207) (lf 7583948873) (lf 3277107) (lf 138554706460786)) (node (lf 1360113478899417102) (lf 139103053717661) (lf 3309929) (lf 1360113478899417102))) (node (node (lf 11476770955) (lf 136902151184567) (lf 132507057856689) (lf 133051376877596)) (node (lf 83573018345606) (lf 47834057990151) (lf 139104664527037) (lf 138551351017536)) (node (lf 1315106069726691362) (lf 6241853525) (lf 3326269) (lf 1315106069726691362)) (node (lf 62126769446957) (lf 893029) (lf 3178869) (lf 62126769446957))) (node (node (lf 43433863553039) (lf 103366643826858) (lf 133605898215603) (lf 102266258800686)) (node (lf 972878684850651272) (lf 14564270217) (lf 3227907) (lf 827478)) (node (lf 126455515504774) (lf 1540278906820018198) (lf 3178833) (lf 126455515504774)) (node (lf 11289920815357025861650) (lf 1908841) (lf 3408255) (lf 11289920815357025861650)))) (node (node (node (lf 9799024774) (lf 2007189) (lf 1630362445917274154) (lf 10200834072)) (node (lf 1812127763) (lf 12953559197) (lf 16980582645) (lf 126456051843126)) (node (lf 1286173) (lf 15906480331) (lf 3309861) (lf 131956831289446)) (node (lf 129205167022219) (lf 1558295504352788506) (lf 3514795) (lf 129205167022219))) (node (node (lf 7305658333200028598407) (lf 66524816023607) (lf 139104396091627) (lf 95667980976156)) (node (lf 1237015) (lf 614467) (lf 136905574121656) (lf 136351925076026)) (node (lf 157231907782670) (lf 1728595) (lf 3424567) (lf 157231907782670)) (node (lf 97318524510351) (lf 1802456) (lf 3457387) (lf 97318524510351))) (node (node (lf 13624270987) (lf 16711622809) (lf 16175136944) (lf 12214255651)) (node (lf 1253401) (lf 13423403142) (lf 139104597409980) (lf 16241279043)) (node (lf 30239724199943) (lf 14832804051) (lf 3473729) (lf 30239724199943)) (node (lf 132504104607919) (lf 57731273482279) (lf 3375481) (lf 132504104607919))) (node (node (lf 5301723143) (lf 1548349) (lf 133605831098546) (lf 11677646894)) (node (lf 32437539397643) (lf 50033081294923) (lf 3449251) (lf 16241279062)) (node (lf 7046766631) (lf 66526426882121) (lf 3408215) (lf 7046766631)) (node (lf 12550824083) (lf 66528037642313) (lf 3539327) (lf 12550824083)))) (node (node (node (lf 2617434119) (lf 30239992635415) (lf 129758144512202) (lf 105563317338136)) (node (lf 10134659219) (lf 1581121) (lf 66528306077785) (lf 136351656640566)) (node (lf 121506572181645) (lf 15906480269) (lf 3244331) (lf 131957099724906)) (node (lf 3288703019) (lf 68725718605853) (lf 3342691) (lf 3288703019))) (node (node (lf 109960827576454) (lf 66524816023593) (lf 131957302051020) (lf 10469531676)) (node (lf 47832447000599) (lf 1679561) (lf 68727329366077) (lf 12885606464)) (node (lf 204817) (lf 63228026216531) (lf 3178809) (lf 204817)) (node (lf 96768768655502) (lf 106994141352965631956762658) (lf 3375473) (lf 96768768655502))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 63228563054643) (lf 737315)) (node (lf 119307280507017) (lf 5973286983) (lf 8658067577) (lf 827470)) (node (lf 88858040197222780681601030) (lf 16443482325) (lf 3227973) (lf 88858040197222780681601030)) (node (lf 131954281685136) (lf 1612345848116068390) (lf 3187075) (lf 131954281685136))) (node (node (lf 95667176464522) (lf 68723570860077) (lf 68727329415253) (lf 128654538260526)) (node (lf 3959644171) (lf 58829979607051) (lf 3383707) (lf 15435874394)) (node (lf 1400875) (lf 16711885013) (lf 3539287) (lf 1400875)) (node (lf 133603213631667) (lf 136905372803303) (lf 100065222246416) (lf 133603213631667)))) (node (node (node (lf 10134560903) (lf 1396146124410372118) (lf 1941613) (lf 10201374744)) (node (lf 14161207443) (lf 4362543153) (lf 13872528070710125199448) (lf 12482887738)) (node (lf 990895282651873428) (lf 5302181903) (lf 3457327) (lf 133057014022256)) (node (lf 26941189349415) (lf 14832803997) (lf 3506535) (lf 26941189349415))) (node (node (lf 2885902347) (lf 12953526455) (lf 7584194665) (lf 10469810204)) (node (lf 5838659591) (lf 1630279) (lf 14020102025498824900668) (lf 128655746220096)) (node (lf 319523) (lf 14228807826) (lf 3440955) (lf 319523)) (node (lf 35737416622121) (lf 16242229475) (lf 3359091) (lf 35737416622121))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 1666395090623021106) (lf 16241279011)) (node (lf 828746454143238280) (lf 7047159881) (lf 8658034753) (lf 16241279054)) (node (lf 127005338427527) (lf 47834326425623) (lf 3162443) (lf 127005338427527)) (node (lf 63225610002451) (lf 127558852821190) (lf 3416479) (lf 63225610002451))) (node (node (lf 79724190736521) (lf 68723570745373) (lf 13724936103172250566740) (lf 138550143057966)) (node (lf 50031738707979) (lf 1679437) (lf 3440927) (lf 16643981402)) (node (lf 32438747488267) (lf 14564270233) (lf 3440987) (lf 32438747488267)) (node (lf 1548467) (lf 136355549880550) (lf 9664380944) (lf 1548467))))) (node (node (node (node (lf 1138823) (lf 2007225) (lf 59930565173323) (lf 136349106503696)) (node (lf 96766755192968) (lf 12685107357) (lf 16980549875) (lf 12214517814)) (node (lf 102265051635858) (lf 893005) (lf 3195173) (lf 16241279077)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3244381) (lf 102816082649227))) (node (node (lf 11208417415) (lf 1515577) (lf 68727060930637) (lf 136349643374616)) (node (lf 86321931657363) (lf 12953551024) (lf 136905641107641) (lf 128655343566906)) (node (lf 221199) (lf 7583948817) (lf 3309875) (lf 138555109113976)) (node (lf 1360113478899384334) (lf 139103053652125) (lf 3359083) (lf 1360113478899384334))) (node (node (lf 13624254603) (lf 136901614297241) (lf 16175169768) (lf 136349911810076)) (node (lf 100065759912082) (lf 56630687883271) (lf 139104664395965) (lf 639043)) (node (lf 1368103) (lf 7852466261) (lf 3350935) (lf 1368103)) (node (lf 62126769446953) (lf 958565) (lf 3309941) (lf 62126769446953))) (node (node (lf 3154239499) (lf 103366643826842) (lf 134156727894226) (lf 105564793733166)) (node (lf 1269787) (lf 15638012041) (lf 3293443) (lf 15435874390)) (node (lf 126456052375686) (lf 1777753) (lf 3244369) (lf 126456052375686)) (node (lf 12550856883) (lf 66528037642343) (lf 3441023) (lf 12550856883)))) (node (node (node (lf 1105927) (lf 1499191) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 3422773267) (lf 16980123837) (lf 16712114389) (lf 128655075131446)) (node (lf 86322065875085) (lf 13758980237) (lf 3326245) (lf 133056342933606)) (node (lf 102266259726474) (lf 1810525) (lf 3162467) (lf 102266259726474))) (node (node (lf 13745036271623) (lf 31339772715033) (lf 132507057873101) (lf 100066027552796)) (node (lf 3691192343) (lf 680003) (lf 136905573990584) (lf 138550948364346)) (node (lf 237593) (lf 50033618231379) (lf 3473719) (lf 237593)) (node (lf 97318524477583) (lf 1859683) (lf 3539307) (lf 97318524477583))) (node (node (lf 11476885643) (lf 136902151184537) (lf 1990771) (lf 12885426211)) (node (lf 3825410071) (lf 15436669062) (lf 139104597278908) (lf 16643981379)) (node (lf 56628540203047) (lf 16443416787) (lf 3522881) (lf 56628540203047)) (node (lf 132503030849681) (lf 56631493189671) (lf 3408249) (lf 132503030849681))) (node (node (lf 5301985295) (lf 35738222026797) (lf 2007157) (lf 11677679662)) (node (lf 50031738724379) (lf 58829979623499) (lf 3482023) (lf 16643981398)) (node (lf 3825606697) (lf 48934106505241) (lf 3424599) (lf 3825606697)) (node (lf 16308986035) (lf 66528037642281) (lf 83572547584016) (lf 16308986035)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 129758144512170) (lf 10201186328)) (node (lf 14161191059) (lf 35738222010417) (lf 66528306077753) (lf 138550679928886)) (node (lf 121508719730829) (lf 1062970472097464460) (lf 3359023) (lf 133056611369066)) (node (lf 4094042157) (lf 12839352759550854397980) (lf 3359079) (lf 4094042157))) (node (node (lf 109961364504713) (lf 66524816023577) (lf 138554371817676) (lf 10469621788)) (node (lf 3691175955) (lf 1745097) (lf 68727329235005) (lf 12885639232)) (node (lf 532505) (lf 50033618214931) (lf 3211577) (lf 532505)) (node (lf 96218677297294) (lf 106994141370980030466244642) (lf 3408241) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 32439015923739) (lf 1666395641519816786) (lf 15435874339)) (node (lf 119307280490633) (lf 7047028807) (lf 8658067569) (lf 15435874382)) (node (lf 88859811120682653817520134) (lf 14832803989) (lf 3293509) (lf 88859811120682653817520134)) (node (lf 1466419) (lf 1612345298024710182) (lf 3219847) (lf 1466419))) (node (node (lf 95667176464518) (lf 68723570860061) (lf 68727597867093) (lf 131953073193006)) (node (lf 6107127819) (lf 99740291179273090748661770) (lf 3522823) (lf 15704342618)) (node (lf 32438747504683) (lf 14564368537) (lf 3178841) (lf 32438747504683)) (node (lf 133602945163411) (lf 132506789404873) (lf 102264245534736) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 68727060930667) (lf 126454038577176)) (node (lf 12013756563) (lf 8657575993) (lf 13872528070710125199416) (lf 12482953274)) (node (lf 990895282651873420) (lf 43435743043599) (lf 3506479) (lf 136355548954736)) (node (lf 26941189316623) (lf 16980353229) (lf 3539303) (lf 26941189316623))) (node (node (lf 5033385995) (lf 12416639129) (lf 62129722695729) (lf 126454307012636)) (node (lf 5838921751) (lf 47834058006599) (lf 14020102025498824769596) (lf 131954281152576)) (node (lf 352291) (lf 1744981) (lf 3473723) (lf 352291)) (node (lf 35737416622097) (lf 16242262243) (lf 3391859) (lf 35737416622097))) (node (node (lf 25839664226311) (lf 1414162721943142426) (lf 134706483716307) (lf 16643981347)) (node (lf 972861642219094152) (lf 14564270279) (lf 8657969217) (lf 16643981390)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3440975) (lf 127005875298439)) (node (lf 63225878437907) (lf 127558852821158) (lf 3539325) (lf 63225878437907))) (node (node (lf 97316511015053) (lf 11658630518499585654812) (lf 139104933028083) (lf 102266795671606)) (node (lf 85232590957988797898440714) (lf 630859) (lf 3473695) (lf 16912449626)) (node (lf 58827831894059) (lf 16711884953) (lf 3473755) (lf 58827831894059)) (node (lf 1466517) (lf 131957033582792) (lf 9664413712) (lf 1466517))))) (node (node (node (node (lf 1204359) (lf 1548437) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 96766755176584) (lf 16980091067) (lf 16443662549) (lf 12214550582)) (node (lf 102265051635850) (lf 7315628109) (lf 3227941) (lf 16643981413)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3342685) (lf 129205167055019))) (node (node (lf 13355901063) (lf 35737953558569) (lf 68727060930605) (lf 138548666662936)) (node (lf 10268876947) (lf 12953518256) (lf 136904835801273) (lf 131953878499386)) (node (lf 188431) (lf 1513252360850833424) (lf 3359031) (lf 188431)) (node (lf 1360112928808026126) (lf 1135028616360984732) (lf 3391851) (lf 1360112928808026126))) (node (node (lf 10403045515) (lf 12953526425) (lf 132506990739632) (lf 138548935098396)) (node (lf 100065759912070) (lf 98531217785703672605851654) (lf 139104127525053) (lf 704579)) (node (lf 30239724216359) (lf 7852499029) (lf 3375425) (lf 30239724216359)) (node (lf 62126769446929) (lf 1892455) (lf 3342709) (lf 62126769446929))) (node (node (lf 5301723147) (lf 103366643761306) (lf 134156727894194) (lf 11677491246)) (node (lf 3959660571) (lf 1044953874296258696) (lf 3326211) (lf 15704342614)) (node (lf 3288670247) (lf 66526426882133) (lf 3162451) (lf 3288670247)) (node (lf 12282388627) (lf 66527500755017) (lf 3473791) (lf 12282388627)))) (node (node (node (lf 1543626759) (lf 31339772796967) (lf 130307900334251) (lf 100065759117336)) (node (lf 5570256915) (lf 139101174472861) (lf 16980549845) (lf 131953610063926)) (node (lf 121506572230805) (lf 15906611405) (lf 3211559) (lf 136354877866086)) (node (lf 128654538793098) (lf 68725718605909) (lf 3260771) (lf 128654538793098))) (node (node (lf 84122371432583) (lf 66524279136297) (lf 139104127639757) (lf 102265050841116)) (node (lf 5838675991) (lf 811075) (lf 136904768684216) (lf 12885450816)) (node (lf 237585) (lf 63227757764691) (lf 3506487) (lf 237585)) (node (lf 96768768688294) (lf 63229100089443) (lf 3342701) (lf 96768768688294))) (node (node (lf 13624369291) (lf 1531963) (lf 64329148555315) (lf 639011)) (node (lf 5972893719) (lf 1646665) (lf 139104060407996) (lf 704590)) (node (lf 56628003266567) (lf 14832836821) (lf 3547567) (lf 56628003266567)) (node (lf 132504104607889) (lf 1612345848116297798) (lf 3424633) (lf 132504104607889))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 68727597867123) (lf 11677769774)) (node (lf 3959644179) (lf 58829979639883) (lf 3514795) (lf 16912449622)) (node (lf 7046832169) (lf 66526426882073) (lf 3473751) (lf 7046832169)) (node (lf 16308920467) (lf 108807456308923179341512744) (lf 85771570872336) (lf 16308920467)))) (node (node (node (lf 4765048839) (lf 1396146674501828630) (lf 129758144315562) (lf 10201251864)) (node (lf 10403111059) (lf 4362575929) (lf 66528305946681) (lf 105565599039546)) (node (lf 846763051944411276) (lf 5302214727) (lf 3408175) (lf 136355146301546)) (node (lf 7315365933) (lf 12839492372788570325020) (lf 3424615) (lf 7315365933))) (node (node (lf 1138699) (lf 66524279021593) (lf 138554573168844) (lf 10469687324)) (node (lf 5838659603) (lf 1745101) (lf 68726792364093) (lf 12885729344)) (node (lf 532497) (lf 63227757748243) (lf 3359035) (lf 532497)) (node (lf 1450033) (lf 133606435250403) (lf 3457393) (lf 1450033))) (node (node (lf 112159850864778) (lf 1414163272303001642) (lf 1666395641519816754) (lf 15704342563)) (node (lf 119309428007061) (lf 729161) (lf 8658067521) (lf 15704342606)) (node (lf 100617059360903) (lf 16443416725) (lf 3342661) (lf 100617059360903)) (node (lf 32439284424723) (lf 128108608643239) (lf 3375485) (lf 32439284424723))) (node (node (lf 95667109314694) (lf 68723839311917) (lf 13724918087124272316500) (lf 133052584837166)) (node (lf 6107389979) (lf 129206375243915) (lf 3244315) (lf 16107044954)) (node (lf 58827026571307) (lf 136903762026649) (lf 3359067) (lf 58827026571307)) (node (lf 133603213598867) (lf 136904835915977) (lf 105562780467216) (lf 133603213598867)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 62129722712141) (lf 128653061865496)) (node (lf 14161240211) (lf 11806492703664571351088) (lf 13872528070710125068344) (lf 12482986042)) (node (lf 8117414155484147122316) (lf 1504245711217672206) (lf 3522863) (lf 138554572243056)) (node (lf 25841409253391) (lf 14832738461) (lf 3178857) (lf 25841409253391))) (node (node (lf 9597722763) (lf 16711622839) (lf 7584194609) (lf 128653330300956)) (node (lf 100615582834835) (lf 56630687899719) (lf 14020102025498287898684) (lf 133053792796736)) (node (lf 417827) (lf 6241820755) (lf 3506491) (lf 417827)) (node (lf 62126769446959) (lf 827491) (lf 3424627) (lf 62126769446959))) (node (node (lf 3154255887) (lf 103916399648939) (lf 134706483716275) (lf 16912449571)) (node (lf 972878684850667668) (lf 15638012103) (lf 3162371) (lf 16912449614)) (node (lf 100067236438150) (lf 1540279456911474710) (lf 3457359) (lf 100067236438150)) (node (lf 11289668611578869858322) (lf 127558852591782) (lf 3359103) (lf 11289668611578869858322))) (node (node (lf 97316510998665) (lf 12953559227) (lf 136905641320661) (lf 105565330604086)) (node (lf 102814874558611) (lf 6241755211) (lf 3490079) (lf 15435874405)) (node (lf 58827026554891) (lf 136903761928345) (lf 3490139) (lf 58827026554891)) (node (lf 2007219) (lf 136355080093896) (lf 126453501706256) (lf 2007219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060e081c70cc9 0x7042f881bf0bed 0x71e2f085948383 0x165c2cac5d10a31) (w 0x1ca62f085468e4f 0x9922a6c4f10a99 0x17442e7472b81ca 0xf6a396c5490b9f)) (q (w 0x178428a472f876e 0x1cce1f2849a8e63 0x1cd627985df09a1 0x14da39bc5e10bbd) (w 0x162428545378bc2 0x1ce615881430aaa 0xf5439dc4ed0b31 0x1cde39b85ca8e7b))) (q (q (w 0x1d06399873f89a2 0x140228ac7290a29 0x61c0da472989e2 0x1d160a681a08e87) (w 0x1d1e06081570441 0x13423a4c1f304c5 0x13fc277874b8bd2 0x146c2dc84fc8e9b)) (q (w 0x1d460be81a28e9f 0x2a3a9c15b07bd 0x174c290475583ee 0x7860a181e10a06) (w 0xa7a290c22b0429 0x12c20b475784e2 0x9ac39547598362 0x1d6e21584448e57)))) (q (q (q (w 0x16142a9c5c90aa5 0x1ab22c2c3950562 0x1a5a3aec6c30502 0x1d763ae828f0512) (w 0x157a279c4f30bad 0x162c2b0475f8b72 0x13ae275852a8ec3 0x1d8e07f81010015)) (q (w 0x14e22bbc5e10aed 0x1d9e27c87658bb6 0x13423b4c5770bad 0xe6415c476b8bca) (w 0x13b428d476d873a 0x152e2a581a50edf 0x41608380090209 0x14ba083c5e10a4d))) (q (q (w 0x17442b6452789de 0x15a23b9c4fb0ee3 0x179a3bac5cb0bc2 0x134428d87778b72) (w 0x147a3bcc1a50a37 0x1dc42ae451f89e2 0x1a1411586ec8abb 0x564111477b8d66)) (q (w 0x1dfe2ed85d88efb 0x14723c0c4ef09fd 0x13be27f81a509de 0x14323c1c5510561) (w 0x12b2274c14309d2 0x1204256450d88fa 0x1e1e02682628f0b 0x61c20b478984ca))))) (q (q (q (q (w 0x1e360e582a08f17 0x10523c7c7650a51 0x176c2bc4791876e 0x1b023cac56b0f27) (w 0x1b023cbc4d709a6 0x1b923ccc4d909ba 0x15ba3cdc6e907e6 0x1654295479d8e76)) (q (w 0x165610484ac8a57 0x1e7e31384d50c41 0x1e86151837d0b29 0x5641ef47a38482) (w 0x1e9e0ac81b48f4b 0x1ea6138826f0c8d 0x1eae35a83330d7d 0x1eb631582790cf5))) (q (q (w 0x17a23d7c3e507a5 0x79413145e98b16 0x1ece170844a8f63 0xef22dbc4ed0b6d) (w 0x16923dac04f082e 0xf8c22545a58bc2 0x1ee62e885be8f6f 0x106c22347bb8a76)) (q (w 0x1efe2ed85288f7b 0x1282279c4f30b75 0x80413245bb8b96 0x1dfc2e647c183f2) (w 0x1f0e29581a68b9b 0x140c3e2c5d309bd 0x5fc3e3c1430006 0xf8c24e417782ee)))) (q (q (q (w 0x16f62ed85bc8f93 0xca3e5c41b0889 0x137c001403385c6 0x1dfc2da42e389c2) (w 0x138623684ba89bf 0x145a2dac46f08b1 0x189229cc5390bb6 0x19e23e6c2290456)) (q (w 0x19923e7c6ab02fa 0x2a3e8c6610456 0x5340d347d3812e 0x13c627885408fab) (w 0xf522a0c46f0979 0x13b429647d7829a 0x124025841889db 0x16ee1f285ba8097))) (q (q (w 0x115a3ecc42b0829 0x9ac26647db88da 0x1e3c10a47dd88da 0x1f8621584c88fbf) (w 0x16aa3f1c78f04ad 0x1f9e29e87e58b72 0x1fa626782090991 0x962276c4ed0b31)) (q (w 0x1f9c12d47eb83b2 0x176c2d347e78816 0x16fc2e885a88b4f 0x95a2d4c455080e) (w 0xfd422245bf89e2 0x15442e985668fdb 0x1fbe1f183ce8acf 0x1b7a2adc5d30ab5)))))) (q (q (q (q (q (w 0xa0c26647f188de 0x19d40de86008fe7 0x1fd60cc81bf037b 0x12fa0dec1c10379) (w 0x8c436047f7883a 0x1fee2e885968ff3 0x11b423784a90d81 0x1af419285f68ffb)) (q (w 0x20061ff84448fff 0xae2295c52b0341 0x1efc2bc480386f2 0x201620b86ba8f7f) (w 0x12ba403c34b0571 0x127a404c4a9040a 0x13b410c480b86de 0xff425444ed87a6))) (q (q (w 0x203e3f2840a901b 0xa92408c1630445 0x1542409c2a70402 0x154615880030f8a) (w 0x7e43e2c1fb0545 0x205e0eb87c6902b 0x20661418281074d 0x206e2fe83250ded)) (q (w 0x9a240ec1f30445 0xd4c232481f83e6 0x208e0f9846a9043 0x127a412c1e7043d) (w 0x11bc39bc4d10e6e 0x20a63c985e2904f 0x85a415c4d1070a 0xccc0ec83870f7e)))) (q (q (q (w 0xbac17885508f7f 0x20be1db8464905b 0x10d2418c2010959 0x11b424d4833861e) (w 0x1074203483587c6 0x20e61f9844a906f 0xc9c15885530ac9 0xcd419685508aa7)) (q (w 0xdec1ba82b88acb 0x1ede0db87b69077 0xe22401c3731005 0x111241ec2ef01d2) (w 0x16e42be48339066 0x82413145ab8b56 0x4bc304483f83fe 0x7fc23548418bda))) (q (q (w 0x7a4233484388ca 0xedc2438464908b 0x21260ea8468908f 0x149e10b85270ae1) (w 0xdd406f83550755 0x8140fc84689097 0x85c2368848909b 0x162c2e5852f093e)) (q (w 0xd842b485710bc2 0x2b433582c106de 0x183411888470ce2 0x213442545698cc2) (w 0x212e215867a9093 0x15a400480c91091 0x7e425645698cd2 0x12ac11282169093))))) (q (q (q (q (w 0x14bc2cd83cf07c6 0x19841b085710b16 0x2cc306484d83aa 0x19ac160884d06ee) (w 0x11a41d6884906ca 0x19c4330847f08ca 0x134c4258674909b 0x19e42b4884b89b2)) (q (w 0x15a64238669109a 0x159441683030711 0x1ac1b58335109b 0x213e095836106c6) (w 0x212240fc18b103d 0x214623f84691006 0xf9c1e74853856e 0x16242c883b5105a))) (q (q (w 0x49c001831f09ca 0x215616080bb016e 0x15b42cb855f109e 0x17442dc85010af2) (w 0x17942f3854f0bb6 0x134407b85eb0bc6 0xb0442986790cda 0x199c40f86630cd2)) (q (w 0x100c226866f0c92 0x19c43358037067a 0xa8a427c569108e 0x121c2344857851e) (w 0xd941d5485983e6 0x165c42a836110b7 0x17942b085710ba2 0x1d2c268839b0b16)))) (q (q (q (w 0x19e442c866d020a 0x213c33482c110a6 0x19bc32486670cd6 0xdc19e8403089a) (w 0xde2b488470ce2 0x15a642588510cf1 0x134201bc2b7006e 0x17642ed884f8bc6)) (q (w 0x9ac08f862a90a3 0x47e25c84bb0726 0x17a626885e90ae1 0x103c134485586c2) (w 0x213242cc75508d6 0xd8c033806b06d6 0x15e42b6812b06c2 0x153c2ed85d10a02))) (q (q (w 0x3dc2f585e30bca 0xb0433684d1017a 0x199c42c86630cd2 0x22419e866f0c92) (w 0x19ac33886790016 0x12e41c885648113 0x175c033806b06d6 0x1784095836106c6)) (q (w 0x162c2ef84ff0ae2 0x19b405e874b09a2 0x120c33d86690582 0x39404e846908da) (w 0x199c338866b0112 0x2c20d866f0c92 0x2264298679006e 0x11ac20c87550319))))))) (q (q (q (q (q (q (w 0x140615b856889ff 0x162c1b7857106c1 0x2ac05f874b0c1a 0x28e00581f50146) (w 0xb0405180971021 0xd5c33c866b0cd2 0x19840fa846908fe 0xedc33885010112)) (q (w 0xbe401b800b09fe 0x18aa01bc037056e 0x214425c40898512 0xd5e14082a28147) (w 0x13fe2ec85db0bc5 0x21522abc5570561 0x7a42344569817a 0x162243c4870bb3))) (q (q (w 0xbc04083ab0736 0xc7c02d80610be2 0xdbc19a860d105a 0xd841b1836506d6) (w 0x1d2c2c585610ae2 0x19b42438661017a 0x19e4334866b0582 0x19bc324866710a6)) (q (w 0x34002833d056e 0x211c2808671006e 0x13443bb8598806f 0x14061f28487879e) (w 0x162c2b845618cea 0x1666035812a8ae3 0x13fc25f47778176 0x13c42f544ff89a2)))) (q (q (q (w 0x2136268825d108f 0x17ac298c54f0a61 0x8c4429c4d1042e 0x3a431548598166) (w 0x217e13a825890bb 0x86a430c225054d 0x2bc1b048638a62 0x13442f285d10ada)) (q (w 0x940b148658c1a 0x15a2433c21d043e 0x3dc426486990b6 0x21a433081f30cc6) (w 0x21ae0ea841902e6 0x20341b2837d10c9 0x21b62f384d090cb 0x117c43285010cf1))) (q (q (w 0x19d426a886b075a 0x81443345018ce2 0x11a4434866110cb 0x19a433582c10a02) (w 0x19d426a830f0616 0x10b4338842f0cf6 0xde33680370572 0xdc280c3b71085)) (q (w 0x200c1a6880c806f 0x1cfc250486b8572 0x21c61f283ce90df 0x20342338679075a) (w 0x47c1ae846d06ca 0x17442eb856d0b2e 0x13442ef85e50bc2 0x19ec04f80a1012a))))) (q (q (q (q (w 0x10bc18783130676 0xdc195841b056e 0x19a4160866d0cea 0xeaa08fc6710cd6) (w 0x47c15c83490696 0x10bc435411f806e 0x212c26a86790cf6 0x47e01b8675023e)) (q (w 0xf8c23383ad090d 0xd72435c4a91092 0x4a41c548738bd2 0x2ec05b882d063e) (w 0x15e42b6855f06c6 0x179c2ed85d10b72 0x13442afc5e30bca 0x21ac33c887306d6))) (q (q (w 0x192433386690582 0xd2419e832b0cde 0xae4335866d069a 0x19c401b811f085a) (w 0x179e12484ac8b73 0x212c26b86790cca 0xae41a4834d0b72 0x47c215842d0cf6)) (q (w 0x26c10f411f806e 0x212e0c684188b73 0x1332422c4811089 0xd241a588319062) (w 0x21ae217847d0572 0x119a439c0bd042d 0xedc05088758902 0xcec15b843690ef)))) (q (q (q (w 0xdc435811f10ee 0xf7401482ca90d7 0xf8c43cc3db10ef 0x21f620083da90f7) (w 0x99243fc0f704b5 0x100443c48818412 0x47c1db886b1107 0x22161f984a890d7)) (q (w 0xf82443c2f91095 0x14165888982be 0xedc0f481ed110e 0x10b415c834d08ce) (w 0x47c1db803710d6 0x47e23e84c8806f 0x882435c0f704b9 0x1db408f4887848a))) (q (q (w 0x1762445c4d50cf6 0x11b425c45d98902 0xf3c1b2843b101a 0x177c2f085d70ad2) (w 0x13442f285d10b2e 0x223e1d683ce911b 0xed4446838d10d1 0xac42aa85890b22)) (q (w 0x15b41b1832d0646 0x2f426885e50ba2 0x1832434c2c10806 0x22461b0888d815e) (w 0xe22449c36506fa 0xba4331889581ee 0xf3a44bc4131046 0x12e444b83ad0876)))))) (q (q (q (q (q (w 0x17842eb86610582 0x178c2ed85790bbe 0x225e2f285d10b2e 0x225c44cc38d0755) (w 0x15b4449880d08da 0x21a426885e50ba2 0x192433386690582 0xae417d844d0cde)) (q (w 0xdc33a888b0cd6 0x47a406c66d0ce2 0xdc406867b073a 0x1554158480d8572) (w 0x225e118886e90d3 0xf3c23683ad08c9 0x17442e585970e66 0x13642ef85e50bc2))) (q (q (w 0x177e26c84d107ca 0x126a2f0c2c1090d 0xed424347338e7e 0xac42aa85890b22) (w 0xb042ef836b06ce 0x19bc32486670cd2 0x136417d8403089a 0x19c433a867907ca)) (q (w 0x121e15c880d0cd6 0x11f423481fb0995 0x9243e284688aab 0x120423245df8902) (w 0x17442cb83cf075a 0x199426b84d10bca 0x111416083e30bbe 0x155433d866b0cd2)))) (q (q (q (w 0x15562438671006e 0x3dc07480890cc5 0xdc2aa88008113 0x159c1584487890e) (w 0x15562c5857e8563 0x17822b3c84709a1 0x200c254866907c6 0x11fc23283ad056e)) (q (w 0x15fe338866b090e 0x162e26b85df0cc9 0x162c33d8399023d 0x15fe24380370afe) (w 0x19c22c5c7410ce9 0x162c33845618ac2 0x104c02882f88b17 0x159c12c45df882a))) (q (q (w 0x19c443886748acf 0x1f161cc84c88bc3 0x2036269867b0906 0x19a42b0c2c10ac1) (w 0x177c1d688010ce2 0x203415b866b0cf2 0xdc243857f0cf2 0x13444148386890f)) (q (w 0x203614082648aff 0xeaa414c76d0991 0x140424348478946 0x226e1f98444890f) (w 0x176c2bc80e9070d 0x19822bcc4d10bc6 0x9410e45db843e 0x136433c45e3843e))))) (q (q (q (q (w 0x118c2ef488b9116 0xf3a44ec487006e 0x15b42cb835d05b6 0x13442af85e50ba2) (w 0x119c1d686690582 0xae419e834d113a 0xcac33786490cce 0x19b4338866b090e)) (q (w 0x6f614981bc867b 0xfba0c1c13d0305 0xf1423c43ef8782 0xbd615582f488f3) (w 0x11ea1f8c3c107e1 0xf1423b447b878a 0x78e09f81e288ef 0x54a0efc13f03bd))) (q (q (w 0xf0c21441538276 0xce615683388853 0xb1a0aac13b02a9 0x5041d942c78552) (w 0xec60a083b08767 0x7821dac1410769 0x4f40bb41e1827e 0x157e155882c82ef)) (q (w 0xa2b2c2ad0ac9 0x139c00144e589ca 0xe271800289cf 0x50a00cc4f50031) (w 0x14140a144e38a06 0x140e283814289eb 0x50a282c5090285 0x17ac26841438a16)))) (q (q (q (w 0x662a7801889a3 0x1562283c5d30b19 0x175427a45098ba6 0xe2e4800289eb) (w 0x163a281c5c90a05 0x16c42d0450b8b62 0x14162d885048a9f 0x21a2272c58909c9)) (q (w 0x151428845598b12 0x150e2a285428a23 0xeca273c54509cd 0xabc1d843b3855e) (w 0xed615783b48763 0xec21d9c3bf0765 0xefc1da43b1877e 0x151626b8756876b))) (q (q (w 0xf3a2b6c04d0f69 0x2cc1b185898f3a 0x183433082c1075a 0x93412186690bbe) (w 0x199425484ad07c6 0xcf426984d70cf2 0x19c433583490656 0xae41a688290cf6)) (q (w 0x178219ec037090e 0xf8c25486791002 0x1fec1ae83cf06ca 0x119c1d6876b0ee2) (w 0x19c4243832b006e 0xdac1b385588b1b 0xd8c094831e8b1f 0x1dc43af85978716)))))))) (q (q (q (q (q (q (q (w 0x213c3b5886d0f26 0x117420982e90b43 0x19b419580370b1a 0xcf415b833b0142) (w 0x19ac33482c1090e 0xeb443a445d8ce2 0xd8c2b7873b079e 0x58c1118661017a)) (q (w 0x19d4400844507c6 0x284160845d1116 0xcec33480070136 0x121c19580370cd6) (w 0xcf619e82b70ce2 0x57c22ec205043d 0x284165846707c2 0xadc19d80070136))) (q (q (w 0x1e44209805105f2 0xdc243833d076e 0x1636076885e867b 0x110425d82950939) (w 0x1cd42db877f0b96 0x58a14ac86d109e 0x1e4c4274163803a 0x1726177882a8b63)) (q (w 0x20a22e8c30f0891 0x136433d86750862 0x28423345d389a6 0xb5c39c45d58676) (w 0x17961dc88428bc3 0xfa439c45eb867a 0x1340c743e787ce 0x20423abc26504c6)))) (q (q (q (w 0x9a23cec0070136 0x2404f87b5831e 0x20ae39a85469023 0x1cae25e872b070d) (w 0x1cd442785d70f26 0x94e129840a905b 0x88242fc4e50a49 0x39c12c4869828a)) (q (w 0x2276057835e90eb 0x163c0a1489f8bd2 0x15762ae831e9143 0x11aa410c34b1041) (w 0xeaa1a6c467069a 0x1684195846506a2 0x228e16082ef1042 0xe341cf883d0c55))) (q (q (w 0xcea452c66d0cd2 0x221c30648a79022 0x2ac05781450cf2 0xd841e9849b0cc2) (w 0x159416b82d90ad2 0xc7c236806700d6 0x1d7c39d857108ca 0x21b43a5832b0b96)) (q (w 0xae417d85a10e6a 0xee4324866f1146 0x19ac33482c105de 0xcf4339866d0ce2) (w 0x19ec2698678910f 0xeaa451c48308fe 0x208445184650692 0x221c19e83b90572))))) (q (q (q (q (w 0xd8c3ca838a910f 0x198433180bd01ee 0xcec050879d1022 0x221c15b85eb0656) (w 0x19a433682ef0582 0xcf433986710cd6 0x1e7621a84448bd7 0x20dc408c7e510d9)) (q (w 0x1f12443c6730cea 0x9dc27448a98866 0x22b623f88849157 0x22be16182bd0aa1) (w 0x18ac458c5b11079 0x20f2459c38d0736 0x22cc1d548b58726 0x19cc33686690572))) (q (q (w 0x12dc1c448b3867a 0x1f1407b82590cf6 0x101c0f9841b0cc6 0x1d943c985a70cc2) (w 0xeb40ea884f10b2 0x1194234860d0cf2 0xd241ba880306a2 0x19a433682ef1166)) (q (w 0xcf433982b90cd6 0x16c62d888a48f8b 0x21ea452c3931161 0x26c19d487b875a) (w 0xeac2d886729163 0x164a2d8c33d0f8a 0x22de1d988b389ce 0x168226fc4df0975)))) (q (q (q (w 0x210c43e832b0576 0xbbc3358887075a 0xeb444348b98ce6 0x224a443c4a710f2) (w 0x1e042b8812b0636 0xdf430680af0e96 0xa8c140866301ee 0x229431582ef110e)) (q (w 0x17ac33488b90ce6 0xc6e33585b1067a 0xc6c443c1350cc9 0x19a445c837d0c1a) (w 0xc6e2d8833d0bd6 0x11a2449c2470545 0xa2c44948b98656 0x17c21c0c3811177))) (q (q (w 0xdf40e7860d0266 0x229431583811072 0x1f1415b85b10cd2 0xcf433985eb0636) (w 0xe060a283de8637 0x128410c82bb07c6 0x19843e880bd0ad2 0x229615e85648fa3)) (q (w 0xeb42068173107d 0x7cc453884308d2 0x127c11981e0914f 0xcac19a846908da) (w 0x96c1c581d502f2 0x198c07b827104b2 0x13ac3e8820d114e 0x1d943c985a70b96)))))) (q (q (q (q (q (w 0x19e442787350ed6 0x19ac339844d0cde 0x4d430647d18cca 0x19943e8837d114f) (w 0xd9433482ef0636 0x1f1415b85eb0b62 0x1ce218dc33d0ce6 0x96c19f817982f2)) (q (w 0xe241c5817107d6 0x22439b849b0cc6 0x133c236826b0506 0x1924333866f1052) (w 0x19e4177839d05f6 0x172c42787930eca 0x1f1418d867b0e6a 0x16c619e86730cd2))) (q (q (w 0x106c20383ad1105 0x17ac1b285b10fa3 0x19a442785a705de 0x16c633a833d0ce6) (w 0x10c441488350889 0xe741d583650b62 0x19ec39a85cb0cf2 0x101a2d8c7c50636)) (q (w 0x15641d681430842 0xf8c1f5833f10f2 0x126c1c4838b0466 0x133c23680890e6e) (w 0x1924333866f1052 0xbbc1ce82fb0bd6 0x213c2d387930cf2 0xc6c33d87350b96)))) (q (q (q (w 0xcf433986690f8a 0xd943e885b10cca 0x213c2d382ef0bd6 0x19d419e86730cd2) (w 0xc6c33d839d0756 0x121441440898f8a 0xc6c33d80890862 0x4b431540898f8a)) (q (w 0x1834443833f851e 0x11f426683ab06fa 0x19ec3e2839d0112 0x107427f40898636) (w 0x87218dc6730cea 0x20ca2d8c4ab07ae 0x22433647c587e6 0x19d445686788113))) (q (q (w 0xe6433d84d509a6 0xdcc45647d1869e 0x134c33a86791053 0x20ec1d5483589aa) (w 0x199419f860d1107 0x22a4414867909b6 0x228c3e884cd067a 0x22415c88350cf6)) (q (w 0x1f1433c47d18bd6 0x222c33d867509a6 0x17ac19e830f0eda 0x19ea19ec0890fa2) (w 0x1f4426985d3090a 0xdf41d545d38112 0x133419f860d0f8b 0x137433d866508fa))))) (q (q (q (q (w 0x19e419e808909aa 0x4cc306433f8ba6 0x73c2f883ab06fa 0x10c433d84d70cca) (w 0x19d41f98839088a 0x17ac2e98679067e 0x22619e80890fa2 0xe1a19ec41b0971)) (q (w 0x1e541af433f8ed2 0xccc1b780af070e 0x1da620d85de8ba7 0x175c22a84b9075a) (w 0xe1c2bd85770f72 0x20a611282a28fa3 0xe3433583330af1 0xae4336839b0c56))) (q (q (w 0x21822bcc0890cee 0xcfc25e4835836e 0x12e219fc27501da 0x1dfc1c28455080a) (w 0x16342288386880b 0x114425e458d897a 0x21860ea84589073 0x20b6427882d0b7a)) (q (w 0xeaa443c87d0ce1 0xd9444f45798af2 0x157a451c60d1117 0x15642d148ad857a) (w 0x115443d849a8b47 0x19ac199888a90f7 0xdd430680890cee 0xec22bcc2b90af2)))) (q (q (q (w 0x1f942b7488b9166 0xb041d7835d080e 0x221a459c33305de 0x19b2443c2bb0582) (w 0xe4c19f45798af2 0x109c2128738867f 0x22f613582a28e73 0x163245fc46d0959)) (q (w 0xf3a2c6c39301da 0x224c33248c18582 0x175c25e826b0f5a 0x174c1c3860d0aee) (w 0x18ac33d80e908de 0x15e41c6839f0eda 0x15de04486770666 0x1eb60748393070d))) (q (q (w 0x19e433585770755 0x230e10484ce8aef 0x9922bbc5770cd9 0x15ea462c0e503aa) (w 0x90415148c78f72 0x232e0db82a49193 0x1dac3dc85cf10f5 0xf8c399458b8b16)) (q (w 0x2336237842d088a 0x173c160887b0ce1 0xbbc3b585a10f72 0xccc2c588cd0ce6) (w 0xd9433485790cd6 0x19e4044867708de 0x1dc4443835c8b17 0x10bc21883bd0ed6))))))) (q (q (q (q (q (q (w 0x19ac19985790112 0xe743f480890cee 0x19a42c5867b0af2 0x15de2bb83650cda) (w 0xce22c5c3090825 0x1ac2a842b18562 0xfbe0b883ee8673 0xe8e1d183a50571)) (q (w 0xe121d2c20b0995 0xba41c2487b8656 0xedc19588878826 0x3dc1c54487890e) (w 0x233e20e84b8919b 0x992468c3e30f95 0x73c15248d383fe 0x121c15985de91ab))) (q (q (w 0x73c2254487876e 0xd84007831e91af 0xedc20948d98586 0x11e623c849a91b7) (w 0x11e246ec48508cd 0x141c1ed85c307c6 0x11e61d686710766 0xfbe24d83ef093d)) (q (w 0x11640ea82110bb5 0xec22e1c2250156 0x73c15345db8b22 0xc1c17f840691bf) (w 0x170e2e1835e91c3 0x236c01b82b3086d 0xf8416f83dc806f 0x11a4262826491c7)))) (q (q (q (w 0x239618485de898b 0x99a473c3b711b6 0x1d6a474c26903f6 0x75410b48eb85c2) (w 0x23be080826691db 0x227c30648f18316 0xd8a44fc36506f6 0x7742af82c10176)) (q (w 0x115422c838b0762 0x213c3b887b90f26 0xe3c2ac85910ed6 0xb3c07b87d10722) (w 0x199c33785770566 0x19ec23784030c92 0x19e4335866d0666 0xbbc46641dd8cee))) (q (q (w 0x1e4c33683330fa3 0x19ac0ee8673109e 0x12720eec6630cee 0x158433848cd887a) (w 0x117622e84668ac3 0xa404d80a102be 0xfd4471872f0676 0x23ce15a83b70a02)) (q (w 0x22461b2837b1121 0xbac17887770ac9 0xe343bbc389070e 0x1dc43c988910756) (w 0x13443b5884f0e52 0x3dc47986710582 0x198c33586490cde 0x774044866d059e))))) (q (q (q (q (w 0x23de195884291eb 0xfd407b83b90716 0xbbc42787930f3a 0xacc33188f50ce6) (w 0x23d633681dd0112 0xdc28082e910f5 0xe14175858e90f7 0x1644421832b06ba)) (q (w 0x158416083ad076a 0x19bc201887b0ce2 0x113433586790cce 0x1dac3b8866d03ba) (w 0x23e647a884f0f26 0xbbc20e82530711 0x19ec47c86730636 0x169c3c9866d0cc6))) (q (q (w 0x94e47a8675109e 0x140417c80090675 0x100c1da8561006e 0xacc226866b0cf2) (w 0x15642c888f5056a 0xe44333866f071e 0xb3c336867b04a6 0x23da01bc1dd0112)) (q (w 0x20dc1c58253875a 0xdc33980f705de 0x19d442787930b4e 0x198c0ee866d11ea) (w 0xe3441640378cf6 0xc6e05d855e83bb 0x15dc44f81dd0755 0x19dc237866d0666)))) (q (q (q (w 0xdc335867b0cf2 0x198e160835c83bb 0xcac0f9886508d1 0x19ac2b4835d0cc2) (w 0xe14078831a8ccf 0x111218dc38706c6 0xf3c1f18493067a 0xc6c1958843075a)) (q (w 0xeac1c6866706ce 0x1fec3c9877f1122 0xb043b5884f0ee2 0x19e4324866f0ce2) (w 0xb3c01b866b0cf6 0xcf633681dd0112 0xcf41fa88f30f39 0x7760ee80890566))) (q (q (w 0x1dc41b285c3104d 0xcf6237876b0f72 0xa7a2e1c72f0ce1 0x11d439c8233038a) (w 0x20da333c4bf097a 0x169c17785c904a6 0x10dc2ef4253909e 0x21ec2b083ad10cb)) (q (w 0x229a44fc2530ce6 0x19942bb83ab06f6 0x11bc199882c914f 0x20b444f8676905b) (w 0x19ec33c88a7071a 0x213c3c980370cd6 0xacc33681dd0cea 0xcf41d5489f8aee)))))) (q (q (q (q (q (w 0xcf6336867b0666 0x19cc1d6855f106d 0x1cbc1ed832d066a 0xb0c057867106be) (w 0xb84448860d0582 0x19bc1b2837b05ba 0x19dc1d582cf0c92 0x19ac33d8679067a)) (q (w 0x213c2d3876b0ee2 0x19b42bb81dd0cea 0xeb43b48440867b 0x21ec338856107ca) (w 0x19dc0db82530ce6 0xe3440c882d054a 0x19ec33c889f067a 0x213c3c980370cd6))) (q (q (w 0x77433a886d0b6e 0x15dc15a82b30cda 0xacc1fa879c806f 0x94e21887e883bb) (w 0xd941bd888d06bd 0xe8442e8386867b 0x155419e83ab071a 0xdc2bb874b0ae2)) (q (w 0x19dc336866b0666 0x2c428881528aef 0xd842c982370462 0xb041da84a107a6) (w 0x1cbc338856107ca 0x15dc22686790806 0x1dac2e787fb0ee2 0x7cc10e40b18cea)))) (q (q (q (w 0x19c4161888e82a7 0x121c2af841307c6 0xcd4174842b0eb6 0xe1c1c48673065a) (w 0xe8431580e9107a 0xb3c324866f071a 0x1446044866d0cd6 0x106c1778479080d)) (q (w 0x1114339832d0582 0xb84475833d1122 0x14441d5836505ba 0x1fec2e787930b4e) (w 0x19e43b5884f0ee2 0x19b4335844d0962 0x144601b85770112 0x3d42b0c0670255))) (q (q (w 0x19cc203841f0aca 0xb0c05884790abe 0xcb419a835b0582 0xb8419e88910c1a) (w 0x19bc1b2837b05ba 0xdc25886790c92 0x15dc04482cf089a 0x173c3b8866d0cd6)) (q (w 0x1e0442785a70ed6 0x2c628886750e96 0xe8431580e90eed 0x1e0405883ab071a) (w 0x19bc427874b0f26 0x22416780370c92 0xde336866b0aee 0xcec06e81fd0989))))) (q (q (q (q (w 0x1400380270206 0xad401882e7059a 0x104c18784368163 0xf6c014815e859b) (w 0x7e4110433d87ba 0x10b422244798446 0xcdc05b8362898b 0xf6c16e88788a23)) (q (w 0xdfc1bb82b88aef 0xce6033833886ef 0x20221bfc3f31011 0xfdc404475b87f2) (w 0x1dde12682a28ed3 0x1332416c24d095d 0x115242ec48b050e 0x1fba43dc76b0f72))) (q (q (w 0x12b2446c2c1075e 0x794132488f847e 0x122c3f04891850a 0x10ac20985df0612) (w 0x155444c8886913f 0x20241f983bb0e96 0xdc3ad8579085a 0x221e33686770666)) (q (w 0x229e15a82b70af1 0xc6a475c30f0755 0x19243378323062e 0x11542398333070a) (w 0xe141748413075a 0x1da42bc88eb0666 0x1dac3dc88990aaa 0x221c33a874b0ae2)))) (q (q (q (w 0x19dc33680370cf6 0x11cc191855e862f 0x106c209431b8972 0xf4c04580130636) (w 0x19c41dd82c106c6 0xe1c1c282e9062e 0x15c42aa87fb1132 0x1cd43a5876b0bae)) (q (w 0x221c404867507c6 0x19ec01b86490cde 0x19ac33686770666 0x10bc24584c88027) (w 0x177a18bc5790eda 0x122c254431b875a 0xdc18b83f70af3 0x2cc33043178026))) (q (q (w 0x12b4125823f0c1a 0x1d2c2b883630916 0xccc18b86710582 0x4c01b86770cda) (w 0x22642e440138cd6 0x19cc33686770666 0x198a009c66b0026 0xdf445143178666)) (q (w 0x4c01b866b0666 0xc5a009c66d0cee 0x1ee43b546498bd2 0x221e240888e8cdf) (w 0x11a2447c1f304c9 0xf3a451c48103da 0x23ce2b783ad0e76 0x170e15d82c10b85))))))))) (q (q (q (q (q (q (q (q (w 0xeb42eac5d508c9 0x1fec33582c1079e 0x19c41f188a70ed6 0x4c04488a787ee) (w 0xdc0098481006e 0x19c418d83ce91eb 0x10ec33985c3090e 0x1fec25c841b083a)) (q (w 0x1d2c3b585d70aaa 0xacc336866b0e6a 0x23d4254846d0cf6 0xdc009808906f2) (w 0xfe424084a88637 0xde418d86750877 0xc6e01b80130112 0x22401b83791131))) (q (q (w 0x12a218dc31b0026 0xde418d847d114e 0x4e01b80130112 0xe1a01bc2750b19) (w 0xebc1e7431b8246 0x1e0c2ad82f4890f 0x156e0ff888085eb 0xd7c1ae8015058d)) (q (w 0xae421787e8858f 0x70c0e284e88b1b 0xfa40a483d08b87 0xfa612182a28293) (w 0x17162ac85c508ed 0x1752440c46d0ba9 0x82415148a78946 0x9a247bc20511eb)))) (q (q (q (w 0xc2440348f983ee 0x17062b885c0900f 0xd7a47dc46d08b1 0xccc1ae48fd8666) (w 0x16ee39a85ba91ff 0x24061c2879506c5 0x17522c6c76d0b19 0x4c33449038982)) (q (w 0x19ac45986728027 0x19d41b28803085a 0x106c269867909aa 0x241e21784c8920b) (w 0x132a484c4850999 0x13c412d490b890a 0x111425184c8921b 0xa3415144c98862))) (q (q (w 0x19ec3328249121f 0xa8a488c4d509ba 0x129e25389138516 0x24141de85770ce1) (w 0x18ac2538445098a 0x19a426b87ad0cca 0x19d42b587931006 0x19dc199835f1222)) (q (w 0x2bc1b283790112 0x4c335837d0c1a 0x129c264867a894f 0xea440189110cea) (w 0xa3415244a78026 0x245610282a2920b 0x19941468917899a 0x19e426984db0cf6))))) (q (q (q (q (w 0x19b400983a9094e 0x24464888012894f 0xeaa48cc2490545 0x23d4256491b894e) (w 0x199448ec24911eb 0x129c009867b09ae 0x15c42aa8596923f 0xebc1e7859b0ec2)) (q (w 0x227c199867305de 0x17ac1dd82c10cee 0xf8c1f983f90ce2 0x247c336866b0cd2) (w 0x247c2bc89110cea 0x81426544a7894e 0xa3415282a30886 0x136c33284d30cf6))) (q (q (w 0x129c33c84d90cea 0x4bc2f845978026 0x246c1d088d70c56 0x19ec33286750b2e) (w 0x19e426984db09b2 0x12aa009c013094e 0xb8420044a78412 0x17ae1db887c8b2f)) (q (w 0x17c6012809b0015 0x68a315c18504cd 0x8d4349466d82e6 0x19ce0c382688ce3) (w 0x151233ac3b70831 0x7240d946799056 0xfac1f687388cf7 0x3bc07984e6913f)))) (q (q (q (w 0x6e40dd84e291af 0x3c407a84e49223 0xe7c1cd82b89237 0x6e40dd8142923f) (w 0x248e14282669243 0x24961a8834908c9 0x99a493c0710365 0xd2419d4929830e)) (q (w 0x24b60fd84cc9257 0x200a497c1910369 0xd244584931898a 0xb042ae83169163) (w 0x105418582f8862f 0x7dc132455d8832 0x24d621b88da9267 0x24de133809d04c5))) (q (q (w 0x115a49cc1450349 0x264005493b83b2 0x108e21184ba927b 0x96a49fc1590441) (w 0x1f7c12c45398a72 0x250617083de8fbf 0x11024a1c1d908b1 0x12b41f1846d09be)) (q (w 0x16f422c44df895e 0x251628f81a088b3 0x6824a3c1d90429 0xefc3e345158a2a) (w 0x41c10a4949855e 0x8c1f0494b8a8e 0x9c1f0494d8042 0x17362e684ba929f)))))) (q (q (q (q (q (w 0x10624a8c3f90889 0x17e2185c4150616 0x21402fc06d00be 0x146e28d81a692a7) (w 0xd7a4aac14d0ef1 0x24942ea4957817a 0x256626e871e924b 0x212623389251091)) (q (w 0x249618584370829 0x9c42dfc5bf09a1 0x257603686b092b7 0x257e30181c90d7d) (w 0x119a2e6c5cd0939 0x238c1654961840a 0x25961db83e092c7 0x259e35c82c10d65))) (q (q (w 0x98a4b4c3b707b9 0xaec1f0496b8402 0x25be1a5833a92db 0x111a4b5c1f912d5) (w 0x1fc436d44478856 0x25c616086828fe3 0xa8a4b9c3af0d15 0xbac2b2497584fe)) (q (w 0x61c2ae497785e2 0x9fc4b582a292f3 0x22e623688b892f7 0xc962f783250c81) (w 0x25f615982b5074d 0x24ce499809f08d1 0x6ca4a5c94b053d 0xff24bfc01f004a)))) (q (q (q (w 0x260625584ad05c2 0x6540b683030bc1 0x135422084bb0972 0x20fc026826482db) (w 0x11022f0c1ff0412 0x26160df898387ca 0x1f824c3c03101b9 0x132a3f0c42b1186)) (q (w 0xbbc1c448c38856 0x262e0be84089313 0x263616580070675 0x263e21683f50571) (w 0x1cf61d7873d10d9 0x1842480c3331201 0x183a4c8c6ab06de 0x1c624c9c69306de))) (q (q (w 0x7fc10e499585de 0x13ce27984ba932f 0x1d624ccc049035d 0x26640d947598312) (w 0x10418980569333 0x15e08d8121099e 0xccc47e85c108b5 0x99c0c2893c8b83)) (q (w 0x11402c499b84ca 0x267605480e2808b 0x26724cfc06d0d05 0x38a4d0c3770496) (w 0x268e1ff82e105ca 0x1fda2a0c4d30a81 0x5044a447f789aa 0x261626c89849293))))) (q (q (q (q (w 0x1712158c2ad0561 0xaac17a45c5878a 0x1d0626c874085eb 0x1ce2413c4d3104d) (w 0xf0444f47398786 0xf9e1e083e6913f 0x137a14ac4d30529 0x2c44be44df89aa)) (q (w 0x1cc00280748163 0x31400380c680e7 0x3160fb893280eb 0x225a063c4d712b5) (w 0x55c23c41f789a6 0x24ce0e6844a912f 0x21de39783b710ed 0x5924adc3af07a1))) (q (q (w 0x6421ecc02907b2 0xf4a4d2c1af1332 0x5140d949a78582 0x26ae2c983b49353) (w 0x26b636f82c10e21 0x26024d7c01f0441 0x238c200498182b2 0xaec3d249b187ba)) (q (w 0x14d411c49b387c6 0xf94392453589ea 0x1440c649b58e22 0x26e620a8413136f) (w 0x26de3c889b711b5 0x87a4ddc3a10999 0x1c824dec4ab03fe 0xf82386c70d07ca)))) (q (q (q (w 0xbbc402496392c6 0xbbc1c5480585d2 0x1bac23786ee937f 0x270e177840c9383) (w 0x1e7622283130f39 0x11524e2c09704c9 0x9ec0a149c78666 0x1c7c237871a9393)) (q (w 0x27360d482a09397 0x23f24e7c46f0d25 0x264c34249d1815e 0x274e1d788709327) (w 0x9a24eac3e50939 0x79413049d783ca 0x25c1344261850a 0x54c012821e93b3))) (q (q (w 0x79410f49db83e6 0x9ac13149dd804a 0x27861b788fc93bf 0x6d24d7c021135d) (w 0x40413049e382ae 0x279604b821e84c3 0x8724f3c1f104c5 0x21442a049e982b2)) (q (w 0x22e425e49eb89a6 0x1cd42aa85d7070e 0x76410b48b98e96 0x13ce279845693db) (w 0x13ca4f7c2490955 0x13ce26b827103b2 0xc7a4f8c28704c9 0xa7a4f9c74b0ec2))))))) (q (q (q (q (q (q (w 0x534341454b8a96 0x39c31c49f58daa 0x27e63dc84fa93ef 0xfc23f3c17d0fcd) (w 0xebc37943f18b46 0x27de07b89f68b47 0x185a4fdc3f30679 0x13b24fec0bd015a)) (q (w 0x1e3c12e44ed829a 0x5f4346478f842e 0x2bc34249ff8cfa 0x1342500c9fd0c1e) (w 0x13544364945928a 0x2816036831e9407 0x2f410c4a078582 0x145628a829e9413))) (q (q (w 0x282e04581d70435 0x95c12c803b0305 0x283618984368307 0x283e1e281690285) (w 0x2a1d1c7ed0745 0x9410485e1138a 0x7fc102821d043e 0x284603284e48fdb)) (q (w 0x251a4a1c3331285 0x172c298849d0796 0x1af2509c73509a2 0x19e20e0c7f50382) (w 0x136c38e467989ae 0xe7c41d47f589ba 0x7440414a158c6e 0x286609a861c942f)))) (q (q (q (w 0x11a250dc1c90549 0x26ec31b4a1d83e6 0x26ee138826f0dde 0x882396c72d053d) (w 0x99250fc15d0182 0x8bc27441eb83d6 0x288e07f800a9443 0x289622084950975)) (q (w 0x289e24e84b30881 0x24ea514c8e30571 0x1b8249dc6eb1382 0x3dc3704a2b85de) (w 0x199c1818556945b 0x128423a82d30b86 0x1dfc2e78871093a 0x213c3b5873b0a9a))) (q (q (w 0xf941388a0309a2 0x28c60c481b0945f 0x25344b14a338096 0x28de4e2821e946b) (w 0xb8a51cc1570365 0x1d9443f4a3b81e6 0x28f6427887f8dc2 0x112251fc3f30955)) (q (w 0xdf42564a41885a 0x46450a80de9487 0x263c2244a458216 0x9c426b8a3c948f) (w 0x18da524c1730d66 0x24342684a4b81ce 0x29360988636921b 0x1512524ca490d39))))) (q (q (q (q (w 0x17742a6844b036e 0xd34236898f0976 0x1e441db841b08ce 0xf42527c27109ae) (w 0x5141c8838f07ce 0x64c07b81af1172 0x28f4370873b036e 0x119c1d6886d0cf2)) (q (w 0x1b9437686510d8e 0x64e26b8271149e 0x127425d83e30f79 0x19e42e585d7036e) (w 0x135c0c9846d0e6a 0x19e20c9c6ed04e2 0xedc37284d7145e 0x64c3748925075a))) (q (q (w 0x1b8c36386ed0ef6 0x64e35984b10ca2 0xdf41f3c24b0959 0x28be09a86170f7b) (w 0x1f12527c37d0f09 0x4d425e8617071a 0x28bc23687350bae 0x12ea517c27109ae)) (q (w 0x28bc0c9485190a2 0x5920c9c6e70d66 0x5960d781b10042 0xf2c2ee8531128d) (w 0x27042e684bb09e6 0x135c25886ed0ef6 0x1a1437586b304e2 0x13ce26b87348797)))) (q (q (q (w 0x13cc2eb8899097d 0x106c13884d71006 0xc2c20a841b0796 0xf2e35986e50776) (w 0x13ce2b3812310a5 0x764359827109ae 0x60a2e6c6850dd6 0xeb428984570f76)) (q (w 0x106c21384150a06 0x11b439a85d70976 0xdf425784ad0f36 0x1dec11382290c2e) (w 0xf2c1e385cd044a 0x9c426b86510dc6 0x1bac0ec86e70d66 0x60e0cc81930d0a))) (q (q (w 0x12f40c9c3651131 0x175c233846d0e6e 0xcac3e843cb8e6a 0x1e4c367846b0dc2) (w 0x100c1dc84d7109e 0xb4415844158d66 0x8641c5831f016a 0xbbc44a8391071e)) (q (w 0x1b840a2805b01ee 0x6dc36781af0362 0x19e4298875f0f26 0x1b8c268886d109e) (w 0xac6342844d09ae 0xecc3678a2b106d 0x170c2eb85930b4a 0x1e6c20e84df0976)))))) (q (q (q (q (q (w 0xdf425684af08da 0x8943bd82290c2e 0x113420a83c70562 0x135c34286510dc6) (w 0x60e0c186b304e2 0x135c158ca2d0acd 0x1acc37581d904e2 0x1a7452481830d0a)) (q (w 0x11ac1a6833a8307 0x137e0a2821a882b 0xa9a281c145035d 0x1d9c09545138402) (w 0x18da2e6c25b0b4b 0x4cc09786171176 0x204c2eec1c90bf6 0x179a0c1c1830ecf))) (q (q (w 0xfd422545e78902 0x28be09a86169457 0xac2524c0b905c5 0x9c426b818303aa) (w 0xa8a0c1c69d0d66 0x1d9c0c14a5183f2 0x1d9e23687c88307 0x1f260c189090ddd)) (q (w 0x24220c0c18104b5 0x1f143764a538522 0xd0423d4a5589b6 0x76452986ea8683) (w 0x4c431b83a10d0a 0x1acc0c186ef0d3a 0x11ec279868488f7 0x1f143bd447b8d3a)))) (q (q (q (w 0x11ec13587c889e7 0x18dc1d084f314aa 0x1acc09a86170262 0x4823e2c1830dde) (w 0x2a410280db00fe 0x4c431b88530156 0x185c09b85fb14aa 0x140c4a347c9826a)) (q (w 0x1344426853102e6 0x1f1437581d90f92 0x295423d826b1376 0xe8437080f709e6) (w 0x4d409886170c6e 0x60c37786850d3a 0x11f4266447b8d66 0x140e2ee847a89e7))) (q (q (w 0x1bba2eec12d0c6d 0xa9423d8183051a 0x185a0c1c47b0a06 0x1e6c225447b825a) (w 0x5ec17145038dd2 0x1e04108812a8f8b 0x135c33c874b0562 0x19e637080f704e2)) (q (w 0x13823e4c2ef0fcd 0x13863c888490836 0x96c48880b90f89 0x1e0427881d70256) (w 0x1d2c26882b10cf2 0x135c32886e30d8e 0x1b437080f704e2 0x1bbc35986850d9e))))) (q (q (q (q (w 0x19e60c1869d0cd6 0x14c40eb8a0b0acd 0xed40a447c589a2 0xb8c27284e30b22) (w 0x282e18782b89377 0x852270c3b709c1 0x3dc12c47e38fc6 0x26dc221833c94ab)) (q (w 0x8bc3e34a57876e 0x4ac05c89ba94b3 0x2e452c425584aa 0x1f1412a821b042a) (w 0x14c43a58781029a 0x5ec3b587fb09a2 0x232c0d0425582ea 0x8bc0a382149197))) (q (q (w 0x9ac0be88ca9377 0x3bc0eb884c9197 0x232e0a388ca94b3 0x296e0d381290435) (w 0x296c0a581471291 0x213412b80f304e6 0x13c4298851f14b2 0x2e44a440f389a2)) (q (w 0x284c10d822f016a 0x7642688531029a 0x13a40a38946845f 0x8bc1d885931442) (w 0x14c432886e30806 0x3cc0ba817b09a2 0x5f437340f383b2 0xed40b783d0845f)))) (q (q (q (w 0x139c171859309c6 0x6840d3806500d2 0x84c095416f829a 0x3bc51d4949834e) (w 0x52c0a384e301df 0x213412b8a5b04e6 0x134427885310a3e 0x134c51e869c9427)) (q (w 0xa8a51dc6ef0dda 0x5bc37283b712c2 0x194437186c70806 0x9cc135844d0cd6) (w 0x147c3428a591476 0x7543b587fb09a2 0x1bbc37684d3109a 0x1a7433c8a2d0306))) (q (q (w 0x1a4465881682df 0x5bc373894900ca 0x134442687810a3e 0x194437186c70e96) (w 0x28b40c1866b0d0a 0x28ec13986ed09a6 0x5be33c869d0dde 0x1b9410883b70795)) (q (w 0x1b8c36382550256 0x5f4373844d0ca2 0x159c0ea874b0f02 0x1b4367421189a6) (w 0x28b4342821104ab 0xf2e05a8a488423 0xf2c095819f0435 0x84412889bb09c6)))))))) (q (q (q (q (q (q (q (w 0x1d2c26887810a62 0x1a1432886e30d8e 0x5d40bd84d3145a 0x1bbc33586ed02de) (w 0x140a0b7c69d0306 0x68c0d381b7029a 0x213c26a82550423 0x232e29e87650ede)) (q (w 0x13443c0851f1291 0x93452749498e96 0x28ee3c0812b1402 0x252426a82110a3a) (w 0x232c12e82550d0a 0xf42465ca2d0d0a 0xf8c4a4c591076a 0x1b941be882d09ca))) (q (q (w 0x138450080b90426 0x1e042eb87fb0256 0x1b1c3a587350ed6 0x1b9c22686850ca2) (w 0x52c0a3881689c3 0x204a51ec17502f6 0x1b1c51e81a5036e 0x292634286510dc6)) (q (w 0x28b412c8a3b0a7d 0xf8c4a4879a9477 0x2e41be882d09ca 0x1fec3c0812b1402) (w 0x138428c851d09aa 0x28ec0eb8a3d1492 0x1a1432886e30d8e 0x5ec0b98a2d089a)))) (q (q (q (w 0x1ddc50044e182fa 0x1b9452b85029293 0x86c26a814d0dd2 0x13ec3c084eb0e96) (w 0x9ac12889490256 0x1b9c516868509c2 0x19e40b788cb02fa 0x60c335869d0dde)) (q (w 0x5be0c1866b04aa 0x1b8c36384d31425 0x1bac0ec86ef0ca2 0x14f43b7821089c3) (w 0x28b412e82550d0a 0x284a108c68503b2 0x1384376821109aa 0x1bbc32886e30d8e))) (q (q (w 0x84634286eb03b2 0x1dac07987b91275 0x270437784d30dd6 0x138612687a081e7) (w 0x27b2281c12b1402 0x1a144a487a19052 0x1d94275825904d6 0x28b428184f909f6)) (q (w 0x1bb412a86eb03b2 0x5f4373868501e6 0x1a740b7866b0422 0x16fa079c6790306) (w 0x20d410c416f82fa 0x26ac0a44211834a 0x5260eb881709ce 0x1122281c5070761))))) (q (q (q (q (w 0x6fc37485bf8856 0x111c3744679836e 0x115c1a0845a906b 0xf721a0c5c70762) (w 0x1d9e1db84670ece 0x1b82295c52b0a41 0xa3c52548cb81f6 0x4a410c82250542)) (q (w 0x96c0d081a7036e 0x20d24a4c14d1277 0xf4c0db83e307ca 0x560078015034a) (w 0x1ba40d281b7088d 0xf541f183e50022 0x28842c983b507a2 0x5d40a480150432))) (q (q (w 0x1b1c373894902f6 0x111e0a686510dc6 0x1f1a41ac17d1275 0x86c0bd8175002a) (w 0x1b8c36382571376 0x111a49dc14d0ca2 0x20d4373893b03b2 0x1d9428f85310ff6)) (q (w 0x213c268876b0f8a 0xe8c3744447829a 0x262c20d8421099e 0x139440b85910766) (w 0x1b9c525828f1196 0x83c51e876704b6 0x1b8c36381d503ae 0x514372844d0ca2)))) (q (q (q (w 0x1ba21d1c1470296 0x1f6420d83e30882 0x10861db879107ba 0x1e46146842b1215) (w 0x205a3e2c1b70349 0x1a4508400f801e 0x262c01c88b680d3 0x6540cb87510816)) (q (w 0x1d4423688cc906b 0xc0401c84cb0852 0xecc4c5840d0836 0x138c27485070b5e) (w 0x1d9c3738835102e 0x7540eb8251041e 0x12c432886e30d8e 0x52c0a286e504d6))) (q (q (w 0x22f2107c44d028e 0x28b44264301844a 0x66c21086e68853 0x83c214817302fa) (w 0x147c42785a70dca 0x16cc3b585cf09a2 0xd020cdc1450e6a 0x5410c420f8b26)) (q (w 0x1cc408381c70292 0x14542a3817b02ea 0x1b1c3738679053e 0x53426d86510dc6) (w 0x19443638068802b 0x96c091821880d3 0x145c28c876509d6 0x145449080690faa)))))) (q (q (q (q (q (w 0x1b8c0eb801502fa 0x560a684db0ca2 0x252c3f18679045d 0x1a40ec801480d3) (w 0x261200ac14d09b6 0x68437487310b66 0x52620d86790856 0x86401c81bb001d)) (q (w 0x14c420581a1034e 0x213c26885a70a3e 0x106c0a486e70377 0x1b8c3638251099e) (w 0x9ac0a684db0ca2 0x9bc31b83a104da 0x14c42684015802a 0x540e3c5210293))) (q (q (w 0x3a00ac4db029a 0x127410c86e907da 0x11b408385cf0fb2 0x15240b9817b02ea) (w 0x152c28a84670a8e 0x1b1c33c83b7053e 0x75426d86510dc6 0x6ea007c1d90dd6)) (q (w 0x6e437484490836 0x5f428a81b7037e 0x1b8c363800f0dce 0x5437284db0ca2) (w 0x3cc37686b30ef6 0x1a7434281830cd6 0x19e43968766801f 0x20ac14f41bb89b6)))) (q (q (q (w 0x13c4075825a83af 0x1db452985ad0c6e 0x112c20d83f51316 0x205c28383b30892) (w 0x6fc0dc89110dd2 0x6ec37381d7036e 0x5140a58147147a 0x7540ec86eb001e)) (q (w 0x136c32886e30d8e 0x1acc3bd80150dca 0x60c33580f30dda 0x1f1a007c69d0d0a) (w 0x95c045817b02ea 0x41c29b821704b2 0x1b9c33c829f0a8e 0x52c32886e30d8e))) (q (q (w 0x5bc26d8069028e 0x1acc3bd84db001e 0x60c33580f30dda 0x2422007c69d0d0a) (w 0x1acc13786370742 0x764375800f04d6 0x1a6079869d0d0a 0x3ae1db84831451)) (q (w 0x3ac375866f08ad 0x51c27185070762 0x1944371852b028a 0x11b437386e509b6) (w 0x41e1e584e281d7 0x5ec0a489bb042e 0x133c266842f01d6 0x1b8c36386e70cf2))))) (q (q (q (q (w 0xe8400a84db0ca2 0x3ae26d81c6802b 0x213404588cb09c9 0x50c32886c710a6) (w 0x5f4075814b028e 0x9bc31b8069002a 0x136c007826b04da 0x194437186b30ef6)) (q (w 0x60c33586850d3a 0x145a007c6ed01e6 0x4a410c401590fe 0x13443b2853104b6) (w 0xedc46e4069909e 0x1a1437584470dca 0x1a140ec81d50dce 0x5403481a68117))) (q (q (w 0x173c1d1406982fa 0x213c3b587650b4e 0x3ae0a681d90dd6 0x1a2094c1330bf5) (w 0x1a6342808b01d6 0x5f400a8255034d 0x28b403685cc802b 0x5f400a82130d9e)) (q (w 0x136437487910dce 0x1a140ec86eb00d2 0x1a60948616802b 0x185c48483a10bb9) (w 0x1bb400a826b1126 0x5634281d90dd6 0x4aa045c28d1051 0x22c00a40eb8e9a)))) (q (q (q (w 0x3cc0c1866b0d3a 0xa344494015801e 0x13ac10b8a010253 0x5be34282570a76) (w 0x1e4437484d90561 0x22c0b7817d0dce 0x8540a6819a8117 0x5260a4808b0d0a)) (q (w 0x1a145168a010f1d 0x1e4444986e702fa 0x9ac0a484d90dd2 0x22c13588290116) (w 0x3cc0c1866b0d3a 0x22e00a800f0dda 0x5ec0ba89bb0f8d 0x213429880b9016a))) (q (q (w 0x41a05ac4d110a6 0x68c05cc17b02ea 0x1b3c0368905036e 0x1dbc2758107842e) (w 0x1f7c29e853b028e 0x1a143758a2d0fd6 0x52636386e30ca2 0x132c0b7c3ad0fb5)) (q (w 0x5f4373842b0fb2 0x1d942de825d02e6 0x14a44dd810682f7 0x524135817b0a2e) (w 0x28b405a84d90dd2 0x1a1432886e30d8e 0x2d633586eb0dda 0x1b1c42680b901d5))))))) (q (q (q (q (q (w 0x1b3c03686510dc6 0x8c409486168173 0x5404580b50dda 0x60c342869d001e) (w 0x11f43de400f81e6 0x2e200ac6b3145e 0x1b844a380f7028e 0x1a140ec84d10a62)) (q (w 0xf740b788848117 0x5343dc86e50f36 0x1fac3ef853b028a 0x1ba40ec837d145a) (w 0x18dc1d083aa816b 0x28bc1be80b504de 0x22e342808b09ba 0x1a1437581d90171))) (q (q (w 0x22c113829d145a 0x1a1434e80150dd6 0x3c07981830cd6 0x93452140158d66) (w 0xe7414684f28117 0x3cc124850d1006 0x1dda05ac015001e 0x27b450080b9851a)) (q (w 0x28b43f5853b09d6 0x215c31b41078d0a 0x89405c8617025a 0x95409540b9820e) (w 0x28043d0852f0f02 0x28b405c826b0eee 0x5405a86eb0d0a 0x60c335869d001e)))) (q (q (q (w 0xedc4b1400f81e6 0x2d61778894802b 0x8744cc897f1279 0x132a05cc159127e) (w 0x116a079c2050402 0x5c2724107875e 0x5260a283d2828f 0x5be0fd82010439)) (q (w 0xffa0bdc38d1129 0x112c04380d90172 0x27043994183839a 0x131440083e3136e) (w 0x1d420cdc6ed085a 0x1b9c0dcc17d0a72 0x60c335806d0336 0xdf441d837b00aa))) (q (q (w 0x9c426b800f06ca 0x1a7451686cf0dde 0x4d430b81310c6e 0x66e35981370bf6) (w 0x6ee224841b09fd 0xc40e3c23d1339 0x75e1cd839f0572 0x17ec30b819b0756)) (q (w 0x4c409b81350c6e 0x19aa0cdc6b3001e 0x10b40c186e70f92 0xdf43d9883b00aa) (w 0x106c370800f0d3a 0xe340dd41838892 0x17ec30b81830756 0x4c409b81350c6e))))) (q (q (q (w 0x66c0db8a2d0d9e 0x1a7437784d704e2 0xa4426741838d66 0xe841d5883b0862) (w 0x4c409a86370c2e 0x2020c1c6b30306 0x7ec0d6821f01a6 0x8f4054812102de)) (q (w 0x291404e800a8337 0x34c06a806f043e 0x21c04180d9005e 0xeac41d80550336) (w 0x17ec0988637001e 0x1acc09a8617026e 0x1dc0238a44813b 0x36401780d301aa))) (q (q (w 0x1540e880870106 0x60c04e83ab1076 0x4dc2fd81310c6e 0x27635981350c2e) (w 0x185c04e83a903ad 0x4dc09a86370bf6 0x276359800f0262 0x274489800f0476)) (w 0x1a7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(7,12483739734),(9,1425454),(10,1094503917570801798),(12,130868802688602808906743815),(25,119306676412550),(27,7708172398800220013494626989596701),(34,112163810410637),(37,129207784038539),(43,9335043396579684941968),(47,9664061455),(52,10201727062),(57,11678122127),(58,12215058583),(68,133604085973038),(69,136905573802137),(78,12886425686),(81,576529479565672540),(88,40380006460514086019698896116248682641),(90,12765628834750780792891),(92,1040432681274704047),(98,1099011912359174291),(99,562985691509047338),(105,12483534934),(117,70370489188366),(119,14351864159359312551942),(121,16980476089),(130,12483526811),(131,13651108587333000773682),(143,1139547611231781084),(148,16980123801),(161,1819509227992186914),(163,122406358970898688860373002),(164,1612380482799722566),(169,1094477526137757862),(170,10847144912192706764806),(177,126455515504777),(178,1035927981665935530),(182,34714767393885933500583382057903757640672481845282),(183,12685074598),(187,264949393987743655112111964166),(188,17780452892580513814275794921811410978),(189,1558366973212573755),(192,11585037196439035527179),(201,761945),(220,32340979549718945017839630),(222,1080959577744744497),(224,8855301942176215605295),(227,972878135363313800),(238,1135039612953878729),(239,1378133375436873746),(240,34458075451054093767082002),(241,1378164162030886930),(245,103366643630227),(251,4612231011162810408985),(263,1010270902270517682980631920690),(264,767614105377007611212613206030),(297,139104395952333),(304,842273747042017419),(330,37783396497502685851615297),(355,846849518089030855946956030024),(358,9298240006267967611082),(369,14351864145614343323654),(378,262473514573395310948597170186),(384,12952510521),(389,129207784546474),(395,284757342233196325944452268046),(397,1558296054712647703),(402,1080949682140209180),(412,2028448958170856153064497570005007),(414,1044962122311057582),(415,38690238436154151035953181),(422,133605831123122),(427,106115422945437),(443,136903761952921),(447,136905372786904),(448,127558852591655),(466,139104060145813),(472,194620672491619),(473,194621209362531),(474,194621209395299),(492,128106460790951),(499,136905573990553),(500,136902151209143),(503,7627077366491404415415201427030088),(504,2434166482744992868098160277864488),(514,567652471836961082712777695863899983405138),(522,133605830836370),(529,114852675792886373519163437),(541,1121529914053034185),(556,1878064824006098994),(558,1094498966547349654),(571,1675405039932162132),(572,12282282134),(573,10201251869),(579,13208386729564038815814),(595,136904768463032),(610,132506923630797),(612,9335174030110165246157),(616,3539072),(623,1396207697397170198),(624,16711688345),(625,1747451633954258978),(626,14942159955973048975366),(627,15089733908562725388294),(628,1842027226129039394),(629,3449143),(630,31435871654542306642878486),(631,1292559484488826894),(632,3547451),(634,1769969632091111458),(639,576529479028670524),(640,133606435250386),(641,213862125977699),(642,1805998429110075426),(643,3187043),(644,3187015),(645,3285347),(646,1139547611231617208),(648,1540294300318351379),(649,12953559216),(653,576486593645559822),(655,3547439),(659,1544765462205054998),(664,3547447),(666,247607352773361932021327478808),(672,14020088512500852293692),(673,3350845),(674,11806479192865622130736),(678,3547457),(679,3285353),(680,2028448957264014187361744988487686),(681,30226244894692669781458960),(682,3514715),(683,15052993570294320398402),(684,14942313105852063088706),(685,16443203738),(686,129207784259722),(687,2028466290842674116885172300431366),(688,1288072925882269707),(690,2028466291749516060052333485178886),(691,576493741612089370),(692,576509136654090295),(694,1090000867430719627),(696,3514711),(699,127558852821209),(700,139104932921560),(703,576511335945879578),(706,247616118703174372530829410332),(708,1544791853705740358),(709,1062978719844114637),(710,139103993233608),(711,122408203798455938494070850),(714,136903694721208),(715,136355549880537),(716,1288072925882269703),(720,38688983926947801589170246),(721,1035891143395270746),(722,173174826385422),(723,3416427),(724,35063092006408789468790858),(725,2974043),(728,75264635322574957228515506),(730,13651153631026661179442),(731,3481969),(732,950360688727310483),(733,4722911480553876947000),(734,3416435),(735,139104396075184),(736,34760233285634986286137366),(737,15089945614032249954338),(738,36272091640008665385730114),(740,4722848418613416312911),(743,3449209),(744,132505983885488),(745,36574249208860685067567129),(746,134156727894228),(748,136905506832567),(749,222108463186019),(751,129758144512204),(752,16443203723),(753,101167352135815),(754,133606368133330),(755,136905506881729),(756,2809984),(757,74962367014719950362837190),(760,116009685147786),(789,846779546028163211),(804,38689869442725882091987023),(817,12618036865563303231567),(819,34714232180086052712446159812967899255549509206050),(822,1360181098931675150),(824,9150404751430072582169),(825,1058448728716075162),(826,1094503917571096746),(829,869290946491195534),(902,9150675058121249792105),(915,2941231),(916,3547423),(917,63145347976549744055532091523723911250),(919,1094503917638443206),(922,3383424),(923,576527280542253112),(924,309519165997517732023195992098),(925,3481959),(926,4722884455657577693222),(927,3088512),(928,544999334170386520),(929,1058448728514674830),(930,11142297321521979711530),(931,828762948495417479),(932,1094478076094898346),(933,3506304),(934,2351232),(935,2482463),(936,11142315338119512449038),(937,1044962120431952007),(938,1094477525801844870),(939,1053945679448522926),(940,1062978716488294539),(941,136905372664009),(942,851266649557827642),(943,3481935),(944,3514703),(945,102814874558598),(946,3416379),(948,136904701575369),(949,3440768),(950,16980353224),(951,3481903),(952,3449175),(953,2810143),(954,3088727),(956,576487143736918030),(958,1040432131183337622),(959,3416445),(960,3514655),(961,14315123807345938333762),(962,136905506881720),(963,846779546229497995),(964,103366643826827),(965,1062978718233223343),(966,1085473625686343855),(969,3416411),(970,2842967),(971,136352327803005),(972,136352327802993),(974,1135039612953886861),(975,1135039057694302232),(977,136902151168153),(978,1044962120432017583),(979,1040432130981970062),(980,1134992872366907451),(981,1089976668779077696),(982,1558314196654506013),(983,13208413754460270542886),(984,103366643867818),(986,8633918497494601515146),(987,16174096433),(988,3449203),(989,3039547),(991,2332704912893443004169322554933270),(992,12550873242),(993,1400645325454360590),(994,1360184397399375886),(997,16175136877),(998,1116976274834137143),(999,9150422825756194070571),(1000,12765628834200420999227),(1001,85222285721734),(1003,13208332681418425950255),(1006,139102985822269),(1008,139104396075228),(1010,3481963),(1011,32644945066126123295170586),(1012,16980476124),(1013,11585073225236054728730),(1014,16443203767),(1015,1612416766616289350),(1016,1135040155125456974),(1017,1139544860908855483),(1018,136355549028417),(1019,14020088508102268911676),(1020,9150449786876590481433),(1021,3449191),(1022,70125667395848190443806784),(1023,1080969473349509184),(1024,1117025214578606280),(1025,16711885004),(1026,71333707672649395509747776),(1027,121510196502728),(1028,16712007896),(1029,113643749955257344492765209),(1030,869297544366366874),(1031,1914089222441615402),(1032,2973824),(1033,1581232),(1034,1581235),(1036,8154415755863763951803),(1037,131951059746895),(1038,1094477526070509718),(1039,8966176068551893532811),(1040,133605831188693),(1041,1094498968359362743),(1042,101167351906451),(1043,563016481593032760),(1046,1121523865061171353),(1047,1099011915513651410),(1048,1139547611298758872),(1049,1135039612953886941),(1051,13356005721448725102666),(1052,940873120095320660024565923891),(1053,14564294809),(1054,12765628834750780792861),(1055,16443203754),(1056,85772108693528),(1057,16309305554),(1058,136905506963639),(1059,136905641238748),(1060,136905574211810),(1061,8670987639222433071242),(1062,576493191252230170),(1063,3408000),(1064,576529479565672508),(1065,576491542320398358),(1066,576509136654090262),(1068,4722911466257004249113),(1069,1802329),(1070,139104932823227),(1071,11326598117525976858630),(1072,1666430276203339858),(1073,1950088878576943126),(1074,1135039063265132748),(1075,1035929081647349934),(1076,101167351906343),(1077,1414180314733232170),(1078,3473536),(1079,576527279736946744),(1080,13208413754460270772294),(1081,1396163716999209010),(1082,1414163272303001629),(1083,1094503917638443208),(1084,127558852821192),(1085,576524531696156754),(1086,9150666051479267770566),(1088,133605831114869),(1089,14765621401),(1090,1121530463808970968),(1091,136905506881719),(1092,8523413684433464967302),(1093,262474119589653374185372729350),(1094,108207457556220447719874639),(1095,1094478076094898330),(1096,102816619405466),(1097,12953551001),(1098,1558296054712582203),(1099,100617059221639),(1100,1769565),(1101,136905372827879),(1102,1540279456911474713),(1103,309521583996843522005056110626),(1104,2454419176951518759556780346638370),(1105,136905506832571),(1106,16617195862012035674647215093927985158),(1107,9187573051525080752340),(1108,9335151511563212071116),(1109,123617277192009961460531234),(1110,16617195862012337906097615151594356742),(1111,16617114724944771795730637837180223498),(1112,14564352151),(1113,284758853980834210783664201807),(1114,12765709907790410670109),(1116,601692661014597148005957599258),(1117,12953297049),(1119,136903694680181),(1120,13208337187768711700559),(1121,1139544862318485692),(1122,103366642786331),(1123,3039579),(1124,106115490046105),(1127,114852675792886373922201692),(1128,16174129257),(1129,134702792401050),(1130,132504104698001),(1131,15089733922307694616582),(1132,103375480398456633684475911),(1133,1094504467595583690),(1134,139104530219186),(1135,132504104665233),(1136,1630361895557636173),(1137,127008761258150),(1138,1062978719844114635),(1139,1094504467595583709),(1140,12550750362),(1141,15906570445),(1142,1396214294534086678),(1143,846779545692643467),(1144,1058449279075721355),(1145,1544859473737998406),(1146,136903694753976),(1147,2007233),(1148,1094477525197996179),(1149,1666466560019677234),(1150,12618090910408166268950),(1151,12618090910408166268998),(1152,34760011924705551143452694),(1153,9335147006313780453588),(1155,1139544861915709645),(1156,139104530170044),(1158,576493741612023834),(1159,16980123832),(1161,12953518237),(1162,16443252924),(1163,139102986444988),(1164,16711688380),(1165,14942272563556993163270),(1166,16711876801),(1167,14832697501),(1169,102815746990234),(1170,1135039063265132714),(1171,792729752825897095),(1172,1058449279075868826),(1173,14564352146),(1174,139104597278899),(1175,8633913992245169733770),(1176,1121528814138884313),(1177,132506721837201),(1178,76171292834334579537576138),(1179,103366643761299),(1180,1360178899908419598),(1182,98416425255046),(1183,1040432681274695830),(1184,1040450824424702118),(1185,111829918476942290041921591),(1186,576487143736950822),(1190,127008760782983),(1191,1040455769877831815),(1192,136905372827849),(1193,792711608869969935),(1194,4722830383871055749134),(1195,1540279456911474743),(1196,1135039056150757441),(1197,13208386729564038815782),(1198,105557411618831),(1199,8929021365024385925136),(1200,133605830893746),(1201,127008760971398),(1202,1094503917571063974),(1203,1035933472713662528),(1204,1094503917638443174),(1205,12550873258),(1206,127008760971335),(1207,14832787602),(1208,819711762869313590),(1209,8486321992267675230262),(1210,12953542840),(1211,2028466291749516073564784185065478),(1212,1058470169796796554),(1213,12953542826),(1214,138553297805468),(1215,96768768532615),(1216,75264635363083714307678375),(1217,111225898316026438285582384),(1219,7969898747490334834833),(1220,12765628834750780792858),(1221,13355929156955920621615),(1222,116562394153159),(1223,8892398125847945208020),(1224,9150422813659485626426),(1225,1116992773347287094),(1226,9298212923638247186507),(1227,134702523932838),(1228,96768768655499),(1229,6936818041062713122950),(1230,972878685119127688),(1231,100059182391311),(1232,1121508467938631816),(1233,9150634525729301405844),(1234,1053944579198673062),(1235,13208337187767973437478),(1236,96768768458791),(1237,224308023345251),(1238,1135033558256771143),(1239,101167351849095),(1240,1117024664487215270),(1241,1040432130981437511),(1242,9298276032309361516649),(1243,8966180598543021457582),(1244,1062978719843827886),(1246,1121523862913605782),(1247,12765628834200420999194),(1249,13355924648408021327914),(1250,846779546229465235),(1251,13651113095330339184727),(1252,122106119917489474559557661),(1253,9298249016208954138736),(1254,7121289990348647784615),(1255,9150404784419448447030),(1256,12618090910408166268953),(1257,108203325485551235583762502),(1258,113643749955257346237980728),(1259,102816619511962),(1260,842270998262898835),(1261,1094477526137757831),(1262,842274297670328455),(1263,102816283967549),(1264,103367622207080622914215958),(1265,824254950485901447),(1266,828762948696760467),(1267,846779546565165203),(1268,1040432681274720431),(1269,563016481593065532),(1270,11437499272096421175318),(1271,136905574121665),(1272,139100771729562),(1273,576504187979350030),(1274,1035927975088218151),(1275,10469466139),(1276,3039519),(1277,9187564043226314096814),(1278,10200997911),(1279,8633913996085943459883),(1280,12215058455),(1281,28455182449),(1282,1504245711217672239),(1283,12322888959833657655343),(1284,1396163716999208998),(1285,130306960687304),(1286,138554573168781),(1287,14905496164052754554914),(1290,995414824928854044),(1291,8855301942176283476108),(1292,126454038577217),(1293,106115489980561),(1294,1099011913835569335),(1295,1040432681274515591),(1296,123617129618052973334986786),(1297,842259452384067718),(1298,63145794043468081231188187460934246448),(1299,62481180045575623294736281731837919280),(1301,132506654941360),(1304,1058442681200525451),(1305,1058470169058599051),(1306,127008760971407),(1307,6936818046012461826195),(1308,824255500577259655),(1310,2028404386284037923464322595741730),(1311,1121530463808970936),(1312,132506923409584),(1313,136905573728409),(1315,8892389117549044465840),(1318,10469687361),(1319,136905506619545),(1320,12953551027),(1321,139104530170013),(1322,1414180314800414770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c1f981cb10cd 0x366115862c81ab 0x23ba0c1c85f03c5 0x13dc07e419b830a) (w 0xab41b140038006 0x6cc00940fd8552 0x6dc02d8145033a 0x4fc0468182833b)) (q (w 0x60e1db830a811b 0x18fa0d6c0bd0c59 0xb043eb41bb876e 0x1184231884883af) (w 0x1f34338860e83c7 0x1f343fc86128427 0xe3298002842b 0x1c5a117c48b07cd))) (q (q (w 0x87a128c71d0856 0x8ac2f94255847a 0x6fc4ae426d8c0a 0xa7614288d284df) (w 0x159a158c1e504a9 0xf0424d434183aa 0xfcc25743a3878a 0x276c3c4800a8783)) (q (w 0x2f434343cb83e6 0x3c42a843e78dc2 0x99e33682668843 0x36a214c9db0015) (w 0x23c43aa444783fa 0x7422344f384ca 0x7606085e30442 0x111e00280070211)))) (q (q (q (w 0x36a08cc0550231 0x1f3c38b44f78152 0x4f409d81a68a2b 0x148616c85c48a33) (w 0x14ae3c485e30015 0x99e135829904cd 0x1052297c7c30435 0x20229bc21f017e)) (q (w 0x92c3c243118622 0xd3c1aa80dc8a73 0xd5616083d4869f 0x12ba29ec1ed04c9) (w 0x107436c45498fde 0xa1431a454b8dae 0x36606c86448b5b 0x16be341822b0db9))) (q (q (w 0x17160ec833308b5 0x2122e6c75d0c61 0x120425545dd8f8a 0x17ae15985ea8ca3) (w 0x1542336c14512d9 0x5f44354551865e 0xccc18d88fc8cdf 0x3d4179838a8637)) (q (w 0x19e60a6895a8ce3 0x119e0fd820908cd 0x1cb6353817d0e25 0x68a398c27f1125) (w 0x904153473380da 0x1d9e036869a8ebb 0x87c2f180bf0015 0x1dee05e88ec8eef))))) (q (q (q (q (w 0x40e13287890205 0x12fa3c7c23b0545 0x20723c8c6df0a96 0x3dc37e479b803e) (w 0x209c38d47a18d5a 0x5f438c47b38e3e 0x1ecc38e47bd8d5a 0x18bc074869e8f67)) (q (w 0x1f1605f88248f87 0x28a3e3c41b082d 0x1fdc37b47c9883a 0x7060cc81c08f9b) (w 0x26f23e7c13b141d 0x2644e247d5847e 0x1f5e26c89828133 0xa3ecc13f1479))) (q (q (w 0x137433340038d92 0x120e24188a88ccf 0x1c7437489cb1015 0x8ec48747db8c42) (w 0x1e4c2de84048fbf 0x1f8e11d8974880b 0x191a3fbc9910d39 0x209c4da47f981da)) (q (w 0x2bc4f0481790de 0x188c0968642904b 0x20ae09985ee9053 0x20d6303812f0c8d) (w 0x215e31181330c05 0x20aa42fc12d0c81 0x12aa415c841025a 0x90c0fd820901aa)))) (q (q (q (w 0x23f416086f29083 0x3f4363486b86c2 0x21fe096861081fb 0x22a6373836f0c3d) (w 0x1c3245bc1f10015 0x1872386c86f102e 0x18f240bc6e506de 0x1c343d948bd825a)) (q (w 0x1ece0e588128e1b 0x26c06148cb8026 0x234e11d8912919b 0x191242fc85f0c41) (w 0x1872476c625025a 0x96a477c5ff0266 0x4b4313490582e6 0x5b639c816c9217))) (q (q (w 0x18ba43ac27510e9 0x6dc49c487f90fe 0x23540e785129223 0x143c00081548a27) (w 0x609f84f503c2 0x41df83c31315 0x96c0d3819502ce 0x60be87510cde)) (q (w 0x28c20aac0971335 0x9bc0d3416780de 0xd4c23441958342 0x9be45b826483c3) (w 0x1aec35a89bf0d61 0x37c01980da89eb 0x4fc0a0845a8067 0x41e199810681b7)))))) (q (q (q (q (q (w 0x9ba287c2351015 0x2842dc462b8c56 0x16e60ff892c8143 0x1542337c9670d61) (w 0x4d430a4337866e 0x2486513829e8aa3 0x1f1a3ddc7bb0fd5 0x277c25d47c782e6)) (q (w 0x201c166492d82e6 0x16404048079086 0x24ee1f985769273 0x80e06e820301c1) (w 0x222a4a3c42b0bbd 0x85433f488b855e 0x1364269871e9293 0x1b7c4c486fc9297))) (q (q (w 0x1fe437e495b8e32 0x1f363e686f48ff3 0x25b626984d50e39 0x260e09b81310bdd) (w 0x16c036867b0025 0x261607b83868cf7 0x17da4c5c28b1231 0x4b43094991839a)) (q (w 0x18fa4ddc631136b 0x4d430449bd8262 0x1ad413887cc937f 0x2d605a86f68f9b) (w 0x22124e0c3411171 0x53428d48858902 0x9d407689c08a37 0x135426b86bc938b)))) (q (q (q (w 0x252e4a587249397 0x1c4a4dfc131137d 0xbbc41b40b5816a 0x1ac409b85f8906f) (w 0x1e643fa86bc93bf 0x1fd60e681b28f33 0x1b62507c1cd1455 0x1b0a508c6dd09b2)) (q (w 0x1e5e3cb872509b6 0x1b0a4ddc9bf1375 0x252a4dfc6470262 0x4b430a494b92da) (w 0x18fa514c6351427 0x16ea515c61f025a 0x185436a86830462 0x4b430c4a2d8dba))) (q (q (w 0x1bf426b86b4945f 0x28ee3d686349463 0x28ec17787ad0c7d 0x135425c4a3d870a) (w 0x17ca522c54b0db2 0x19fa524c5ff029a 0x146e4ae86b90a36 0xe6c1cf81dd0571)) (q (w 0x7861a581e09497 0x288a493c15b124d 0x1363a4888f009a 0x1b7c36b854b0811) (w 0x295e09a86189447 0x25664e589590d85 0x28724e5c05f0345 0x1caa52cc34b06a6))))) (q (q (q (q (w 0x19fa395c7930efe 0x4c435a4a5b8262 0x4c434b4a5d8c72 0x1fc436e4a5f8c5e) (w 0x7944b5821e8fe3 0x278e00f89e294c3 0x15e2264c4c91005 0x1332531c37907f2)) (q (w 0x12244184a658402 0x1db43f484310572 0x1226531876d0992 0x1326085837d1051) (w 0x132447a824d1051 0x1c8c26b86bf0216 0x262c32144c98912 0x1c8c26b86bf0992))) (q (q (w 0xdf441644898912 0x47c21882b88993 0xee40fc8a3e823f 0x218c2ce482d885a) (w 0x1ae41e7814d0166 0x19bc30986b30cfe 0x2cc11484ec94c7 0x189c4d686950e22)) (q (w 0x13b653184d70dde 0x2cc2cd857106c1 0x184c33f86b9079e 0x4e43034a638cde) (w 0x73453184d70c4e 0x7a400784ed0026 0x47c1be836503da 0x4e61d681d506f2)))) (q (q (q (w 0xbdc18a8043082d 0x1cc03a802b0016 0xd40f481ef02c2 0xb2409c81cf0396) (w 0x226c22283b907c6 0x1194401882d0892 0xae1be837908d2 0xba418f82c111dd)) (q (w 0x6940b989f5082e 0x15bc28f875f0346 0xd602f835f0ae6 0x1a2039c1330c2d) (w 0x3540448a01006a 0xde41b281cf0396 0x1aca01ac1b706fa 0xd72034c6ef09ae))) (q (q (w 0x26b438880758b12 0x19bc03a86b88113 0xd4034808909ae 0x24c421683e30892) (w 0x200c1d683650772 0x101c1778a30806b 0x2cc1af856f0fca 0x1aec358867f00eb)) (q (w 0x1d436f40898c26 0x135c38c86270d2a 0x27bc11f80690112 0xfcc51f83b70836) (w 0xeb423180351136 0xde408f837d06ca 0x19fa015c02b0656 0xd7a01ac69509ae))))))) (q (q (q (q (q (q (w 0x135c31340758a4e 0x135c35c40898c26 0xac2ea40d58e22 0x184c09985f68057) (w 0xae240802a823f 0xeaa09cc4810ba9 0x135c358402b8056 0xcac1b141618dbe)) (q (w 0x7e412584691402 0x166c2b882c9847e 0xbde16083ad079e 0x2bc01a82450111) (w 0xdcc1d54035817a 0x226244802b8056 0x208423f82f70959 0xb2425642f7874e))) (q (q (w 0xee409c42c98902 0x104c47982c8862b 0xadc1878309062a 0x58406a82c105ee) (w 0x11fc505406980d2 0x1a206ac4a9088a 0x247c06a83e307e6 0x22424483a90876)) (q (w 0x3563b9836280d3 0xe743b688030875 0x12a41fc876c82c3 0x5842f380688593) (w 0x2241d484890112 0x1b441998a3a8113 0x18f20b0c6cf0dbe 0x5844d682c10f5a)))) (q (q (q (w 0x247c1d542f78666 0x8fc4cb84ac862b 0x8fc4cb8a3e87f3 0x1400480c28877) (w 0x1226088808088cb 0x4aa276c2bb06c1 0x2440a3452781ca 0xd7c1b082190286)) (q (w 0x21bc2b8853107da 0x1364429874b09a2 0x15342eb86668123 0x135c13884d10e6a) (w 0x51e47e86b48287 0x259a0f8c1f113b1 0x184a2c4c2bb0f4a 0x1e4c1c5459b8266))) (q (q (w 0x87c0ab88b68ee7 0x1dd4405482d8442 0xf823bac9e108de 0xccc2bf480b82b2) (w 0x13ce3b184f29137 0xd8a06ac0d50255 0x13ac3b8821b0cda 0xeb446e86be8cdb)) (q (w 0x1f943b8840711fa 0x259a45bc57d0af6 0xeb4477c2bb07b6 0x3a42e648f386c6) (w 0xccc1c545cd81ee 0x11a445b86bf13b3 0x2bc26681fb0b9a 0xae430983510692))))) (q (q (q (q (w 0x106c21882ef1076 0x1acc2df84490d76 0xea41b286b10d6a 0x110c3f443498962) (w 0xd2617083a90692 0x281c03089910cc9 0x112420982e9062e 0xf3c1d786bb085a)) (q (w 0xd742b7875f0e76 0xccc35c866f0776 0x1a41f988030056 0x1ad435983490f2e) (w 0xea41b283e30d62 0xa4409686308057 0x128c1be84cd0c26 0xea4015879912b2))) (q (q (w 0xc5e24588308057 0xd264ac87990056 0xd241d0822f1375 0x8be4ac87990056) (w 0xd2624580f30959 0xe92251c12f0bed 0x3cc4dd80e3040e 0x1fa41d0876d05ca)) (q (w 0x121c35f40f38056 0xee42be85d50e76 0xfd441e86b90cde 0xe643b684c10c62) (w 0x1ac435a838d0742 0x3cc21586bb07c6 0x3ce01583ab045e 0x3dc34b80e50539)))) (q (q (q (w 0x1f0425642e58d6a 0x39407b869705ca 0x3cc3cb86b50056 0xf4c0e689a885cb) (w 0x257439d85f70cca 0x3542b7805b00c2 0xccc1f186b106c6 0x1ae435a86b300d2)) (q (w 0x3cc3cb83f30cde 0x2a406f43a5845e 0x2ac05780350c26 0xac35982e5074a) (w 0x19fa015c0f30f2e 0x2f401a83d310d2 0x15f41d2873b0156 0xac31887ad01d2))) (q (q (w 0xfcc19986b90cde 0x3cc361879700d2 0x1ad435983e3045e 0x115401a88f28057) (w 0x184c1be87fd095e 0x15ec3b887b9025a 0x1a41c98333070e 0x1acc36189590f2e)) (q (w 0x3ce01586b10d6a 0xac2bc837d1375 0x1112117c63101e6 0x2f43df42e58056) (w 0x25ac33f86bf0d2e 0xeb40b9823d0baa 0x4b4203840b0c26 0xe641c4857d0fca)))))) (q (q (q (q (q (w 0x80410284cd071a 0x106c21586bb05de 0x894117879905ca 0x3cc35886b50d66) (w 0x24fc33f422f8c62 0x2ac05e86b90cca 0xc7c48083af12ba 0xeb42ea88ef0d7e)) (q (w 0x15f43af87e5080e 0xe341cc84c10712 0x106c117802b0d66 0xb9421586bb05de) (w 0x1ac435a863101e6 0xd8c3ca84f4874b 0x119c35f8333090f 0x19942c489e90772))) (q (q (w 0x9ac14386970fce 0xbbc20d802b0d66 0x1ac435a842b0d76 0x16e4117821f0156) (w 0x18c407982e5074a 0xccc47784868adf 0x1214243c6bf077a 0x87c055856f099a)) (q (w 0xac35886b50d66 0xe942dc842b045e 0x15be31880f305ca 0x1ac435a84870d65) (w 0x16ac20344878056 0x237419583ad09ea 0x2f4243848508d2 0xe942dc856f0cfe)))) (q (q (q (w 0x106c21586bb05de 0x1ac435a86b305ca 0x26d2079c63101e6 0x3cc3cc84af06fa) (w 0x3ce0158631045e 0x2992117c48b0955 0x8bc18b83a1094a 0x8be07983a10056)) (q (w 0x2ac05e821f0cfd 0x13342428205090e 0xb9421582910b72 0x1acc1d0822f0f32) (w 0x1e74090422f81e6 0xea449882090416 0x12a2172c4af0956 0xd42438931040a))) (q (q (w 0x1e5c034844d05ca 0x1acc079822f12b2 0x1f0417240358056 0x39401589590f2e) (w 0x3a431880f70d2e 0x1332015c6b5006a 0xac1d08291053a 0x3dc07486970c62)) (q (w 0xae35a803501ca 0xeaa01ac7bb1285 0xebc38783f50aee 0xae419983bd0b52) (w 0x94c390840305de 0x94438e86fb0dba 0x122c242848f0dda 0xa4420d84cd08da))))) (q (q (q (q (w 0x137426d83a10fd2 0x4c432240698056 0xc5a117c4db01e7 0x4c401542519006) (w 0x1fa41d48348853b 0x28fc459863c85cb 0x18fc18b820106ca 0x106c21584c70986)) (q (w 0x18d431c863705ca 0x1a41178089053a 0x25443b6429d8056 0x130416442e5899e) (w 0xd26098863c8593 0x10c440182c904a1 0xac117829d05ca 0x4c4320422f80d2))) (q (q (w 0x1374034822f04a3 0x4c432340698056 0x8be034802b09ae 0x189a14ec75b0629) (w 0xa741be82c9826a 0x1e5c26e871f045e 0xae01584d700d2 0x2522034c30905f1)) (q (w 0x76403a42138426 0x8be09a86bc80eb 0x4a172c3f310f1 0xccc1c343a580da) (w 0x121e199836287eb 0x89411a82a70d61 0x123e367836f10de 0x282215fc2bf079d)))) (q (q (q (w 0x5140ac86830b5e 0x130605f82b08957 0x16bc05e88a10121 0x123c30a84c10d06) (w 0x103421e841f05e6 0x61c00586d70812 0x1b143698173030a 0x169c36e86d10c9e)) (q (w 0xeb40e181c5109e 0x1dac27584ab12c6 0x6fc33489270d9e 0xa6412d4091836e) (w 0x5cc048869b01ee 0x6fc33484ab035e 0x13ac0db86cf0da2 0x24642787650ed6))) (q (q (w 0x11b425984cb0dbd 0x240a0d7c26b0836 0x70e1db88e70732 0x1db431a80b11425) (w 0x1b6c1fd83a90742 0xe8431a80e91136 0xe3450886cf0da2 0xa6435840b1878e)) (q (w 0x10fc25f826b054a 0x1dfc36f838d036e 0x81450e41c5909e 0x1c4fa833b0796) (w 0x1e2c1e884f30026 0x177c03483ad0776 0xf1c1cf839b11e2 0x68c03282f485e7)))))))) (q (q (q (q (q (q (q (w 0xf3c0b9801305a2 0xba41d684170f16 0x1b6c1968389100e 0x58451d897d01d2) (w 0xe3436786d30c6a 0x1fec3a5855507ca 0xc1420d876f0ed6 0x16dc3eb854b083a)) (q (w 0x1b6450886d110da 0x1ac2032c6df0dba 0xb3c13588190cce 0xe7c1cd891f05e6) (w 0x1f5c20d854b00ca 0x1dfc2db8547038a 0x213c43687350ff6 0xf9405886df0ed6))) (q (q (w 0x1b6432786c50da6 0x1961c68a110dba 0x12fc36d841b11cd 0x284436e89eb0f22) (w 0x1caa058c6df071a 0x1b6c3f8833310c2 0x223c34142f38dbe 0xbd61c3895701ca)) (q (w 0x28740ea88730d05 0x125417a832b08d2 0x2914220846d0926 0x1b7436786d90a96) (w 0x220405142f59422 0x239c1db841b1042 0x2c413582f305ea 0x13ac3dc877f0b6e)))) (q (q (q (w 0x21b40e285710aaa 0x1b7c3a5876b109e 0x284436786d10db2 0xbb42a940b1871a) (w 0x15fc2aa832d0712 0x1b6c0e186d70e96 0x18d416780e91136 0x1b5405883a10eda)) (q (w 0x1b4436286d300ca 0xe3403c8a110d9e 0x18d44e286de80cb 0x154c167891f0eda) (w 0xe2436d832d05fa 0x3dc2aa889b0afe 0xe34032869b0e96 0x1b3c36886c50da6))) (q (q (w 0x1ac2032c0791422 0x1b5415184410122 0x159c3d7826b035e 0x28740ea81450d36) (w 0x2ac236821f0442 0x89434183610936 0x15c42e787fb0b6e 0x1dac436886f0ad2)) (q (w 0xcac36e83830e96 0x1b4436783330db6 0x9ac26686de8123 0x3dc44a8567096a) (w 0x87c50e81d50d36 0xd8424d80ab08da 0x15542e782250d06 0x1dac43785690ae2))))) (q (q (q (q (w 0xccc36d832b0e96 0x1ac2058c6d10d9e 0x24405841af8b5e 0x1b7416b82d905a2) (w 0x1a0c0ea88588123 0xeac1a88a1d08d2 0x1d2c2aa88950d36 0x1b3c19986db0656)) (q (w 0xe0450440b18da2 0xdbc3418a2d0462 0xb8444886dd0c2a 0xaec072869b0756) (w 0xd841c488950c6a 0x15c42aa84eb025a 0xdbc368874b0ed6 0x1b3c30a80af0dba))) (q (q (w 0x220c30a80b10572 0x154c17d82fd0606 0x1b14369832d0122 0x1e436e86cf0da2) (w 0x2c61b7889c8123 0x3d43a083470afd 0x158c28482e3058e 0x2ec1688553064e)) (q (w 0xd941af835d016e 0x185444183ab05f6 0x2443a585710162 0x1b14369807900ca) (w 0x1b3c36886d90c9e 0x18d2032ca110dba 0x4bc2fc4091825e 0x71645d89de8387)))) (q (q (q (w 0x18d2163c3931389 0x19430a81c3038a 0x19603285f90266 0x155447e81931309) (w 0x27a20c9c3330ae2 0x135436f41c3847e 0xb862a886b0838b 0xaa176c243048a)) (q (w 0x76442982f38492 0x8941768683017a 0x1b440c9874a85db 0xbd636786db0d36) (w 0x18540ea88fb1485 0x1ee405580af043e 0xccc032876b05ea 0xbf636886cf0db6))) (q (q (w 0xac26a87df0dbd 0x1b7a17ec6d905fa 0xbd401584d5121e 0x1b6417e8683017a) (w 0x1b3c36d82ed0d9e 0x1ac2176c69b00ca 0x92c30a81350492 0xa2c51442f580ca)) (q (w 0x32c17ec2f50546 0x19452782fc860b 0x1ac217ec2f505da 0x2702193c2fd026a) (w 0x11f436f82711132 0xc9c30a8a4306fa 0x1b4434d80f700ca 0x1ac401582f505da)))))) (q (q (q (q (q (w 0x92c25742ed85fa 0xbf609a861506fa 0x19418284c90c29 0xc1417e86b0860b) (w 0x2bc30a42fd80ca 0xc161b2837d11fa 0x24b451143278bd2 0xe062b8836286a3)) (q (w 0xf2e03288a305d9 0x27c132812d0b59 0xbb41e5892b08c6 0xf2e032837d0c2a) (w 0x213c2d3877f06a1 0x1b6436f84d50a96 0x19cc02d852686a3 0x27d405e86690e86))) (q (q (w 0xf440a281530d06 0x13443b587290ff6 0x13541a883b70daa 0x1434236845f0dbe) (w 0x19436c83cb095a 0xbb417e83ad07c6 0xdcc45343518d9e 0x12b423f813886e7)) (q (w 0x19417e835106e6 0x11b444c87c88273 0x1d2c2b88305095a 0x19436c86df09aa) (w 0x1b4436781390db6 0x122c03243518dae 0xac3a5437386a2 0xc143f985710797)))) (q (q (q (w 0xd441b984ad0752 0x1b6c36882ed00ca 0x200a182c6cf0272 0x122c25683a9120e) (w 0x19442382fc86a3 0xb342f0806885fb 0xbb4182835105fa 0xc9c256406980ca)) (q (w 0x1b7c26a806905db 0x1b4403286d906a2 0xc1436781390db6 0x1b44176806480d3) (w 0xbb636781390db6 0x1354176846d10f5 0x1b6c19986d90dbe 0x4e41d686d10d9e))) (q (q (w 0x194182835100d2 0x1a6098863480cb 0x10a2032c2f500c9 0xc7a09cc1f313ca) (w 0xbb63b0812b06b6 0xccc17ac459109d 0xe2c338842085fb 0xaf43c98391071e)) (q (w 0x168442785c90586 0x7ec234430585de 0xefc43d43278412 0x5042064351878a) (w 0xaa41824373827a 0xdcc19985a106a2 0xd46177884f0b4e 0x234c0b9896b001d))))) (q (q (q (q (w 0xa2c20e840b0546 0x22d41a886e90c6e 0xbbc42787930b4e 0x9244f0871686e7) (w 0x234c1518a010c3e 0x1eb431f828b1176 0x213c3a587930ae2 0x4aa1e8c6e70666)) (q (w 0x107e009840b80da 0x994210c18701ca 0x264c4f687f704c6 0x89412481f911fa) (w 0xa2c45d82a31402 0x19143ba86088853 0x10f61128249048e 0x9fc31781d914a9))) (q (q (w 0x2f421e82a304d6 0xd8a214c4290c5a 0x10f61c5812b063a 0x18bc10f80f70156) (w 0x234c151827f03f6 0xccc3d684290476 0x9fc51b852a8853 0x18dc01b869d03ca)) (q (w 0x1f0221fc23b11a6 0x2804151897b0842 0x10fc007827f1126 0x1e042b884eb0852) (w 0x1dac3b287930efe 0xdcc1e8884f0e96 0x96c3e384be86e7 0x2324398826b0d52)))) (q (q (q (w 0xe2438a862305d2 0x3a41c988b5025a 0x4a12dc8d30c86 0x4bc036881312be) (w 0x2f414980e90256 0xf8c15d83de87a3 0xdbc0fb870d06c2 0x9245048721028a)) (q (w 0x22ec1518623044a 0x2f41e886430516 0x15c4275825b0d22 0x1d943c9877f0f02) (w 0x1bac427874b0ed6 0x119a0fbc4b106e6 0xa8c182863d0376 0xd8c314863b0582))) (q (q (w 0x3f442787930f5a 0xc9a07ec74b0ae2 0x3f415181bb8656 0x176405080c281fb) (w 0x7a410f85e30f46 0x1e2409c82648143 0xb1c45c869d04d6 0x18dc0f480e90726)) (q (w 0x28437684d311a6 0x1f7c37740a18476 0x1e8c23d40a18142 0x1e3c13589eb0dda) (w 0x1bbc1c988d30c6e 0x18dc05086eb0fbe 0xbc04240a191a6 0x1d8c0f540c380e2))))))) (q (q (q (q (q (q (w 0x7340cd80c30016 0x66e50d86b3149a 0x1acc09882850c6d 0x3a0cdc19b04fe) (w 0x7340cd809d0eba 0x1acc13f88d48337 0x66e0cd8617026a 0x6640cd88cb0139)) (q (w 0xa9c120847a8337 0x3c06981cf0c6e 0x4d435940d3813a 0x44444142418a26) (w 0x1d5c0178a41010e 0x1f0410081f90ec6 0x90430b80d30336 0x96e28986b3149a))) (q (q (w 0x144c182c1310d65 0x20c024892286e7 0x247c44143d180a6 0x21418980310843) (w 0xf4403b44298106 0x20ea1e8c4290ec6 0x7c04380e10626 0x112421483d1005e)) (q (w 0x185c12d83730c6e 0x66e069819b0482 0x7c09083a901b9 0x1f0203ec02f00fa) (w 0x20ec441899d0222 0x1f4040824180aa 0x1f60548285005e 0x1d8c08b807f0481)))) (q (q (q (w 0x4d430b80a900fa 0x66c14285130d66 0xdcc31b407d81a6 0x284370407d80fa) (w 0x4aa007c00f00ff 0x19403681a30e9e 0x1f04072896b02e6 0x72433581b71402)) (q (w 0xa8c123807d1026 0x3e03f800f04fe 0x1ec06e407f860a 0x21b203dc99b022e) (w 0xa1403d40a1901e 0x1fc31b800f013a 0xea408c883a80f7 0x29403d807681a7))) (q (q (w 0x18dc09a86170016 0x1de00786b300fe 0x45a03dc39f0231 0x266c06e4119850a) (w 0x220c48f81150062 0x1ec069809d0232 0x4d430b800b014a 0x1fc31b800f0d66)) (q (w 0x29403d88828337 0xc404c80dc84b7 0x27412d891f022a 0x185c00580a501a6) (w 0x1acc03f8637026a 0x1dc0cd8a17001e 0x18dc00580a501a6 0x4d430b807d00fe))))) (q (q (q (q (w 0x46203bc00f0d66 0x27403f863700a6 0x18dc03b80a9001e 0x1acc09a861700fe) (w 0x25543724077801e 0x165c4d783df0d0a 0x21c03881d08133 0xbc03e80a58102)) (q (w 0x1acc09a861700ee 0x44c4414115801e 0x1fc31b811500aa 0x3c35981350c2e) (w 0x34c3e080e2822b 0x185c03b802f022a 0x3c359809d026a 0x29203bc07f0c6e))) (q (q (w 0xbc03e888300aa 0x1d8c35981350c2e 0x27403f863700ee 0x7c04040a5801e) (w 0x29450a811101ba 0x1acc09a8617005e 0x1fc31b80770ec6 0x19aa052c00f013a)) (q (w 0x6dc1be80d70132 0x16c03880230042 0x43c04080870756 0x185c01780a5021a) (w 0x1f403b8763026a 0x3c359809d0056 0x1aca007c07f0c6e 0x3c2fd81371176)))) (q (q (q (w 0x8c09786368047 0x17ec039800f0bf6 0x804253400f801e 0x1ce12486508047) (w 0x1de20e84d510a1 0xd3403ec09f0675 0x7b4233826508d6 0x266118873680ff)) (q (w 0x3140f6896f08d1 0x28617780a0813b 0x29613181870771 0x1a1a062c7ab09e9) (w 0x11bc19f40d791fa 0x43e1608854821b 0x28a088c27109fd 0x724409411588de))) (q (q (w 0x66e14789168233 0x87a12dc3cf0e15 0x1af2182c1e50402 0x55c31543138262) (w 0x8f442f433f860a 0xc140f28787105a 0xc160ab833f0ec6 0x1af219fc9cd13cd)) (q (w 0x88a1b9c601026e 0xc1618283d183ca 0x74a214c94d0f4d 0x10fe4cc81b500de) (w 0x8f4310823b045d 0xc4a22fc21d08b3 0x55c3b1864104fe 0x1ec40f2826908be)))))) (q (q (q (q (q (w 0xa1c2e587da84d3 0x1ddc31082350e6a 0xac12f871d08b2 0x97e13481850d7a) (w 0x5642f883b91045 0xc4e0c2818702a6 0x1164189827f04bd 0x188212fc269060a)) (q (w 0x79410e422f845e 0x8ba231c45908bf 0x55c00580bf067e 0x11640c2825f08c6) (w 0x1bda12fc269060a 0xd942a4426986a2 0xebc3b5810f0ff6 0x7c4005447b8582))) (q (q (w 0x116418289db0626 0x5644a789628627 0x2ac36c847b0e16 0xef412f8459060a) (w 0x1ba438983130e36 0x7c44f1800a8627 0xc4a0f8c305030e 0xcfa0f8c1f10056)) (q (w 0x2c10e89810412 0x116412f8305127a 0xc4c012845e8627 0x7c60f88459060a) (w 0x2602182c02b109d 0x7c40c28463107e 0x10320f8c45904be 0x4c435d425f9022)))) (q (q (q (w 0xf9c1b043138c7e 0x5143bc433f91fe 0x52c16a856487cf 0x18b4437856912ae) (w 0x4c4317815301b2 0x4ec0a2874b0ae2 0x11663b585cf0746 0x54c09580bd0cfd)) (q (w 0x118e318869701d2 0x118c09884590c89 0x68c3a8814502fe 0x134428f8729034a) (w 0x3cc360417f8056 0x3c0bf831281e7 0x3dc353417f94ba 0x218c26844598dee))) (q (q (w 0x11ee0ec884c88c7 0x169223ec1350bd9 0x11da247c87501ce 0x9c408884bb068e) (w 0x251223bc7350bae 0x1256354871502fa 0x134c38d80890e41 0xdec2c644a789aa)) (q (w 0x7044e544ab86ea 0x12d616084868383 0x1b0a022c30d0089 0x51c359430d826a) (w 0x1b0a260c6bf028f 0x1752261c71f037e 0x7a412a44c79042 0x136e1dd89b88993))))) (q (q (q (q (w 0x12be122837d095d 0x252a26ec1c9054d 0x71436c44f38fbe 0x8ec0b782a2838b) (w 0x129e253872289ff 0xa9a284c4d30db9 0x143612183e91082 0x73c2fc88d30121)) (q (w 0x1e6a048c0651026 0x80444745138042 0x1ac2293c1f3043e 0x1ca4095406980d2) (w 0x128c318452b8ae6 0x13cc01544a39306 0x120e15b848289e7 0x4322a4c23d0f89))) (q (q (w 0x1f8c015410d89a6 0x154e26a87c88a97 0x289a19bc2ad066d 0xbcc4a5456f89b2) (w 0x15de13f802a85e7 0x4522bcc4d90b75 0x135c088411589a6 0x135e015851a8223)) (q (w 0x108a000c0f70001 0xf344e1442384e6 0x1bec26986fc879b 0x181c26986048a37) (w 0x162614689088afb 0x24403688cb09e5 0x181c07e81f689e7 0x2ac03085fd0bf6)))) (q (q (q (w 0x1f7c15181fb043e 0x13cc048823b11a6 0x15e207ec05f1196 0x46407e41f786de) (w 0x1ab207ec091074a 0x19121d2c6ab09a6 0x146c07687f909a6 0xf9e0db83e681db)) (q (w 0x3f410082a709fe 0x4aa279c78f1196 0x87c055814509de 0x6dc11d80fd09fe) (w 0x1e3c0fd88cb1026 0x13cc2a583a501da 0x17d211dc8d30fbe 0xc9440d82c7025e))) (q (q (w 0x1f8c11d896d0122 0xdc30144ef91a6 0x206c192812f0bea 0x213c3b287930efe) (w 0x1f8c04888d309de 0xde08c823b12da 0x3f4409891109fd 0x25b407ec86d0ede)) (q (w 0xde01b80130476 0x1f7c11d894b01f9 0x41e681a681fb 0xd6c1c5400182fa) (w 0x1a7431780e90256 0xbbc18f82ef0002 0x3f408c80128003 0xdc3ef883481fb))))))))) (q (q (q (q (q (q (q (q (w 0x242a01bc8d301fa 0x1f7c26a80370f46 0x3f43d1885e81fb 0x190207ec0370216) (w 0x234c08cc64709aa 0x24207ec0fd0fbe 0x13fc4c0801300da 0xdc1f482430412)) (q (w 0x8244c080130ef2 0x6dc1f484ff028a 0x3f401b8243054e 0x24428680368123) (w 0x24608d89ba806f 0x48207ec7a112b5 0x10608481050082 0x41630882350d55))) (q (q (w 0x42636880f70d35 0x1bf211dc0410121 0x3dc4864243932a 0xf361778406864b) (w 0x596224840f02c9 0x1ab21f4c06d0db1 0x9e63d4862f04f2 0x104a020c0410235)) (q (w 0x1df2277c3ab11ca 0xeb41dd845b03aa 0x1d1c00544f3889a 0x1a2a27fc23d0a92) (w 0x1204424450d817a 0x5261f181488a97 0xd744ab89710a19 0x62421f458d86be)))) (q (q (q (w 0x1ae408786b0887f 0xc1c2c245a58056 0x16a62368552860f 0x290a2d5c1730141) (w 0x5cc20c45af848a 0x16fe1468a1a8b77 0x40a2e6c2c113a5 0x40e07181fd014e)) (q (w 0x18ba2ecc3a114b9 0x39407480f70f82 0x80c05580ea8bc3 0x178402d802b0752) (w 0x3222f4c5d90742 0x140048203047a 0xe842f4808100b2 0xeea2f4c3a9073a))) (q (q (w 0x10ac20c81d113d2 0x12542b884868bdb 0x4c17382bb0e96 0x17b421981cd0886) (w 0x10c064821d028a 0x16402281b7000a 0x2ac0158081010a 0xf9c0094043801e)) (q (w 0xfc037821d010e 0x16c00f800b0192 0x132c19d84690086 0x82c0fe80a70206) (w 0x17a407180e1040e 0xea41ce83990742 0x128c3b685d90056 0xc43b640438742))))) (q (q (q (q (w 0x10e02183a10946 0x10a022c9f70f85 0x16fc30640438252 0x2c44158a2900da) (w 0x15ec39487710256 0x3c1c683870b02 0xe8402180371402 0x164199882880b3)) (q (w 0x23b41d08043001e 0xa3415185e10492 0x23b2053c3a10086 0x29c234832b00b2) (w 0x7e41d080430bc2 0xa341518249040a 0x29e517863880b3 0x26ec1d0804300b2))) (q (q (w 0x190a021c3a10086 0x16652e81310326 0x2f412a81310c59 0xac3a580590156) (w 0x12ac1d54059801e 0x1142dc8059018a 0x297c015874b0aaa 0x166021800f1376)) (q (w 0x14ea062c37d0781 0x2f43f581d90cda 0x21c418b86c08193 0x1ae433783ad1076) (w 0x201433a8419085e 0x1644dd804305d2 0x6ec1c540e38d6a 0x5cc2aa87fb01c6)))) (q (q (q (w 0x1af4192874b0ed6 0x11401586b50d2e 0x38e135806500b2 0x21c2081c78105d9) (w 0x1bcc37d81938582 0x157c1b5869285db 0x2dc10f86890c96 0xd0c05580bd0176)) (q (w 0xd2218bc35d06c6 0xe2c2bf83170582 0xc963a585550ae2 0x1fec19282ed0ded) (w 0x290c1d683b70ed6 0x16e4242820108ce 0x194022800f0086 0x26ec01580e30376))) (q (q (w 0x6fc35d40e380b2 0x297405e872d0002 0x1f9409581a5034e 0x1d842aa851f09e2) (w 0x1d2c268886d0f02 0x1b4022802b001e 0x88c000868c8377 0x4ac52e80ab017a)) (q (w 0x147c27887e5028a 0x6ec3c087610aaa 0x1b43a584d110da 0x6022802b001e) (w 0x6b609581310359 0xa7c0ddc13101b1 0x6b402d81b1036e 0x1e042aa854d09ea)))))) (q (q (q (q (q (w 0x644009874b09a2 0x290c00485490002 0xc9c100832b0676 0x3c02185b9090a) (w 0x11344dd80450056 0x164241826b00ca 0x164021890901c6 0x10c21888828003)) (q (w 0x10c3f480011376 0x1660be890c8003 0x38e00080430b11 0xccc08388c70fa1) (w 0x4a60948000820f 0x28a40078107014d 0x1872083c1d90252 0x41c41441ad917a))) (q (q (w 0x1be2083c12901c6 0x97450281d905de 0x13e427e87650ebe 0x4c036817d0256) (w 0xf8400282bb125e 0x41c0d68a3512c6 0x401b8a01008a 0x38c1de81291452)) (q (w 0x18b2083c1291456 0x80630781ad825a 0x4a40008037020e 0x1fac3ee8942820f) (w 0x1c8212ec5bd0eca 0x1c6c245874b09b2 0xa3426784cd0856 0xa3627c878104ba)))) (q (q (q (w 0x114095867b1055 0x133424586fa864b 0x1fac4f6826b0462 0x80414686190df2) (w 0x1140078043020e 0x13ac27c876501c6 0x2804514832509f6 0x21fc0008129006e)) (q (w 0x4a443f41078252 0x974294821a851b 0x114021882903b2 0xdc500800f01c6) (w 0x41c0a281290002 0x80409480a7051a 0x600080370252 0x10408d89e50cfd))) (q (q (w 0x1334102820b0546 0x10c09a85b90522 0x25c08d40a78002 0x814105821f0082) (w 0x183c2dc8291099a 0x29e0008043014e 0x294a071c3b110f5 0x4d431241078086)) (q (w 0x2100c6c10253 0x4d435f4107820e 0x214c0ec825d8c46 0x27f410a828d8056) (w 0x10c0cd8107014e 0x12941d542158002 0x10c14782a3099a 0x27f4112828c851f))))) (q (q (q (q (w 0xd261148622864b 0x8a630c82290d69 0x16f4114894304b9 0x11b44fe8305051a) (w 0xa3c08380a7001e 0xd221ccc001042a 0x15c411484c111fa 0x12b41b2874b051a)) (q (w 0xa3c0158399064a 0x29c4fe8107042a 0x1a5a053c001001e 0x66c0538611026a) (w 0x220a053c0010086 0x48402b810780aa 0x15e00080a70086 0x66e33f81370be5))) (q (q (w 0x85635a81370bf9 0x29c14880a900ad 0x10c42e40018002 0x6fc39940578002) (w 0x5144d8821d09ae 0x220c31040a7832a 0x147c05386bd026a 0xa8c01584d10026)) (q (w 0x8140b98187081e 0xa1c21784cd04c6 0x402187e90b72 0x1c4a053c06500ae) (w 0xe2a114c6f70142 0x226c19982c1062e 0x28437387150e12 0x1d2c2b883050f26)))) (q (q (q (w 0x168c37a40a18056 0x28437086f905da 0x100407288790452 0x16e4159817313e2) (w 0x106c2198205107e 0x1fec1de84cf099a 0x4143802b0ed6 0x15c03280a70086)) (q (w 0x1fcc14189148143 0x28600080430142 0x29e3ab82050f19 0x405380430b71) (w 0x29e02184cd0142 0x28402182531105 0x1b4417e86da8453 0x20fc000428d8d9e))) (q (q (w 0x1862147c043099a 0x1b8435a86fb0a1e 0x274430f42918056 0x1c5c37387151152) (w 0x106c2d5828e85db 0x172c14882ed099e 0x10c266846d0e6a 0xac3a585710452)) (q (w 0x1852147c057014e 0x1b3c36d86dd104a 0x15c41148291051e 0xac39a874b0b96) (w 0x10c266846d014e 0x220c4dd405780ae 0x15c1418289014f 0x10c05082530002))))))) (q (q (q (q (q (q (w 0x15e02180a10fc2 0x5fa050c2870001 0xf344de417f844a 0x1dca114c86d0fca) (w 0xbbc18283cb0206 0x284484425380da 0x1bca021c04300ae 0x1bec37a86e10b9a)) (q (w 0x226c46282f480af 0xd4437440a18666 0x1b6438d86f70e26 0xa0e01584c3037e) (w 0xf52143c245143d 0x25d20a8c2c502a2 0xebc35142898492 0x25cc346428f8d4a))) (q (q (w 0x10ac2c5894685db 0x159c3ec890c85fb 0x81e103811c862f 0xc9601b80c10b35) (w 0x1bc438289c70dc5 0x18921a4c3c5077e 0x1bb439086fb13a2 0xe762b8835e8733)) (q (w 0x149a1d0c23d09ed 0x208c20a809f0136 0x81409c409f83e6 0x23842c241398012) (w 0x18fc1d688cf106e 0xf8c31e896907ba 0x12744ea836b06ce 0x173c319863b0e6e)))) (q (q (q (w 0x170c49043bf8ed6 0xdac24983210aae 0x11d4234832b12ae 0x8640a283bf08da) (w 0x153429885cf0ee2 0xc14268876b0efe 0x18a431d86310056 0x21cc0ea80bd0c66)) (q (w 0x21b42db83050b4e 0xefe01584d10a62 0xedc43788d10451 0x43c1df863d0c82) (w 0xa4c01580bd0456 0x8f400e4229875a 0x210c114862d003b 0xd941be892b01e6))) (q (q (w 0x297402189bf000e 0xa4c09889bb0c6a 0x1cdc1a184b88453 0xa7c455855708ea) (w 0xfac39a85d70a8e 0xf0639a85b30882 0x366112815301b1 0x54e119849902d9)) (q (w 0x18b20b6c0c1112d 0x9cc31880371442 0x18a431d862f04f2 0x227c24e42738962) (w 0x9f21e2c46f09b2 0xf140a98273049e 0x109c21285570a86 0x27ac08a85b30bae))))) (q (q (q (q (w 0x18cc314863b0e6a 0x18e20a9c46f09b2 0x164c1d8887b0662 0x454213889f09d2) (w 0x136431986290c76 0x126c0b8846f0aa6 0x11bc3a084d9093e 0x9ce32284d90e7e)) (q (w 0xb5c0a983670c6d 0x136413987350b96 0xe442ab41538c8a 0xfb44558639071e) (w 0x18ec25b829507d6 0xbda139c6330c52 0xacc2d082bb10fa 0xeb420985df05d2))) (q (q (w 0x18e431b833310f6 0x1d2c2aa843900ca 0x18fc20d864509b2 0x12c413980770976) (w 0x54c26c87350bae 0x176a139c64508de 0xd8c43d858f0582 0xe441a8833311fa)) (q (w 0x19431c8637017a 0x9cc31880370c5a 0x11bc21c86330c76 0x13643a5857102a6) (w 0xccc03a41538c8a 0x164423980e280eb 0xbc417784e50abe 0x9ce0f4841481c7)))) (q (q (q (w 0x4f40a089c30cad 0xa562e3847684fb 0x102406385c3089e 0x1dc50187e5083a) (w 0x170c14a42f784e2 0x21d407b8394852b 0xa542c381d90fd6 0x9c426884f10b86)) (q (w 0x110214ac1110606 0x31c17b844f0a42 0x280c3f285b70812 0xc0c1388077068e) (w 0x5e2063c41d0222 0x89c18180c705b2 0x280c2db85450882 0x1dc1a384d10a9a))) (q (q (w 0xa5420e811104e2 0x25b438386cd0cba 0x9c403b83470872 0x1aac38b841d0222) (w 0x246c1c78988818f 0xb041d985910ab2 0x1c14365865b0586 0xcb419a833882f3)) (q (w 0xc8c0bc85a1063e 0x1bac17788370642 0x1c14365865b00ca 0x1f943a585550ec2) (w 0x1c8c38d84a710da 0xe3c19685c882f3 0xa562508720844f 0x10c07284a701d5)))))) (q (q (q (q (q (w 0x1a440568829101a 0x1b6c0368623006e 0x2b639888150cee 0x60568001094d) (w 0x214a17bc0bd0dd5 0x6943ec83170602 0xc06268851f0346 0x9ac11283170431)) (q (w 0xc040db82a5054e 0x1a42152c4d10a62 0xa92153c03705ee 0x1a4438286cb00da) (w 0x1aa407b82a7006e 0x2b433b86db0df2 0x2b612e80018002 0xeac1b2837d0529))) (q (q (w 0x106c1f184bf071a 0xa6438d84490896 0x173c33b81b7037e 0xac427877f0ed6) (w 0x1afc05680430e46 0xe84348425d8002 0x2c43980ab005e 0x39408081d50256)) (q (w 0x5cc1338263126e 0x15140d1826b0d52 0x190c301825d053e 0x1bac098813700da) (w 0x19dc02186db0e46 0x1d2c3c080ad0d7e 0x21b43b7876b09d6 0x401587350a8e)))) (q (q (q (w 0x126427683de8203 0xe3c333425d87c6 0x97422083230e72 0x88405589250776) (w 0x1b2c32d822b0d22 0x1d2c2b886bf0e0a 0x151c427877f0b6e 0x5cc39182250e6a)) (q (w 0x6940b481450346 0x21b43b7867700da 0x5a638d80010056 0x290c23688990979) (w 0x1c540b4872106fa 0xac427877f02f2 0x40414d8297044a 0x2b437c80010d7e))) (q (q (w 0x1bac02187230db6 0x9761be829c82d3 0x4ac07b81e50d51 0x1a4410e82210156) (w 0x5a412e87210456 0x1b432181a5028a 0xa6c37c86db0262 0x1e0405686bf0cee)) (q (w 0xac436876f0e96 0x608082250002 0x5c416d849907e1 0x4060c3883e815b) (w 0x139c2ab82fb0869 0x73416182bd0892 0xbbc0bc8227063e 0x1c14365865b0e2a))))) (q (q (q (q (w 0x1b6c37c87230002 0x129c436875f0dd6 0xa1449441698086 0x3d409286a902d2) (w 0x407280f701e2 0x180c09886430df2 0xd9418a4169826e 0x159442a82cf02f3)) (q (w 0xe4175831d00d6 0x5a41c383890256 0x1c1432d81310c86 0x1e4c37586db0df2) (w 0x129c3a58781109e 0x257c40942278086 0x603c80010d7e 0x155c15e82d710a9))) (q (q (w 0x4113838f0722 0x49c035806709ce 0x1c8c38286cb0cb6 0x129c37586db0df2) (w 0x9c41a040018086 0x1c8c15886a904aa 0xdc35f8043094e 0x2bc05e86230d22)) (q (w 0x1bac000812b0156 0x10c253874b0f02 0x190c45d86be8003 0x180c42b812f026e) (w 0xcd405b843c80d7 0x1be4035800100f3 0x1dac3b886eb0db6 0x1d2c3c0884f0f26)))) (q (q (q (w 0x2032000c043094e 0x1aa435f828114a2 0x3a407b81690c86 0x637c800101ca) (w 0x1ae12480230545 0x61c0f2896b13d1 0x11e02387d282d3 0x27a43be823d08c9)) (q (w 0x3dc29541878016 0x11a41b786b50982 0x184c11f82050d82 0x61c04d80bf0d66) (w 0x5a434b87a700b6 0x1df405589e9006e 0x174c1c68090830f 0x1acc30986b501ee))) (q (q (w 0x5bc360882f0002 0x2fc049823f040a 0x624005809b012e 0x5a434b8159030e) (w 0x2464f4877d006e 0x8fc360836f10dd 0xf7c30986b307c6 0x89404880270182)) (q (w 0xdc015877d13d2 0xac437409182b2 0x73419285f68127 0x65c2714187806e) (w 0x13c4077844104ae 0x1cd4268884d0b66 0x24c11b81870d7a 0x6dc1ef817307c6)))))))) (q (q (q (q (q (q (w 0x344bf802713c6 0x193401584790016 0x1a5c0ac86b70d5e 0xdc0b4809103aa) (w 0x61e0f380908127 0x61c23c84650125 0x115a049c0cb02b2 0x83c22082570966)) (q (w 0x235c2d984f10b7a 0x213439a84d1109e 0xf840b983e3075a 0x3401389e307be) (w 0x1af421f81b70016 0x11e411f843b0172 0xac04986c1030e 0x5641e386af0c9a))) (q (q (w 0x2440ea86970806 0x24e01b81690002 0xd941b783f90d81 0xdc35981590126) (w 0xdc0c386648127 0x123c08b86308173 0x16c023803f0d86 0x62421f87a71186)) (q (w 0x2c0fd81fd0156 0x56405c81ff08f2 0x5b404881d50d2e 0x19940b480930c26) (w 0x7a4048403f806e 0xfe01b8665007e 0x11e01f80490321 0x11c497800512c5)))) (q (q (q (w 0x199401f83bd02b2 0x552023c1e5006e 0x1260c2800b02de 0x26640e6823d023d) (w 0x9c02489b10322 0x202c023877d13d2 0x19940ac803f077a 0x11c0e14027806e)) (q (w 0x9e01380370cca 0xfc1de842912c5 0xdc3328159004e 0x15c44d98360804f) (w 0x1acc1b7874b10de 0x8f411f86130d82 0x1df44f480ab044a 0xdc332802b03d2))) (q (q (w 0x3dc095403f804e 0x6b41b28098808f 0x11bc03b4049806e 0x2461d7883680b7) (w 0x1a3a049c9650001 0x1bea05cc6210166 0xd8c199861906de 0x93447a411786c2)) (q (w 0x3520aac37d0056 0xccc16080f700da 0xdc00786d71402 0x1bd44fd87090056) (w 0x22422683bd02aa 0x1c4c01580370332 0x134c02187bc82ab 0x66435281550a2a))))) (q (q (q (q (w 0x134c144871682d3 0xac0b480430e32 0x1354021871882d3 0x25ec015416982d2) (w 0x142436f416d82e6 0x61e47a802a830b 0xdc34a84d50d1d 0x75c34d41978056)) (q (w 0x16720d6c52d0e76 0xb40a882c50032 0x237c0bb85f500ba 0x86c112822d03b6) (w 0xac05981ad0432 0x5340be86990d42 0x9341be81868033 0x22401580190c22))) (q (q (w 0x3c0be86a3074a 0x11341de89fb051e 0xe9426a86a70112 0x10c0b689ff0f7a) (w 0x5f40cc802b006e 0x134c312401982d2 0x1c9c33c402d8c4e 0x134c349405d8e8a)) (q (w 0x135431341518d2a 0x5b617982a282d3 0x5420bec8150055 0x20a8c02b006e) (w 0x134c387418792c2 0x204c01541ad8e22 0xa2c097863c8387 0xef44fd82490546)))) (q (q (q (w 0xac01b8089089a 0x27ec52481db8332 0xdc044844d077a 0xac0e181cf0332) (w 0xa2c097862c83cb 0x7940a682490546 0x27ec0e181cf1492 0xdc044844d077a)) (q (w 0x1a0a0f2c1990056 0xbb4206868705de 0x22401580370d1a 0x5544ba86a483cf) (w 0xaa0aac02b0492 0x22402e83e300d6 0x1740ed85fe80bb 0x145c2d381e702aa))) (q (q (w 0xef44fd81e50342 0x66401b8089089a 0x70c0e781b70872 0x1d5a02ec0190056) (w 0x1ae0be81990aee 0x4aa0aac46b0001 0x146c0a880f7017a 0x68c28e8781001e)) (q (w 0x15f400c81b700c6 0xe9401581c3039e 0x1740c2805d00d6 0x135438940198086) (w 0x135437b405d8e32 0xeb4229815480c7 0x2cc0b4406b8656 0x65c01580370172)))))) (q (q (q (q (q (w 0x6e403681c48173 0x39c17982a304d6 0x64021805d0056 0x5b202ec1c3036e) (w 0x1ab40aac02b0aee 0x5a600c804300ba 0x135402e81550d4d 0x17600c804302d2)) (q (w 0x46401582f31225 0x6600c804300ba 0x17635384d50d59 0x1f3a031c0630df9) (w 0x3ec07c817509ca 0x96412b89430296 0x13c42de826b0436 0x50415782a30a62))) (q (q (w 0x170411285730ad6 0x764015807511fa 0x3dc45f803480eb 0xd9401582a304d6) (w 0x2e4179819700ea 0xde41db83fc806b 0xac03985e70a96 0x18c00c80350002)) (q (w 0xd40aa805c806b 0x136a01ac043001e 0x9fc01183f30886 0x66412488130546) (w 0x224226802b0032 0x7e41504023806a 0x263c221834d08ce 0xdc1db833d0bbe)))) (q (q (q (w 0xd600c81990056 0xac28f85310421 0x73c099857c80bb 0x10c016894b1026) (w 0xe72011c02b0046 0x10c4a5402d8656 0x26dc03a800080c7 0x6641b28731074a)) (q (w 0x146c01580190046 0x1d60218151017a 0x3dc2e289f90255 0x1d41d54089817a) (w 0x15dc4494075801e 0xccc00740b98056 0x1fac29f8555070e 0x9ac07689b70002))) (q (q (w 0x5440cc88931176 0x6428d80b9074a 0xac03a838d0086 0xeb406440758046) (w 0x22ec076808904d6 0xac05c83a51126 0x428d833302a2 0x614007806d006a)) (q (w 0x8c00c8075085a 0x200cc04300c6 0xccc1d680359086 0x167406a81d70656) (w 0xe94036805d01ee 0x61416080bd029a 0x5440d680b90a36 0x8c00c8043001e))))) (q (w 0x66015802309c2 0xaa011c06d008d 0x10c4a580478f66 0x46202ec0190026) (w 0x165402e4063825a 0x17448c804305e6 0x758056 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,27202970889757340920266758),(7,86),(9,1425454),(10,1094503917570801798),(12,1056815),(14,12282175623),(17,10551947481162623344662),(19,1089998115698114606),(21,1572993),(22,1932160244524965910),(25,6789090952341408055430),(26,15168323698),(27,1581239),(31,127005874454574),(32,8117414171427267051666),(33,253),(34,12483526683),(35,16174669953),(36,65591346859938003349831705),(37,129207784038539),(38,8965964399369407144070),(43,886440030163260501476472733775),(44,4722848401019082498074),(45,4612231017211802509372),(46,2031745),(47,9664061455),(49,1135039057962737689),(50,1966158),(52,12886179918),(53,97863179329587),(57,136905507012801),(58,16107896961),(59,563013732679901244),(60,856757880895007686586643202067),(61,923324245609709713),(62,14228807835),(63,16309305531),(69,136905573802137),(70,34456821090471478885957638),(72,896306371617738378730550288463),(73,1058472919313989746),(76,4722911482202137485337),(78,1099011914573775035),(79,133605830910135),(80,465521976776258930930501771351),(81,576529479565672540),(82,8486524694388450672815),(83,120959970836636),(86,277330306792439746886575341625),(88,1540297598853333017),(90,104580938887724695827374139),(97,792729751953481863),(98,1121528813870055577),(99,614088988508747883508341940279),(105,8006594077804106776721),(107,103369872709855966212309014),(108,614091708628920171944114331676),(109,203417369329699),(113,95792390568091402064855578647472985836203183930753030),(117,70370489188366),(119,14351864159359312551942),(121,136352328024184),(126,12766281934768450797660),(128,134705946517679),(129,129660504260980009196535822),(130,9150422813657874776121),(131,990878239953133709),(132,12482887707),(134,37783396492986989851140125),(135,4722830402015615115286),(136,563009333223759931),(138,563016481593196636),(139,103372307846721725492936726),(143,105563317993536),(148,136349643374657),(156,9039999073643750711443),(161,20771641885506027784754795814830170146),(163,12618437700773613142038),(164,1612416770911297606),(169,9150287690829002579996),(176,1558384020005216334),(177,126455515504777),(178,72846451637448772345528495),(179,1058442681200550027),(183,12685074598),(187,264949393987743655112111964166),(188,13423059033),(189,1558366973212573755),(191,337600488032502185956237463173409823645710),(192,11585037196439035527179),(193,1094503917571121322),(195,124257230536818),(201,108203325476538538166771791),(202,11142698173774585741350),(205,105565331259446),(206,3288653839),(215,1116998272918601785),(221,1116992773615525945),(222,1080959577744744497),(224,11142914389993918423082),(225,1441921),(227,972878135363313800),(235,108202661326189092844003375),(238,1135039612953878729),(239,1378133375436873746),(240,133605495578802),(241,136905506840755),(245,103366643630227),(248,1080966727188471920),(251,4464621029226292117529),(256,136352327991416),(257,118757524684936),(259,990878240020275340),(265,1116998272919207993),(266,12886081626),(276,8966094986712948858945),(279,131954281480304),(285,66498004475307903805456530),(288,6899789432831240937608),(289,1135035757279961163),(296,131951865233473),(297,58032387354609374378450970),(301,108207716328554185647472710),(303,576519582752784426),(304,842273747042017419),(308,594249909095414194049538252879),(310,9150404794861318774800),(311,6936818045460759527558),(313,133605830877330),(316,1135009371148263485),(318,1630431714076123171),(321,623994928667409446865096548399),(323,1121523313090437255),(324,16711688379),(326,1089941486353104946),(328,13873068541700488462426),(351,13208337187768711700553),(355,8965694149300729634845),(356,138548666662977),(358,9298240006267967611082),(368,12886147150),(369,14351864145614343323654),(370,1121528813870399688),(378,576524531696025650),(382,1139543212648317149),(386,3408064),(387,269901155141203033518137425948),(389,129207784546474),(390,138551351017497),(392,995408227322675336),(393,128655746629738),(394,14497153181),(397,104584701487576381735501911),(403,16309174461),(411,2332724718724998253256490438705158),(414,1044962122311057582),(415,12618392664777339625542),(420,24832262245),(422,133605831123122),(423,995412625906122888),(424,38690238431659348105814095),(426,13208332681419566997542),(427,106115422945437),(441,131954281414768),(443,136903761952921),(447,136905372786904),(448,1932092074401251350),(460,12618689972176029679704),(462,1932092624492707862),(465,1693423836756484184),(472,194620672491619),(473,194621209362531),(474,194621209395299),(479,330786365283416444221007140357414354083868),(480,11693407059937574635498351071363698453276128509986),(485,3506368),(488,102816619479190),(492,128106460790951),(500,131948911910927),(503,7627077366491404415415201427030088),(506,12765664863547799822362),(508,136903694672038),(514,8458081755156015649691427482067026),(517,1288072927291588630),(522,133605830836370),(527,1288125156241391638),(528,112163609092249),(529,114852675792886373519155245),(543,8855495606857878519947),(547,12483518599),(556,131953878499355),(558,1094498966547349654),(559,102816686727334),(561,576490992228941846),(572,12282282134),(573,4722884429266077171738),(574,83572547919888),(580,8154168030943002083464),(593,12886179984),(599,136904768413849),(602,103367400792108542871592982),(609,9298239982621621100591),(610,132506923630797),(611,134156727894237),(612,133602944950422),(616,3539072),(622,106115221545105),(623,1396207697397170198),(625,1747451633954258978),(626,14942159955973048975366),(627,15089733908562725388294),(629,3449143),(631,129758144512216),(632,3547451),(633,111834013960417611940257874),(639,100617059246218),(640,133606435250386),(641,213862125977699),(642,1805998429110075426),(643,3187043),(645,3285347),(646,1035927976699158551),(648,1540294300318351379),(649,1094477526070321287),(652,166029410197518),(655,3547439),(659,1094477526070411414),(663,16624574905800796888285198),(664,3547447),(666,247607352773361932021327478808),(667,8966135534505979953305),(668,136905506881689),(670,133603280773274),(672,14020088512500852293692),(674,11806479192865622130736),(676,12282175635),(677,16712098018),(678,3547457),(679,3285353),(680,10201186369),(682,3514715),(683,15052993570294320398402),(684,14942313105852063088706),(685,16443203738),(686,129207784259722),(688,1288072925882269707),(690,2028466291749516060052333485178886),(691,576493741612089370),(692,576509136654090295),(694,1090000867430719627),(695,7627097172625338603273428251639856),(696,3514711),(700,544997684231733304),(703,576511335945879578),(706,247616118703174372530829410332),(710,12618608874393092939858),(715,136355549880537),(716,1288072925882269703),(720,38688983926947801589170246),(722,8486367013419199496214),(723,3416427),(724,1103450635766685788),(726,103916398821404),(727,136905573720217),(728,75264635322574957228515506),(730,13651153631026661179442),(733,129207784521771),(734,3416435),(737,15089945614032249954338),(743,3449209),(744,132505983885488),(746,134156727894228),(750,91279249576271795492012046),(751,129758144512204),(753,101167352135815),(754,133606368133330),(755,136905506881729),(757,74962367014719950362878150),(804,38689869442725882091987023),(817,12618036865563303231567),(819,4237577169922119083631047376055497164277121058),(823,126456722677824),(826,1094503917571096746),(916,3547423),(919,1094503917638443206),(920,12953542809),(922,3383424),(923,576527280542253112),(924,309519165997517732023195992098),(925,3481959),(926,4722884455657577693222),(929,1058448728514674830),(931,828762948495417479),(932,1094478076094898346),(933,3506304),(934,2351232),(937,1044962120431952007),(938,1094477525801844870),(940,1062978716488294539),(941,136905372664009),(943,3481935),(944,3514703),(945,102814874558598),(946,3416379),(947,102258474082319),(948,136904701575369),(949,3440768),(951,3481903),(952,3449175),(957,1396214296614469687),(959,3416445),(960,3514655),(961,14315123807345938333762),(962,136905506881720),(965,1062978718233223343),(969,3416411),(975,1135039057694302232),(976,138550948364315),(978,1044962120432017583),(982,1558314196654506013),(983,13208413754460270542886),(985,16174817455),(986,8633918497494601515146),(987,16174096433),(988,3449203),(992,12550873242),(997,16175136877),(998,940906974040006873023993561147),(1002,136904768413846),(1008,139104396075228),(1010,3481963),(1014,16443203767),(1015,1612416766616289350),(1016,1135043461780512846),(1018,1085463728604979342),(1019,1116994972370542650),(1021,3449191),(1023,1080969473349509184),(1024,1117025214578606280),(1028,16712007896),(1029,1040455772025577647),(1033,1581232),(1035,1035911485299933273),(1038,1094477526070509718),(1039,8966176068551893532811),(1040,133605831188693),(1043,563016481593032760),(1047,1099011915513651410),(1049,1135039612953886941),(1051,109412398870107956041179215),(1052,940873120095320660024565923891),(1053,14564294809),(1057,16309305554),(1058,136905506963639),(1060,136905574211810),(1061,8670987639222433071242),(1062,576493191252230170),(1063,3408000),(1065,576491542320398358),(1066,576509136654090262),(1069,1802329),(1074,1135039063265132748),(1075,1035929081647349934),(1077,103371643597287042329468950),(1078,3473536),(1079,576527279736946744),(1080,13208413754460270772294),(1081,1396163716999209010),(1083,1094503917638443208),(1084,127558852821192),(1085,576524531696156754),(1086,9150666051479267770566),(1089,14765621401),(1090,1121529914053157080),(1091,136905506881719),(1092,8523413684433464967302),(1093,32040297801453765893636102),(1094,108207457556220447719874639),(1096,102816619405466),(1097,12953551001),(1098,1558296054712582203),(1099,100617059221639),(1100,1769565),(1101,4722884447410435317786),(1103,309521583996843522005056110626),(1105,136905506832571),(1106,16617195862012035674647215093927985158),(1108,1053925883809448025),(1109,123617277192009961460531234),(1110,16617195862012337906097615151594356742),(1111,16617114724944771795730637837180223498),(1112,14564352151),(1114,12765709907790410670109),(1116,601692661014597148005957599258),(1117,12953297049),(1120,13208337187768711700559),(1126,116008678514822),(1132,103375480398456633684475911),(1133,1094504467595583690),(1135,132504104665233),(1137,127008761258150),(1139,1094504467595583709),(1140,12550750362),(1141,15906570445),(1142,136349912072312),(1144,1058449279075721355),(1147,2007233),(1148,1094477525197996179),(1150,12618090910408166268950),(1151,12618090910408166268998),(1154,1414224295265525786),(1161,12953518237),(1164,16711688380),(1165,14942272563556993163270),(1166,16711876801),(1167,14832697501),(1170,1135039063265132714),(1173,14564352146),(1177,132506721837201),(1178,76171292834334579537576138),(1180,7526974223339490459784),(1181,1121528813870399705),(1182,98416425255046),(1183,1040432681274695830),(1184,1040450824424702118),(1186,576487143736950822),(1190,127008760782983),(1193,792711608869969935),(1194,4722830383871055749134),(1195,1540279456911474743),(1198,105557411618831),(1201,127008760971398),(1202,1094503917571063974),(1203,1035933472713662528),(1205,12550873258),(1207,14832787602),(1211,2028466291749516073564784185065478),(1212,1058470169796796554),(1214,138553297805468),(1218,1558296054712647739),(1219,7969898747490334834833),(1220,12765628834750780792858),(1221,16711688349),(1222,116562394153159),(1225,1116992773347287094),(1227,134702523932838),(1230,972878685119127688),(1231,100059182391311),(1232,1121508467938631816),(1233,9150634525729301405844),(1234,1053944579198673062),(1235,13208337187767973437478),(1237,224308023345251),(1238,1135033558256771143),(1239,101167351849095),(1244,1062978719843827886),(1245,12886179992),(1247,138551351279740),(1252,122106119917489474559557661),(1255,9150404784419448447030),(1259,102816619511962),(1260,12765664862997775466522),(1261,1094477526137757831),(1262,842274297670328455),(1263,12886081614),(1268,1040432681274720431),(1269,563016481593065532),(1270,11437499272096421175318),(1273,576504187979350030),(1280,12215058455),(1282,1504245711217672239),(1283,12322888959833657655343),(1284,1396163716999208998),(1286,138554573168781),(1287,1085494517279613073),(1292,126454038577217),(1294,1099011913835569335),(1295,1040432681274515591),(1298,63145794043468081231188187460934246448),(1305,1058470169058599051),(1308,824255500577259655),(1310,104580717175522187203534930),(1312,132506923409584),(1315,8892389117549044465840),(1317,9298244509318174711965),(1323,10201284673),(1324,1094496219781619895),(1325,105565330522141),(1326,12886179930),(1328,102816619511958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d400c80470025 0xac1458062808f 0x174023837d0f3e 0x4c0e589190086) (w 0x70c02e802b0032 0x2015c74d0033 0xb1c35a404791f2 0x6431880430d86)) (q (w 0x15fc2eb883880bb 0x18e00c87350ace 0x9d407386b50726 0x431880430d86) (w 0x9143c2405d80ba 0xcac451407586fa 0x297407483930afe 0x1740218697137e))) (q (q (w 0x131a044c0190c62 0xeb41d5838d0b52 0x6443687e5106e 0xf8c460863c8173) (w 0x212425483ad076e 0x75c31640c986fa 0x1d431e83ad0026 0x9e447384ef0f16)) (q (w 0xe9c25e830f0612 0x11b423f83ab071a 0x175c05c863f0192 0x29743b587350ff6) (w 0x94431a8043137e 0x26ec1be80890262 0x24e203ac019001e 0xbc15b834f003e)))) (q (q (q (w 0xe9c00f83108113 0x22601780890406 0x9440dd83bf0c59 0x26fc03a80f30262) (w 0x18fa064c0650086 0x19409882510172 0x18c445a86ba81ab 0x26fc427879301aa)) (q (w 0x640328a5d0086 0x2c04483aa81ab 0x2264dd84a30086 0xe22073c4c91375) (w 0xe4c05e80eb0632 0x324318867f01d2 0x213c3c98065001e 0x3b600c8043137e))) (q (q (w 0x62c0c48045083d 0x105c475843681f3 0x19407380ab01f2 0x10c3a5878101aa) (w 0x39e00c8a5d01da 0x207c02288990711 0x3b407382e9009e 0x35452e884f0f26)) (q (w 0x4e4076404f8032 0x11a445c826b04ca 0x1a5c2bf87550656 0x18c402e80e90726) (w 0x1c52e8043137e 0x39e00c804f0112 0xeb41db81930c79 0x7d405f87fb08ba))))) (q (q (q (q (w 0x94406a80c90ed6 0x13c04480e70262 0x3c03a80f300d2 0xf02027c0191376) (w 0x15bc39b83ed0966 0x1dac2e78299052e 0x22600c87350b66 0xa7c11987391449)) (q (w 0xe3c2ab85c30032 0x175c19180890cce 0x18d439a85470b66 0x94431486330c76) (w 0x1592044c0190262 0x3ac16880110072 0x287433f80bd0ad2 0xcac35b864d08da))) (q (q (w 0x227c24d40118032 0x1e4c1c480110146 0x1dac427832d0b9e 0x3a41c986970afe) (w 0x1934357805d0d7a 0xbec52e80890c62 0x3cc021883b137e 0x26ec0278365001e)) (q (w 0x14e2008c01900ea 0x21cc316403986fa 0x78452c81d5009f 0x12fc15c8279052e) (w 0x191c400841b061e 0x1d600c838d0262 0x11452c80d9009d 0x20cc18983d71312)))) (q (q (q (w 0x2084234882f03aa 0x1e4c034834b06a6 0x25f403a838d109e 0x1dac27587350bae) (w 0x3c0988a5d0072 0x6400889bb0086 0x5c07a88a4809f 0x6944c482ef063e)) (q (w 0x4c1898a3d00da 0xc3c0db81cd11ce 0x13c1d382fb0ba2 0x18a41c6897d00ea) (w 0xe4034800f0c76 0x1cd42eb876b09d6 0x1e4c436875f0ede 0x191c0088a5d109e))) (q (q (w 0x4c44dd84a30086 0x229418f40178032 0xbbc09280f511b2 0x1a41898a3d1312) (w 0x21b43af876b0ee2 0x13e00c884f0f26 0x1440c687ed02bd 0x236c4b285d5039a)) (q (w 0xedc2168a410306 0x14615982cb056e 0x4c437806d02fd 0x11140db81cd07c6) (w 0xe407980690892 0xd9405382fb1376 0x4425180170756 0x246c1c540758032)))))) (q (q (q (q (q (w 0xecc42185910656 0x1d420d8407075a 0x14418982ef11b2 0x18cc314844d078e) (w 0x1d7c3b5877100d2 0x213c3c9886d0fca 0xd94053813114ba 0x3c00b83ab0452)) (q (w 0x14600c84a30022 0x198c216832b0bc9 0xd94028863d1002 0x5c05383ab0566) (w 0x1a4007876b0ee2 0x26ec00881310072 0xedc35d40178032 0x14e403f82531002))) (q (q (w 0xc3c2e881cd0026 0xffa01cc2b30752 0x13c19584c50a02 0xe4c35b864d0afe) (w 0xbec1598043137e 0xe41d5837d06ca 0x3c31880e900d2 0x5c02e869714ba)) (q (w 0x644dd80110946 0xf3c05688728073 0x1ae433781d50ad2 0x20bc23483ad0cfe) (w 0x208452c86bb05d6 0xe9c45a838906a6 0x1e4c195832d1106 0x15fc01c84eb0ff6)))) (q (q (q (w 0xe4c034876b109e 0x26fc52e800f01d2 0x1adc02e80430d2e 0x10e400b86310d5e) (w 0x4600c89bb0022 0x21f42ef84430361 0xad415b81890096 0x7fc0f785d50016)) (q (w 0x5600a83d9076e 0x5e1db85eb10c9 0x1ae201cc3b700fd 0x1c7a027c5ff026e) (w 0x14600c871304d2 0x1b0a02ec13708f9 0x2263038075826e 0x14ba053c0b90001))) (q (q (w 0x2b609e813f0276 0x64199846f10f5 0x3dc13882588173 0x3d4178838a8193) (w 0x1e6078807881ab 0x118a06cc1370bfd 0x6423d81d9033e 0x3b61db854a81cf)) (q (w 0x2079c1e90001 0x7bc00040f983da 0x466240800081f7 0x2092c4690001) (w 0x11341de4133876e 0x4f600c829e8273 0x126a0a5c019093d 0x6424e41518032))))) (q (q (q (q (w 0x57e230800082ab 0x12ea0b4c019097d 0x6425e416d8032 0x5f60f9800082eb) (w 0xeea0bfc44d0ad9 0x644294183889a 0x65e40e8000830b 0x20cfc0190ad1)) (q (w 0x1cbc00041ad8a02 0x6e600c85a08363 0x1cda0ddc0190e69 0x641f741c38032) (w 0x72e00c84d0838b 0x213a0e7c0190ed5 0x643a541d98032 0x78600c886c83b7))) (q (q (w 0x20f2c0191099 0xd3400041e79042 0x7b62ea800083d3 0x19220f7c8870001) (w 0x24d400041f38032 0x7ee00c873c83eb 0x2101c01910f5 0x276c000420f90ee)) (q (w 0x86e3a480008423 0x2051c0190145 0x228c0004227943a 0x8b600c89f28453) (w 0x2119c8450001 0x19d40004237882a 0x94622e8000849b 0xe8a12ac0191289)))) (q (q (q (w 0x644aa42578032 0x97629b800084b3 0x2131c0190809 0x14f4000404d809a) (w 0x9a600c857e84cf 0x9d60008019058d 0x1fc20f1c1e30001 0x6444d4279889a)) (q (w 0xa062f3800084ff 0x43a03fc07f0001 0x641a8410f8032 0x1ce0398000851f) (w 0x212fc01904bd 0xc9c000409d813a 0x3ae00c80ea852b 0x214ec01910a9))) (q (q (w 0x149c000429f898e 0xa9600c82f48543 0x108a153c5130001 0x113414142af8032) (w 0x26600c80988507 0xa3600c844d0519 0x2050c0190141 0x6402c427384e6)) (q (w 0xac6226834880b3 0x38a162c44d0731 0x27c00040e38032 0x9e2268026813f) (w 0x200cc0190091 0x14e40004049910a 0xb462648000858f 0x2008c0110001))))))) (q (q (q (q (q (q (w 0x5c0004015802a 0xe601c8000802f 0x17da000c0ed0001 0x8144cb40ed84da) (w 0xb5e0dd854684db 0x35a175c37d1401 0xd94176c1db0ae2 0x1a1a175c2eb001e)) (q (w 0x14d2179c5410726 0x2bc09882f304f6 0x175c316864b0d12 0x6ec2e5815102e2) (w 0x1a4c413800f139e 0xd94021869505d6 0x183c00c821284f7 0xbac3498827139e))) (q (q (w 0x661b280430d2a 0xbec2ac89c905e5 0xb5419780191076 0x5c413d829d06be) (w 0x1a4c4e7882702a2 0x172c2eb857105d6 0x10c34a81bb03b6 0x192c344862d001e)) (q (w 0x158200cc3650d02 0xcbc3c1833701de 0xa741af82d50586 0x9ee0ed85710f02) (w 0x140a14ec571067d 0x8e429a8533055e 0xa741ad82c10406 0xd5c341867d04f6)))) (q (q (q (w 0x1a0432586890526 0x5c42eb822503b6 0x11bc0dd85cb02a2 0x3c0658365104e) (w 0x8e641d82fb0032 0xb8c07781810761 0x109c0e240ef8a0e 0x5b4077859f09c6)) (q (w 0x9dc02d40ef84e2 0x153c28283b1038a 0x3bc0ef85230a16 0xb542da82030792) (w 0x1a04325868906b6 0x13c40e787b90bae 0x172c0a881710396 0xd94413846f0376))) (q (q (w 0x3a02dc0b70176 0x22ac4f540ef867e 0xd7c19785570b0a 0x3bc16a805b11fa) (w 0x3c17d82390cfe 0x1a0432586891076 0x76c2b880190216 0x6ec2e5815102e2)) (q (w 0x16e1b2882708de 0x11bc2a0830702d9 0x16c489821281df 0xd942488827044a) (w 0x280417640198032 0x64349837d001e 0x10c34a401986ca 0x1dc40e740198032))))) (q (q (q (q (w 0x894413405b91fa 0x9d4398867c82e3 0x183c1d580190d0e 0x18b40218695025a) (w 0x3c13f82748303 0x10c34a87310cfa 0x60434380e9071a 0x296c316812d0c1e)) (q (w 0x44c1d540e98c5a 0xc448f81068227 0x20ec08980dc820f 0x22ec0cd40dd80aa) (w 0xdf4163411381d2 0x25ac011867c8303 0xc44c3899d0156 0x2a408983ab123e))) (q (q (w 0x1a1c0ed878101d2 0x6414a419b8d06 0x34c02a812100fa 0x661d4883b06ea) (w 0x147c0d181730336 0x19844cf80a90396 0x34e0db811301d2 0x3a405480190225)) (q (w 0x25ac0d584888033 0x1a4c0a1867d0f82 0xb3c01889a1133a 0xeac1c6891f073e) (w 0x34c0e6868f0032 0x192c34488bb0cfe 0x3a402186950d02 0x18c09240d38226)))) (q (q (q (w 0x19f404d827101ee 0x14c120801f0016 0x21c04281f9040a 0x247c0188987133a) (w 0x6433f83ab071a 0x10c34a80a91026 0x34c089868701d2 0x18e0ea81248033)) (q (w 0x21e00c81350c1d 0x10c34a8993104d 0x92434982250032 0x19fc074828b0546) (w 0xcac0924087810e 0x3c0ed85710162 0x7e410282490d26 0x4d433f828b0546))) (q (q (w 0x3a400c860f010e 0x21e19982a48033 0x3aa058c2dd1281 0x11b403140d381ce) (w 0x39e16c82be80c7 0x30c04180530015 0x22b41c240c3839a 0x44e1b2805a81d3)) (q (w 0x2c61fb80b11011 0x4f20a1c38103b5 0x24ec3ad413d85ae 0xd940a8419b85ca) (w 0x7161b2819e8357 0x2ac15d8363001d 0x17c07542398656 0xa5c3bd82648483)))))) (q (q (q (q (q (w 0x277422f427784d6 0x6e4364427b847e 0xaac15486c50d8e 0x23c413741b9855a) (w 0xbe401c884a84df 0x8dc0ff81ed056e 0x1c049815b0266 0x78c00a428b800a)) (q (w 0x560998035046e 0x40f48a47002d 0x242ae81a901f6 0x4cc4448043002a) (w 0x614580930362 0x212c2ae84111371 0x241394015813e 0x40ac8133002a))) (q (q (w 0xcec01a40018126 0x93417c80158012 0xb2a00bc1330616 0xc2c12682f9000a) (w 0x4cc00b82b50002 0x24e4c681ac802f 0xacc04941ad8002 0x24e00081330bbe)) (q (w 0x4cc04982b70bbd 0xe40d9884a8127 0x144a680290886 0xad400082cb041e) (w 0x104402182b703ea 0xa609980170126 0x240c64039835a 0x7fc19e8237013e)))) (q (q (q (w 0x7d422581ed0352 0x4cc15988e305be 0x24c20880430002 0x601c8029002e) (w 0x400a807f0321 0x37c1fb82128013 0xaec11283db0546 0x2f429881431412)) (q (w 0x5648f80190396 0x5e14f88f70021 0x1dfc135817501f9 0x76c0ec80150aaa) (w 0x11c00b8251071a 0x2544b181450012 0x57c04d807d000e 0xea40f3832b0676))) (q (q (w 0x414f846d001e 0xa140f54009806a 0x5e1428266802b 0x1a9a014c2850435) (w 0x123415c403983e2 0x24e52b86b4808f 0x286202ec05d023d 0x8845004095821e)) (q (w 0xbf43f0411f8156 0x5041aa86548267 0xa14026413b8276 0x10c14787108283) (w 0x1c2436a86f30dca 0xd0c1c8878282bf 0xb0c17180e3070a 0x1e406a8143057a))))) (q (q (q (q (w 0x1b94199858d0a1a 0x76c3c085710aaa 0x1c4437986ff0caa 0x6360dc81830266) (w 0xd720c8c1b9115d 0xe3c1c8819110b6 0x1e437f8655071a 0x155406a87810ae2)) (q (w 0x224435141a983b6 0x6a413f898501ca 0x76c2aa87ad0c7a 0x1c4437986e50666) (w 0x4ce0c681830266 0x106c0b4826b0239 0x4cc20982cd141a 0x37208ec4b10306))) (q (q (w 0x6440e240dd820e 0xe341c783910756 0x67c16d825a820f 0xc744bb83b50002) (w 0x26141c48989016a 0x19c2738593020e 0x1a9c22c80eb0b32 0x2f437b87030cb2)) (q (w 0x76c2aa81cb0e52 0x2d60dc81e10e76 0x247a00ac0ff0029 0x9fa07fc3ab130e) (w 0x6e40bb4107871a 0x6360dc84e482ef 0xb8a0d4c1b909cd 0x6e433341ad8372)))) (q (q (q (w 0x6ce0dc889e8363 0x38a046c1b90119 0x6e407740e38372 0x70c031818481df) (w 0xcac046838a80c7 0xee2046c18500c6 0x57423c416582ca 0x716057810e8373)) (q (w 0x5020f1c05b0001 0x44313823d0422 0x79e01b86c3026a 0x6140ed84510739) (w 0x26611880b30132 0x8ac0a58451042d 0x1d601b80748297 0x2ac16841e98d2a))) (q (q (w 0x189c0ed87810816 0x1e8401b86c3026a 0x189a0f5c6df03ce 0x7340b3813509fe) (w 0x7a430381eb0026 0x59e01b86c3041a 0xf8c1e989ad0ddd 0x1cec4d2844b028a)) (q (w 0x1d430381e1039a 0x1d60b3871103ce 0xdc36f82530ddd 0x1d400987190dfa) (w 0x1d60f387a102ce 0x1ad435d80f704a5 0x7e411141678d2e 0x79e010801f135e)))))))) (q (q (q (q (q (q (q (w 0xdbc3fb80c90c4d 0x4a40498a190af2 0x1d9401b822f001e 0x37404041e983b2) (w 0xf942b7862683d7 0x4f40948a19026a 0x4a60dd85cb0b66 0x6dc0df8a390025)) (q (w 0x7dc36041298252 0x8bc09486b90c26 0x3c112823d006e 0x6f2094c04303ce) (w 0x1b40d281b7010a 0x4c110814502c6 0x4f603287470182 0x4d431380c90c31))) (q (q (w 0x4f40f48105037b 0x1d940f0876f03ce 0x178c0ea804303b2 0x6d420f41058252) (w 0x79411081730156 0x1ad43d780f7028a 0x1a5c35c86bd0d82 0x178c0ea810512ce)) (q (w 0x7843c0873b0252 0x1940f3803703b6 0x6e40558022820b 0xfc35a81db0f02) (w 0x41403280370d2e 0x9c448281b48253 0x30420586270026 0x1d9409a81b90156)))) (q (q (q (w 0x10c0ed81d90f02 0x4f607b815d03ce 0x6d6094810500ca 0x18440f2c23d143d) (w 0x4140da81e9826a 0x79404941298252 0x41401b8129036b 0xdc09e82e0820b)) (q (w 0x2ac095412983ca 0x3dc0ed81b90f02 0x4a401b803f12ba 0x4a40f486968253) (w 0xdc0da4129806e 0x4f63fa82148257 0x4f2094c1290255 0x882095c03702ae))) (q (q (w 0x1edc1e9413d847a 0x30409e8145034a 0x4c03681350c32 0x7843b7873b0256) (w 0x1ad436886f30582 0x269c06c412b806e 0x112c04283e30bf2 0x154406e806881b3)) (q (w 0x69402f806d0102 0x58c01280d9036e 0x17e09b8199028a 0x304017c02f03d5) (w 0xdc2a8806913be 0x2060ea80c880d3 0x1a401180ab08f1 0x79c082812b00be))))) (q (q (q (q (w 0xdc1e58781001e 0x4a40f0873b0ede 0x184c0c182d080bf 0xba405580af1096) (w 0x1ac40b38a050046 0x1e043b0805f0cde 0x1401b81990796 0x79c08281290256)) (q (w 0x13fc02e405f801e 0x4c0ab87f500d3 0x79c002803700be 0xbc2fa405f820a) (w 0x30409881370c5e 0x17c34b81350c22 0x382017c1e7006e 0xdf4110874702c6))) (q (q (w 0xbc12282870182 0x17403685dc80bf 0x7843b7803705c2 0x32602f814503ce) (w 0x26ea06cc1350c21 0x32206ec05f006e 0x6f2064c01302c6 0x364064822303aa)) (q (w 0x17c02181d90eca 0x46a064c8970372 0xfe42f183a903fa 0xbc223816f047e) (w 0xbe064802501ba 0x15541d5897702f5 0x76c0a1836506da 0x193433786b9021e)))) (q (q (q (w 0x2bc35a86b10d6e 0xfc015840a8193 0x184c07b80af0192 0xbc34b86b10d6a) (w 0x3401b800f00be 0x5f400087b48057 0x6441c88384805f 0x51c0a18369115a)) (q (w 0x39407a802f0666 0x3400280af0816 0x66435b864d0056 0x1acc2b8855500f2) (w 0x1b0c35a81db0f02 0xdc358803f0086 0x11bc0ea8086805f 0x3043608223032e))) (q (q (w 0x1ad40178613050e 0x10c01b86c30d66 0x222a017c15d0056 0x35422d865d051e) (w 0x15543dc846f00f2 0x73c04387810ae2 0x116a02fc33303b6 0x164c29283b103be)) (q (w 0x35430581a9031a 0xccc09a828f00f2 0x76c2aa85710f02 0x3410681cf0f72) (w 0xb241e3802b049e 0x1544021802f003a 0x36007802f003a 0x5541d683e307b9)))))) (q (q (q (q (q (w 0x89423781d508ae 0x30450f86fb0446 0x1ee409a8619050e 0x1bf40dd81cf0b96) (w 0xbc0ae8043001a 0x27445883aa801b 0x5f40b7826d024a 0x34015815d032e)) (q (w 0xb8425a8092801b 0x76c2b8801d801e 0xdc1dc809f02be 0x7450c86b8805f) (w 0x30401b81db0ae2 0xcec092401d8156 0x744400826d056a 0x21402e4087806e))) (q (q (w 0xa4207827b010e 0x740be809f0022 0x9400f80c1005e 0x1c01b80ab0036) (w 0x1e00681990056 0x6540d3844907d1 0x72c12a851f036e 0x5141dc8173081e)) (q (w 0x65c04f80110052 0x1c006802b006e 0x1c1e8802a8037 0x69c0db8952803b) (w 0x5140b180210342 0x142ae8173003a 0x72c28f81830332 0x298200dc00d0036)))) (q (q (q (w 0xac002801b031e 0x1b9a003c0070332 0xf4200dc6ef0122 0x15c00d84b50156) (w 0x55c12780650072 0x15c40af80070026 0x7843f2873b03b6 0x10c00683b9013e)) (q (w 0x1fd200dc02b04f6 0xdc034401d80e2 0x6c0ab801d000a 0xa9a00dc0070026) (w 0x6c4bc87430306 0x34003801302ae 0x452002c0050056 0xb041164007871a))) (q (q (w 0x18d43b18264801b 0x3dc34b401b8b5a 0x1bc061401f8d6a 0x46409240218016) (w 0x7e4092402581f6 0x54c3204029840a 0x1d9c075402b8c8e 0x81c03d402f81a6)) (q (w 0xfc109403980aa 0x4dc076405d846a 0xec01e825e80d3 0x1f042ad84ac8077) (w 0x1be16180e8807b 0x197408b833300f2 0xda406786fb0dba 0x2843fb407186de))))) (q (q (q (q (w 0xccc4c2846f04d6 0x189430c862713d6 0xeac1c6804300e2 0x15542b8878106ca) (w 0x7642de82b103b6 0x9fc35a4071801e 0xe3448e801f00f7 0x39403d4085801e)) (q (w 0x4d4042803d0512 0xd941d5838d001e 0x1da408e403d80e2 0x187c17484b5123e) (w 0xe1407281230c12 0xccc1fa87ad051e 0xf430c86270c2a 0x15c42aa85d700e2))) (q (q (w 0x3c02181db0376 0xf61b283ab071a 0x1a9c038c0a70d49 0x1aa03dc0430d5a) (w 0x1bc0a1406b83aa 0x155409280790656 0x23dc0ea87810ae2 0xdc4c9818503b6)) (q (w 0x1c1c36e865d0402 0xeac1c6803d0df6 0xdbc06880cf06ca 0x25da037c00f06d2) (w 0x22544c287010b32 0x1ec05a883701ee 0x2402480fd075a 0xeac1c680430002)))) (q (q (q (w 0x15c403c81d90b4e 0x2160ed85550f02 0xeac00880b1123d 0x21e1b2803d00de) (w 0x19bc1e7806b0285 0x202404383e30d72 0x1fec10c81450502 0x6140e581cf0a62)) (q (w 0x6406880cf026a 0xd9401e806f03de 0xd642cc406f801e 0x3dc44a898512ee) (w 0xa844668226810f 0x4402687630412 0x1fdc01e8037000a 0x76c3c08555010e))) (q (q (w 0x186430a862506d6 0xe34037861b0c16 0x13600783650756 0x22d43108a4b0c11) (w 0x2445483ad106e 0xd941d5803d0002 0x155430a86270c32 0x1bc0ec85a703b6)) (q (w 0x40400940918086 0x7540a683b9024a 0x84c0c28219006a 0x1fdc0e58531007a) (w 0x76c3c08555010e 0x186c305861906d6 0x264c1b283ab071a 0x205c16081430656))))))) (q (q (q (q (q (q (w 0x3c31286150122 0x276037804d1402 0x125c151826b02e9 0x23dc092409f844a) (w 0x27404f818503aa 0x205c16081430656 0x1344c98a010122 0xf431281bb0bae)) (q (w 0xd941d5838d001e 0x1bc30a80430c4e 0x1824167891e809b 0x3c01e8275010e) (w 0x186c1b283ab071a 0x185431386190c16 0x1bc0ed85550f02 0x20dc31040918086))) (q (q (w 0x24024861f075a 0x18641b283ab0002 0xf402686150c4e 0x10c03781d90b4e) (w 0x50c19582288013 0x2804004861d0582 0x134048861103de 0xf4007806f0c2a)) (q (w 0x26406b400986ca 0x76c2b882c51402 0x13647e86fa807b 0xb60ed802d00c5) (w 0x11bc148406f8462 0x6ec01b86fd0b96 0x1c3a048c03d00b6 0xf204cc6dd038a)))) (q (q (q (w 0x3c0048201006e 0x2440668826813b 0x10c0048037061a 0x2401e809d001e) (w 0x2542d2403d801e 0x256057809185c2 0x3c01e8001006e 0x1bc00c409d8012)) (q (w 0x26404e806f9402 0x24007803d0002 0xcac01489128133 0x76c2b888ed06be) (w 0x2400780af0402 0x5040b3409d807a 0x84c02e8005013f 0xf4008809d046a))) (q (q (w 0x264007809105c2 0x27c01f405d8012 0x440078005026a 0xfc0168018807f) (w 0xf4170809100ba 0x2404c800f013a 0x1ba01fc00f015e 0xf404e803f006e)) (q (w 0x187201ec009001e 0xfe30c810f03c6 0x5c410f81d500bd 0x185c312800903e6) (w 0x39a02ec03d0c4e 0xbc44bb81a91356 0x1fec3318127001a 0x18740ed81cf0ae2))))) (q (q (q (q (w 0x2dc05d805d0002 0x185401f80ab1402 0x186c00486190086 0xf420186170c16) (w 0x1dc40a5835e807f 0x185202ec5cf09d6 0x187c30b8619051e 0x10c313803d007e)) (q (w 0x674504405f807a 0x494040861080df 0x1f2c3104081844e 0xa5c1f1807702da) (w 0x184c00481c302a2 0x6ec2eb85cb0c4e 0xf402186250c3e 0x84c0c24077807e))) (q (q (w 0x49404081d50c1e 0x184c004835f0656 0x15c430c862700be 0x185c0ec876503b6) (w 0x1dc236803d0086 0x49c081838a80ef 0x76c2aa80770246 0x185c30c82e105de)) (q (w 0xfe01e803f0c3e 0x255c151832b0529 0x76c0168571044a 0x183c30b86250012) (w 0xdc500803d00be 0x3cc2d8403d807e 0xfe11f81190466 0x2ac08f81490fa9)))) (q (q (q (w 0x240e7810f0ff6 0x16a02fc03d047e 0x24c0078009015e 0x7f41d4823a80ef) (w 0xa540128125095a 0xd7c19582290052 0x46450081cf0ee2 0xf40078009007e)) (q (w 0x25201fc077004b 0xfe01f800f0012 0x1de12482950545 0xeb403584df07c1) (w 0x4b44c5863880d7 0x2402d803f007a 0xdc00780190166 0xfcc0394081807e))) (q (q (w 0xd7c195807680e7 0x2cc00481cf0ee2 0xfc01b800f0032 0x22b201fc03d0102) (w 0xc6c1c588ff071e 0x2ec09185710aaa 0xccc02d81db016e 0x185c305861b0012)) (q (w 0x185402186270c32 0x960128077807e 0xb04087805f1401 0x185c00480250c3a) (w 0x1882012c03f0c2a 0x255c035883700e6 0xaec2b885a70a62 0x76c0ec81cb0c3e)))))) (q (q (q (q (q (w 0x187403b8001033e 0xdc3078a01021e 0x18643138615004a 0xf401f86170086) (w 0x9dc07740098012 0x1dc402e804c804b 0x2201ec771028e 0x1d6c023403f89fe)) (q (w 0x241258377095a 0x24940c484fe808f 0x542026c0430012 0x9e436e891f10b6) (w 0x9e202ec04302c2 0xebc22a846d0b5e 0x1b3c36886d70666 0x1aea02fc0430012))) (q (q (w 0x130c35986b5051e 0x1ae03681a50506 0x56400981cb0a3e 0x12d2039c963028a) (w 0x1de37e8695017a 0xd9409181070755 0x76c2b888ff0286 0xbfc1cb40818666)) (q (w 0x3dc4c2847113b2 0x11b42d781df0e4a 0x14941d8845b08aa 0x6b40c685830b22) (w 0x35404082c10586 0x197c19980790216 0x1e0437e86df137e 0x16f40ed85550ae2)))) (q (q (q (w 0x1812048c20d03b2 0x2e405f86450042 0xeb427983f3026e 0x66440587a5004e) (w 0x140ec85bd0012 0x76c2aa83330f5a 0x9e00780810576 0x158c1c283910651)) (q (w 0x76c2aa81ad01c6 0xe441c781908127 0x1b428c80e3070a 0xaf401380958026) (w 0x1e404080d50586 0x15542b887810666 0xac40e5851f03b6 0xf1c00781d90b7a))) (q (q (w 0x5fc01c88828133 0x27ac20d838d1372 0x2434f827102da 0x62c130403988de) (w 0x1bec00580210072 0x85411e80c50a92 0x175c04c86b514ba 0x100c04880050376)) (q (w 0x860048043001e 0xfe0e68a33007d 0x68c1c6829902d1 0x106c21681731106) (w 0x281c17484130832 0x85401f801300da 0x4cc16080810d6a 0x6ec2eb80210306))))) (q (q (q (q (w 0x72c28f81db0ec2 0x10c00784030122 0x110c04140218012 0x6c1ed804b1372) (w 0xa3410181d5075a 0x314005827900a6 0x24013823d0a92 0x15540218161000a)) (q (w 0x20415d833303b6 0x220a005c00f0da2 0x26e44c2842d071a 0x6e36880090d36) (w 0x6c3b185ad04dd 0xccc0058183007e 0x277c0b086d10262 0x76c2aa80210d62))) (q (q (w 0x3c2018091000a 0xdc2005c0090086 0x11cc02d81ad0aea 0x116c22a80ab027e) (w 0x1341d684f30172 0x7642de80090196 0xb0c15e80950666 0xccc03c808101aa)) (q (w 0x76c2aa85710f02 0x16f415881cb0a3e 0x6e032800f03b2 0x24fc4f4843f1279) (w 0x140048159047a 0xe42d786fa8043 0x874110893d03fe 0x2434f8545044a)))) (q (q (q (w 0x1d8c4eb4027800a 0x68c0a28173004e 0x4c03681bf034a 0x297410a86f70042) (w 0x151c1e3801b0d6a 0x72c28f81bb0bae 0x3c2018091000a 0x2c03280090086)) (q (w 0x204160801a8043 0x68a00dc065001e 0x281c0df82e90b76 0x6c35a86f30dee) (w 0x60c026801300da 0x24400580650042 0x1d8402180090806 0x3c0e5851f03b6))) (q (q (w 0x48c08983aa8017 0xccc1c289d9071a 0x155437e86df0486 0x4dc049401b83b6) (w 0xb0416182bd0d76 0x9f4147807901aa 0x76c2aa85710f02 0x8619981d90b4e)) (q (w 0x7740cd83e300b9 0x8402f86d507b6 0x15540dd85cb0872 0x7642de82b103b6) (w 0x10c005801b0272 0x8600780810576 0x202c0a2806b0025 0xa3c160870912c6))))))))) (q (q (q (q (q (q (q (w 0x20415d802100ca 0x4e400281cb0a3e 0x10c007800b0036 0xeac23781aa8043) (w 0x21e448f86fb07c6 0x4e402181dd0336 0x53c0bb81a2804f 0x112c00981b700da)) (q (w 0xf3c1f1816b1266 0xb041d7851103f6 0x6ec2e5802702be 0x72c28f81db0ae2) (w 0x16f415881cf0ff6 0x9e36886f503b2 0x1b4409c800500e5 0x8452e8215004e))) (q (q (w 0x3c00580430036 0xebc3f784ae8073 0xe40af80570582 0x1bd4368802700a2) (w 0x6c0108a5d042a 0x1fec02180090016 0x22b2005c00f039e 0xec41c28455068a)) (q (w 0x6341d58591071a 0x1e406a82c306ca 0x1dc199808100b6 0x1e0437e86df0cbe) (w 0x16f40ed85550ae2 0x8600c80bd03b2 0x15c425a82c301c5 0x36c02d82d303b6)))) (q (q (q (w 0xe60ec85bd0666 0x27ac36e804700c9 0x5840848277073e 0x39407880390d62) (w 0xeac1c6827f070a 0xccc040805b06ca 0x72c29881db0aaa 0x100c0108019017a)) (q (w 0x7642de82b10016 0x108201fc043001e 0x240e68a0f1482 0x12e1be837e808f) (w 0x27b434f836b0049 0x1bec01e822b06ce 0x4c20580e50096 0x175c0e78009008e))) (q (q (w 0x14c40ed87810376 0x8400c80bd0396 0x16f4158800b0806 0x2974021800f03b2) (w 0x1ad409886d1042a 0x45437d4025807e 0xe3448f841b0eb6 0x21ac1b283ab09de)) (q (w 0x76c2b880250306 0x100c0108019017a 0x7642de82b10016 0x1b4452e8043001e) (w 0x1da418a4025807e 0x1a023c00906fa 0xd940aa83ab0366 0xf4115846f06ce))))) (q (q (q (q (w 0x6ec2e581cf0df6 0x1e32986b5017a 0xeac0c1839f10c9 0x1bdc003837d008e) (w 0x8401f8a5d004a 0xac402180090806 0x6400781d90b7a 0x1d6c13c40218016)) (q (w 0x19436b891f04c6 0x9fc1c280f10072 0xd941d5838d147a 0x1554199808100b6) (w 0x7642de82b103b6 0x96021800f0036 0x11c0af888d1011 0x9c028800706fa))) (q (q (w 0x297410a86f50da2 0x2f4010801b004a 0x10c004800b0032 0x1e00781cf0ff6) (w 0x22005c8bb0011 0xccc086401b8e62 0x181c2fe86050bea 0x824045802b025e)) (q (w 0x3c40988930392 0x1c3d980090086 0x6e003800b0036 0x91c02288df0481) (w 0x112010c0131176 0x6405e802f1176 0x3c004801b0026 0x243988007006e)))) (q (q (q (w 0x3cc10e4007800e 0x1c0048159047a 0x5449582c68037 0x9600380090452) (w 0x1fc07c82850149 0x59c3584027800e 0x61c12e402b801e 0x502017c0070012)) (q (w 0xca002c007000a 0x484223809700aa 0xa54014811b0082 0xd9441d835f0656) (w 0x2a400780070756 0xf0c0d840338012 0x2d41388111018e 0x1c13e807900f6))) (q (q (w 0x15340ed85710f02 0x10c07e800f0396 0xf63e6869e8073 0xe405a80a70d75) (w 0xb3c0ee803d00f2 0xe341d4891f01fa 0x169c3c980010022 0x15c43c083050efe)) (q (w 0x3c003801903b6 0xcc00840398086 0x774032403f800e 0x4401f891f0072) (w 0x76c2b880bd0002 0x10c00780070032 0xf413e80848073 0x247c03280fd059e)))))) (q (q (q (q (q (w 0xdf41d58049071a 0x1e4c2d3877f0072 0x2400c80bd060a 0x40218011001e) (w 0x2ac0194039800e 0xce003800905a2 0x4401c81db0ae2 0x247c0194041800e)) (q (w 0x76c2b8801103ba 0x10c00380010072 0x8c0388458808f 0x25da024c0070816) (w 0x26241c482690e02 0x12409180bb0097 0x247c07e82cf007a 0x44007838d0752))) (q (q (w 0x1dfc3c980070002 0x14640ed8781060a 0x1b402181cb0a3e 0x10401c801b0026) (w 0x9c402c403d808e 0x1a6c08486df0dae 0x4021802b007a 0xe400d8013000e)) (q (w 0x11b420d80a28037 0x25bc4d18125088a 0x8f42a480f30152 0x10c003800900ea) (w 0x74c3ac402b871a 0x13fc0e384370062 0x1c00880430012 0x1c44438871e8073)))) (q (q (q (w 0x3c02189ad0e4a 0x247c0158038807b 0x1c00883a9073e 0x10b4400402b8036) (w 0xe6004837b1076 0x1c008802b0065 0x219a015c1db0ae2 0x1c004823d01e6)) (q (w 0x17fc0c986048067 0x3c3ff8373026e 0x6c01580328083 0x1c079802e8057) (w 0xbc01583b8805f 0x15142fa402b8036 0x1692017c13700d2 0xbc35b8697010e))) (q (q (w 0x6dc0e682150112 0x76c3c083050f26 0x6405e81cb0a9a 0x73c3fd813b0056) (w 0xb3c1c6801b001e 0x1c0088043123e 0x268c102829e805f 0x6c017844b02ca)) (q (w 0x4400480a90056 0x8e4014402f800e 0xc407f899d05ce 0x21941fd83ad0082) (w 0x15c400480a9005e 0x6c0e787fb03b6 0x10c48f839f0752 0x1a8a017c0070022))))) (q (q (q (q (w 0x2822011c6f30046 0x8c0a682590536 0x2f4036840b003e 0x8ac031401f801e) (w 0x1694087832b0e1e 0xbc1d583650b1a 0x15c43c0801f0026 0x6c0e5853103b6)) (q (w 0x1c0158019017a 0x1bc2a2401f801e 0x42436f81af01d6 0x14c42a686b10d36) (w 0x6405e80430396 0x37a011c00f0056 0x81401a82370136 0xa7c1d481ff0416))) (q (q (w 0x8c00f83b9007e 0x15c40158019017a 0x1c007800903b6 0x1c00481810036) (w 0x181404682148037 0x18418e801d01da 0x1d8c075815b00ce 0x67c161801701ca)) (q (w 0x77448f83ab06ca 0x1e4c00080bd049e 0x1400c8043060a 0x3c00380110036) (w 0x7e2cc804a803b 0x9f400f80e5002d 0x1e4c00080bd042a 0x76c3c083050b4e)))) (q (q (q (w 0x4400d80050032 0x7e167800f000e 0x5c03e80291339 0x7c01880070012) (w 0xe341d4839b123e 0x1c00d80110012 0x165c3a98762803f 0x67c15d8007002e)) (q (w 0x7400f83ab06ca 0x4400d80050032 0x1c1a00bc00f000e 0x3d42b2401d84ae) (w 0x1bd401d8002803f 0xd41d6801d003e 0xaf4161832b011e 0x20ec0cf895705f6))) (q (q (w 0x15c4000800906ca 0x1c0dd85cb03b6 0x5cc4744003801e 0x7740e5851f0382) (w 0x7600380010086 0xc400487c11339 0xc1d5891f003a 0x1b4056840b01ca)) (q (w 0x42c00480170026 0x76c3c080bd049e 0x4400d80050032 0xb2001c00f000e) (w 0x1b740d781dd02f2 0x2f4000800300ca 0x4400d80050032 0x60038043001e))))))) (q (q (q (q (w 0x6c00380270021 0xe0c00640038002 0x13c160814301d6 0x1400c80bd042a) (w 0x3c00380110036 0x25bc014400d80da 0x247c0188015133a 0x1c00480390756)) (q (w 0x1c2c13b81b0802b 0x75c38786ff0d72 0x14c43fd80e5007a 0x73c075877f0a9a) (w 0x2b400083050396 0x2f4001801300da 0x6c0028019001e 0xb3c1d680070022))) (q (q (w 0xe341cf891f10ca 0x3400a80430756 0x6c00080030026 0x1632006c0070022) (w 0xb0c37f86f3003e 0x67c0878571057a 0x3c05e81db01d6 0x341b2883b05f6)) (q (w 0x2f403680ad0012 0x6c0028019001e 0xc00980070022 0x1c03f40038002) (w 0x19400a89de800b 0x400283b90006 0x9400d80070022 0x600d80070022)))) (q (q (w 0x2f400487b30041 0x401b8019001e 0x181c3d685ee8007 0xa5426e832b0bfa) (w 0x1840098893048e 0x2402280eb0816 0x76c2aa8781000e 0x6400780bd0086)) (q (w 0xc0328001006e 0xc00580008007 0x80090e62 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h90 h95 h97 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u90 (R u82 Z1325 82) 90),(R (R Z2699 u84 84) u114 114),Z3914⟩,⟨(R (R Z401 u80 80) u104 104),Z1529,(R u90 Z2995 90),Z4036⟩,⟨Z652,(R u34 Z1911 34),Z3467,Z4143⟩,⟨Z1043,(R Z2273 u107 107),Z3741,Z1043⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),Z2757,Z3936⟩,⟨(R u65 Z452 65),(R (R Z1654 u95 95) u128 128),(R Z3096 u59 59),Z4057⟩,⟨(R Z723 u80 80),(R u40 Z2014 40),Z3553,Z4165⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2371 112),Z3797,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1426,(R Z2881 u55 55),Z3957⟩,⟨Z546,Z1763,Z3220,Z4077⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2125 34),Z3596,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,(R u34 (R u18 Z2557 18) 34),Z3840,Z1192⟩⟩,⟨⟨(R u15 Z309 15),(R Z1494 u95 95),Z2948,Z4017⟩,⟨(R Z616 u80 80),(R u98 Z1839 98),Z3318,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z2195 u47 47) u59 59),Z3686,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1259 u26 26),(R (R Z2646 u119 119) u123 123),Z3881,(R Z1259 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1332 82) 90),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z406,Z1536,Z3003,Z4042⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1936 98),Z3493,Z4153⟩,⟨Z1065,(R (R Z2300 u47 47) u61 61),Z3756,Z1065⟩⟩,⟨⟨(R u65 Z130 65),Z1400,Z2779,Z3941⟩,⟨(R u90 Z497 90),(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨(R u15 Z735 15),(R (R u40 Z2037 40) u48 48),Z3574,(R u15 Z735 15)⟩,⟨Z1156,(R u112 (R u111 Z2462 111) 112),Z3805,Z1156⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1433 90),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3981⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z3224 u125 125) u128 128),(R Z4083 u109 109)⟩,⟨Z926,(R u98 Z2145 98),Z3616,Z926⟩,⟨Z1216,Z2597,Z3854,Z1216⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4022 u103 103)⟩,⟨(R u15 Z622 15),Z1852,Z3328,(R Z4120 u107 107)⟩,⟨(R u18 Z972 18),Z2227,Z3716,(R u18 Z972 18)⟩,⟨(R u90 Z1265 90),Z2656,Z3885,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1344,Z2736,Z3924⟩,⟨(R u1 Z426 1),(R u90 Z1545 90),Z3071,Z4047⟩,⟨Z706,(R u98 Z1949 98),Z3506,Z4157⟩,⟨(R (R Z1074 u81 81) u86 86),Z2337,Z3773,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z185,Z1404,Z2793,Z3946⟩,⟨Z521,(R u34 (R Z1729 u2 2) 34),Z3177,(R Z4067 u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2070,Z3579,(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2511,Z3823,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1452,Z2922,(R Z3995 u107 107)⟩,⟨(R u16 Z584 16),(R u40 (R u34 Z1800 34) 40),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z4104 u103 103) u109 109)⟩,⟨Z937,(R u98 Z2157 98),Z3632,Z937⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z2616 u55 55) u59 59),Z3861,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨Z332,Z1504,Z2968,Z4028⟩,⟨(R u15 Z631 15),Z1867,Z3339,(R Z4125 u109 109)⟩,⟨(R u18 Z985 18),(R Z2249 u48 48),Z3722,(R u18 Z985 18)⟩,⟨Z1273,Z2673,Z3900,Z1273⟩⟩⟩,⟨⟨⟨Z113,(R (R Z1366 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),(R Z3930 u109 109)⟩,⟨(R u65 Z446 65),(R u16 Z1620 16),Z3091,Z4051⟩,⟨(R Z719 u80 80),(R u40 Z1962 40),Z3539,Z4161⟩,⟨Z1129,(R u112 Z2367 112),Z3789,Z1129⟩⟩,⟨⟨(R u1 Z207 1),(R Z1415 u26 26),Z2859,(R Z3951 u109 109)⟩,⟨(R u15 Z529 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3198 u61 61),Z4073⟩,⟨(R u16 Z794 16),Z2088,Z3591,(R u16 Z794 16)⟩,⟨Z1184,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830,Z1184⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1470 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4009⟩,⟨Z611,(R u40 (R u34 Z1811 34) 40),(R u63 Z3269 63),(R Z4110 u103 103)⟩,⟨Z961,Z2174,Z3642,Z961⟩,⟨Z1248,Z2630,Z3874,Z1248⟩⟩,⟨⟨Z353,Z1516,(R Z2990 u26 26),Z4032⟩,⟨Z637,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3462,(R Z4130 u109 109)⟩,⟨Z1032,(R u112 Z2266 112),Z3735,Z1032⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2690,(R Z3906 u103 103),(R u90 (R u82 Z1316 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 (R u82 Z1328 82) 90),Z2700,Z3915⟩,⟨(R (R Z403 u80 80) u104 104),Z1530,Z2997,(R Z4038 u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R u40 (R u34 Z1916 34) 40),Z3488,Z4145⟩,⟨Z1046,Z2294,Z3742,Z1046⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z2762,Z3937⟩,⟨Z455,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3111,Z4059⟩,⟨(R u16 (R u15 Z725 15) 16),(R u40 Z2017 40),Z3559,Z4166⟩,⟨(R (R Z1153 u31 31) u55 55),Z2374,Z3799,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1427,Z2898,Z3958⟩,⟨(R (R Z560 u79 79) u107 107),Z1764,Z3221,Z4078⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z2128 34),Z3604,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1197,(R u34 (R u18 Z2560 18) 34),Z3842,Z1197⟩⟩,⟨⟨Z310,(R (R Z1495 u95 95) u125 125),Z2958,Z4018⟩,⟨(R Z617 u80 80),(R u98 Z1840 98),Z3321,(R Z4116 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2196 u47 47) u59 59),Z3689,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1260 u26 26),Z2647,Z3882,(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 (R u82 Z1334 82) 90),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨(R u1 Z417 1),(R u90 Z1538 90),(R u90 Z3004 90),Z4044⟩,⟨Z671,(R u98 Z1937 98),Z3495,Z4154⟩,⟨Z1069,(R (R Z2302 u47 47) u61 61),Z3763,Z1069⟩⟩,⟨⟨Z139,Z1401,Z2781,Z3943⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2064,Z3575,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1158,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3806,Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1436 90),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3983⟩,⟨Z565,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3225 u125 125) u128 128),Z4097⟩,⟨Z934,(R u98 Z2148 98),Z3617,Z934⟩,⟨Z1217,Z2598,Z3858,Z1217⟩⟩,⟨⟨(R u15 Z318 15),Z1500,(R (R Z2964 u123 123) u125 125),(R Z4023 u107 107)⟩,⟨Z626,Z1854,Z3333,(R Z4121 u107 107)⟩,⟨(R u18 Z974 18),Z2231,Z3718,(R u18 Z974 18)⟩,⟨(R u90 Z1267 90),Z2664,Z3886,(R u90 Z1267 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1355,(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨(R u65 Z434 65),Z1606,Z3085,Z4048⟩,⟨Z715,(R u98 Z1950 98),Z3521,Z4158⟩,⟨(R u18 Z1077 18),Z2339,Z3774,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1412,(R (R Z2802 u86 86) u114 114),Z3947⟩,⟨Z522,(R u98 Z1735 98),Z3195,(R Z4068 u107 107)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2076,Z3581,(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2512,Z3826,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1455,Z2932,(R Z3997 u109 109)⟩,⟨Z600,(R u34 Z1801 34),(R u63 Z3265 63),(R Z4106 u103 103)⟩,⟨Z938,(R u98 Z2160 98),Z3635,Z938⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2619 u55 55) u59 59),Z3866,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1509,Z2971,Z4029⟩,⟨(R u15 Z632 15),Z1872,Z3341,(R Z4127 u109 109)⟩,⟨Z1023,(R u112 Z2261 112),Z3724,Z1023⟩,⟨Z1274,Z2678,Z3901,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1367 u31 31) u59 59),Z2753,Z3932⟩,⟨(R u65 Z447 65),(R u16 Z1623 16),(R Z3092 u59 59),(R Z4053 u103 103)⟩,⟨(R Z720 u80 80),(R u40 Z1965 40),Z3540,Z4162⟩,⟨Z1130,(R u112 Z2368 112),Z3791,Z1130⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1421 90),(R u40 Z2871 40),Z3953⟩,⟨(R u15 Z530 15),Z1746,(R Z3199 u61 61),Z4074⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3593,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1187,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3833,Z1187⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R Z612 u80 80),(R u34 Z1813 34),(R u63 Z3271 63),(R Z4111 u103 103)⟩,⟨Z962,Z2185,Z3661,Z962⟩,⟨Z1251,(R (R Z2641 u119 119) u123 123),Z3875,Z1251⟩⟩,⟨⟨Z380,Z1520,(R Z2991 u26 26),Z4033⟩,⟨Z638,Z1905,Z3463,(R Z4131 u109 109)⟩,⟨Z1037,(R u112 Z2267 112),Z3737,Z1037⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2695 u84 84) u114 114),(R Z3907 u107 107),(R u90 (R u82 Z1319 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1329 82) 90),Z2706,Z3916⟩,⟨(R (R Z404 u80 80) u104 104),(R u90 Z1532 90),(R u90 Z2998 90),(R Z4039 u107 107)⟩,⟨(R (R Z667 u79 79) u109 109),(R u40 (R u34 Z1917 34) 40),Z3489,Z4147⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3745,Z1063⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z2767,Z3938⟩,⟨Z486,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3113,Z4060⟩,⟨(R u16 (R u15 Z726 15) 16),(R u40 Z2021 40),Z3560,Z4167⟩,⟨(R (R Z1154 u31 31) u55 55),Z2375,Z3801,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1430,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3959⟩,⟨(R (R Z561 u79 79) u107 107),Z1766,Z3222,(R Z4079 u103 103)⟩,⟨Z917,(R u34 Z2131 34),Z3613,Z917⟩,⟨Z1200,(R u34 (R u18 Z2561 18) 34),Z3848,Z1200⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨Z618,(R u98 Z1841 98),Z3325,(R Z4118 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),Z2223,Z3691,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1262 90),Z2652,Z3883,(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u1 Z423 1),(R u90 Z1539 90),(R u90 Z3007 90),Z4045⟩,⟨Z702,(R u98 Z1938 98),Z3496,Z4155⟩,⟨(R (R Z1070 u81 81) u86 86),Z2329,Z3765,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z146,Z1402,Z2782,Z3944⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨(R u16 (R u15 Z778 15) 16),Z2065,Z3577,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1161,Z2488,Z3809,Z1161⟩⟩,⟨⟨(R u65 Z237 65),Z1439,Z2912,Z3987⟩,⟨(R u16 Z571 16),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z3226 u125 125) u128 128),Z4099⟩,⟨Z935,(R u98 Z2151 98),Z3619,Z935⟩,⟨Z1218,Z2610,Z3859,Z1218⟩⟩,⟨⟨(R u15 Z320 15),Z1502,Z2965,(R Z4024 u109 109)⟩,⟨Z628,Z1860,Z3335,(R Z4122 u107 107)⟩,⟨(R u18 Z981 18),Z2232,Z3719,(R u18 Z981 18)⟩,⟨(R u90 Z1268 90),Z2665,Z3895,(R u90 Z1268 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨(R u65 Z441 65),Z1617,Z3086,Z4049⟩,⟨Z717,(R Z1955 u104 104),Z3536,Z4159⟩,⟨(R u18 Z1087 18),(R Z2351 u48 48),Z3784,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1413,(R (R Z2804 u86 86) u114 114),(R Z3949 u103 103)⟩,⟨(R u15 Z524 15),(R u98 Z1736 98),Z3196,(R Z4069 u109 109)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2077,Z3582,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2513,Z3827,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1464,(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨Z606,(R u34 Z1802 34),(R u63 Z3266 63),(R Z4108 u103 103)⟩,⟨Z941,(R u98 Z2161 98),Z3639,Z941⟩,⟨Z1235,(R (R Z2620 u55 55) u59 59),Z3868,Z1235⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1510,Z2977,Z4030⟩,⟨(R u15 Z633 15),Z1875,Z3349,(R Z4128 u109 109)⟩,⟨Z1025,(R u112 Z2262 112),Z3725,Z1025⟩,⟨Z1277,Z2679,Z3902,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),Z2755,Z3934⟩,⟨(R u65 Z449 65),(R u16 Z1625 16),(R Z3093 u59 59),(R Z4054 u107 107)⟩,⟨(R Z721 u80 80),Z1971,Z3542,Z4163⟩,⟨Z1135,(R u112 Z2369 112),Z3792,Z1135⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1423 90),Z2872,Z3955⟩,⟨(R u15 Z531 15),Z1751,(R Z3200 u61 61),Z4075⟩,⟨(R u18 (R u1 Z836 1) 18),Z2117,Z3594,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3835,Z1190⟩⟩,⟨⟨Z306,(R (R Z1473 u31 31) u61 61),Z2946,Z4013⟩,⟨(R Z613 u80 80),(R u98 Z1827 98),(R u63 Z3273 63),(R Z4112 u103 103)⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3683,Z963⟩,⟨Z1254,(R (R Z2642 u119 119) u123 123),Z3879,Z1254⟩⟩,⟨⟨Z382,(R Z1521 u26 26),Z2992,Z4034⟩,⟨Z643,(R u40 (R u34 Z1906 34) 40),Z3464,(R Z4132 u109 109)⟩,⟨Z1038,(R u112 Z2268 112),Z3738,Z1038⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2696 u84 84) u114 114),(R Z3908 u109 109),(R u90 (R u82 Z1322 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1331 82) 90),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R (R Z405 u80 80) u104 104),(R u90 Z1533 90),(R u90 Z3001 90),(R Z4040 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1922 34),Z3491,Z4149⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3749,Z1064⟩⟩,⟨⟨(R u65 Z129 65),Z1399,Z2768,Z3939⟩,⟨(R u90 Z488 90),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3117,Z4061⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R u40 Z2033 40) u48 48),Z3572,(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2380 u109 109),Z3803,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1432 90),(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R (R Z563 u79 79) u107 107),Z1769,Z3223,(R Z4081 u107 107)⟩,⟨Z922,(R u34 Z2134 34),Z3614,Z922⟩,⟨Z1202,Z2594,Z3849,Z1202⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨(R u15 Z621 15),(R Z1850 u104 104),Z3327,(R Z4119 u107 107)⟩,⟨(R u18 Z971 18),Z2226,Z3697,(R u18 Z971 18)⟩,⟨(R u90 Z1264 90),Z2655,Z3884,(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1343,Z2733,Z3923⟩,⟨(R u1 Z424 1),Z1542,(R u90 Z3010 90),Z4046⟩,⟨Z704,(R u98 Z1948 98),Z3500,Z4156⟩,⟨(R (R Z1072 u81 81) u86 86),Z2335,Z3771,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z172,Z1403,Z2787,Z3945⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1669 1) 34),(R (R Z3122 u123 123) u128 128),Z4065⟩,⟨(R u16 (R u15 Z779 15) 16),Z2067,Z3578,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z3817,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2921,(R Z3993 u103 103)⟩,⟨(R u16 Z572 16),Z1799,(R (R Z3227 u125 125) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z936,(R u98 Z2154 98),Z3620,Z936⟩,⟨Z1228,(R (R Z2615 u55 55) u59 59),Z3860,Z1228⟩⟩,⟨⟨Z329,Z1503,Z2966,Z4026⟩,⟨(R u15 Z630 15),Z1866,Z3337,(R Z4123 u107 107)⟩,⟨(R u18 Z983 18),Z2233,Z3721,(R u18 Z983 18)⟩,⟨(R u90 Z1271 90),Z2670,Z3896,(R u90 Z1271 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1364 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨(R u65 Z443 65),(R u16 Z1618 16),Z3087,Z4050⟩,⟨(R Z718 u80 80),(R u40 Z1959 40),Z3538,Z4160⟩,⟨(R u18 Z1094 18),(R Z2355 u48 48),Z3787,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,Z1414,(R (R Z2805 u86 86) u114 114),(R Z3950 u107 107)⟩,⟨(R u15 Z525 15),(R u98 Z1739 98),Z3197,Z4071⟩,⟨(R u16 (R u15 Z785 15) 16),Z2080,Z3589,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1182,Z2525,Z3829,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1469 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨Z607,(R u40 (R u34 Z1810 34) 40),(R u63 Z3268 63),(R Z4109 u103 103)⟩,⟨Z960,(R u98 Z2163 98),Z3641,Z960⟩,⟨Z1247,Z2624,Z3873,Z1247⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1515,(R Z2989 u26 26),Z4031⟩,⟨(R u15 Z634 15),Z1888,Z3445,(R Z4129 u109 109)⟩,⟨Z1027,Z2265,Z3733,Z1027⟩,⟨Z1280,Z2681,Z3903,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),Z2756,Z3935⟩,⟨(R u65 Z450 65),(R Z1628 u31 31),(R Z3094 u59 59),(R Z4055 u109 109)⟩,⟨Z722,(R (R Z1984 u47 47) u55 55),Z3543,Z4164⟩,⟨Z1141,(R u112 Z2370 112),Z3793,Z1141⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1424 90),(R u40 Z2875 40),Z3956⟩,⟨Z541,Z1754,(R Z3201 u61 61),Z4076⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2122 34),Z3595,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,(R u34 (R u18 Z2551 18) 34),Z3837,Z1191⟩⟩,⟨⟨(R u15 Z308 15),Z1478,Z2947,Z4015⟩,⟨(R Z614 u80 80),(R u98 Z1828 98),Z3317,(R Z4113 u103 103)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2193 u47 47) u59 59),Z3684,(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1256 u26 26),(R (R Z2645 u119 119) u123 123),Z3880,(R Z1256 u26 26)⟩⟩,⟨⟨Z391,(R u90 Z1527 90),Z2994,Z4035⟩,⟨Z650,(R u34 Z1910 34),Z3465,Z4141⟩,⟨Z1039,Z2269,Z3739,Z1039⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2697 u84 84) u114 114),Z3912,(R u90 (R u82 Z1323 82) 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
