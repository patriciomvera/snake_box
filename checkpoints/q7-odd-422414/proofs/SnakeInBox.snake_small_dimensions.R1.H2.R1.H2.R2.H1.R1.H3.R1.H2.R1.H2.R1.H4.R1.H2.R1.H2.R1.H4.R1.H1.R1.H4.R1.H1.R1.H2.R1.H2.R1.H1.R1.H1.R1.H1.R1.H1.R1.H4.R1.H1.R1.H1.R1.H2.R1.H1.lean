import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2076050 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7583703081) (lf 753744) (lf 12215148598)) (node (lf 7674566190327676371080) (lf 3825655861) (lf 130307900334251) (lf 827470)) (node (lf 1319055) (lf 1745097) (lf 9150688575524852891828) (lf 1319055)) (node (lf 15637815465) (lf 5436465169) (lf 3211625) (lf 15637815465))) (node (node (lf 11208351879) (lf 32439284424723) (lf 893029) (lf 16241680498)) (node (lf 99516071190675) (lf 136901614297241) (lf 16175177933) (lf 1876058)) (node (lf 811043) (lf 1646665) (lf 15906611389) (lf 811043)) (node (lf 96218878664843) (lf 63227757748243) (lf 95667175669776) (lf 96218878664843))) (node (node (lf 5033287691) (lf 8929061900174174208146) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 828750302635262088) (lf 102816351084699) (lf 132506990543024) (lf 131956831289446)) (node (lf 30239724216359) (lf 58829174317131) (lf 3293463) (lf 30239724216359)) (node (lf 11879686315) (lf 16443482325) (lf 95667712540696) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 132506789404841) (lf 12483076154)) (node (lf 102814874558603) (lf 12684992669) (lf 134156727763122) (lf 102814874558603)) (node (lf 127005875298439) (lf 14027432077) (lf 3350935) (lf 127005875298439)) (node (lf 25841342136334) (lf 50033349713947) (lf 95667980976156) (lf 25841342136334)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 1859683) (lf 1335374)) (node (lf 1812127763) (lf 66524279136297) (lf 129207784521898) (lf 16107044942)) (node (lf 2214830097) (lf 1876181) (lf 66528238960696) (lf 2214830097)) (node (lf 8560118009301034123400) (lf 5436416017) (lf 3244397) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 102816619602099) (lf 1941733) (lf 102266258800686)) (node (lf 117110136316053) (lf 1116994424628740264) (lf 8855504637150434525356) (lf 16241279066)) (node (lf 1859747) (lf 14027399367) (lf 15839494332) (lf 1859747)) (node (lf 129205167055019) (lf 14228807826) (lf 9664380944) (lf 129205167055019))) (node (node (lf 10403045515) (lf 4094074931) (lf 1908841) (lf 12214550582)) (node (lf 972878685320454280) (lf 102816283967642) (lf 64329148555347) (lf 133056611369066)) (node (lf 56628003266567) (lf 15705145547) (lf 3227941) (lf 56628003266567)) (node (lf 11879686285) (lf 5839142934) (lf 10201186328) (lf 11879686285))) (node (node (lf 43433863536647) (lf 31339772796967) (lf 136905372803241) (lf 131953878499386)) (node (lf 1286173) (lf 4094042145) (lf 66528306159669) (lf 1286173)) (node (lf 1384489) (lf 44535523139655) (lf 3260741) (lf 1384489)) (node (lf 96218744414351) (lf 50033282596890) (lf 10469621788) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 106994141370980030466244642) (lf 1335386)) (node (lf 5570256915) (lf 3825541145) (lf 13429720636300764741676) (lf 827478)) (node (lf 270353) (lf 56630151028807) (lf 136905641238713) (lf 270353)) (node (lf 58827831877675) (lf 131955422757064) (lf 3309941) (lf 58827831877675))) (node (node (lf 110511187370119) (lf 133603213615283) (lf 57731273482279) (lf 11677679662)) (node (lf 30238247673863) (lf 33539064422427) (lf 62129655578672) (lf 15705350250)) (node (lf 1482915) (lf 14564335817) (lf 3195139) (lf 1482915)) (node (lf 8633859947400709554314) (lf 7852499029) (lf 126453501706256) (lf 8633859947400709554314))) (node (node (lf 13624369291) (lf 12416622771) (lf 66527500754985) (lf 128655075131446)) (node (lf 50031738724379) (lf 4094124061) (lf 63779392602162) (lf 136355683172466)) (node (lf 100617059377319) (lf 6241787981) (lf 3162407) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 15369175064) (lf 8707709976289488486540))) (node (node (lf 96216999387271) (lf 30790016974870) (lf 9150634525732254580904) (lf 704579)) (node (lf 121506572230797) (lf 4026925088) (lf 136905641320661) (lf 121506572230797)) (node (lf 7046832169) (lf 43985767317574) (lf 3211591) (lf 7046832169)) (node (lf 96218677297294) (lf 6241869853) (lf 126454307012636) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 1089999767986790562) (lf 15704809578)) (node (lf 14161240211) (lf 101717107974297) (lf 132507057873069) (lf 16107044950)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 136904768684216) (lf 88521223381137)) (node (lf 58827831861259) (lf 63227757764691) (lf 3219847) (lf 58827831861259))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 56631426072614) (lf 128654538260526)) (node (lf 47832446984199) (lf 32989308600346) (lf 132507057856689) (lf 16242221170)) (node (lf 1876141) (lf 14564270217) (lf 3350935) (lf 1876141)) (node (lf 4094009387) (lf 14295916693) (lf 136349106503696) (lf 4094009387))) (node (node (lf 95118293049483) (lf 12685090997) (lf 108807751456828358694338600) (lf 12482797626)) (node (lf 10537361555) (lf 103916399599773) (lf 134706483585203) (lf 10537361555)) (node (lf 127005875314855) (lf 14832738507) (lf 3162419) (lf 127005875314855)) (node (lf 26941189316623) (lf 136354006106264) (lf 133051108442136) (lf 26941189316623))) (node (node (lf 783705509597364358) (lf 12349530290) (lf 59380809351210) (lf 16241279043)) (node (lf 8117414157133615939724) (lf 680003) (lf 16712114389) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 1712209) (lf 3162467) (lf 11342766217)) (node (lf 62125695688745) (lf 14832803997) (lf 136349911810076) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 7583703057) (lf 753696) (lf 12482723875)) (node (lf 7674638256168252850316) (lf 3825655849) (lf 129758144512202) (lf 1876046)) (node (lf 1269903) (lf 1876169) (lf 2039929) (lf 1269903)) (node (lf 12416524425) (lf 7583965261) (lf 3309929) (lf 12416524425))) (node (node (lf 13355835527) (lf 63225878470707) (lf 958565) (lf 16643981347)) (node (lf 99516339626131) (lf 136901614280857) (lf 16175177901) (lf 15435874394)) (node (lf 1368227) (lf 5436416071) (lf 16376496348) (lf 1368227)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 100065222246416) (lf 129204361732267))) (node (node (lf 2885902347) (lf 8929061901273685835922) (lf 1044962122311188646) (lf 12214362166)) (node (lf 972865490711117960) (lf 103366643826858) (lf 132506722107568) (lf 133056342933606)) (node (lf 56628003282983) (lf 58829979639883) (lf 3244315) (lf 56628003282983)) (node (lf 12684992683) (lf 14832803989) (lf 100065759117336) (lf 12684992683))) (node (node (lf 1171471) (lf 16443154581) (lf 136904835915977) (lf 15369453626)) (node (lf 12550627475) (lf 851282596235411612) (lf 133605831098546) (lf 12550627475)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3178821) (lf 6715398561535624495238)) (node (lf 97318524510375) (lf 50583642456138) (lf 100066027552796) (lf 97318524510375)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 63229100089443) (lf 704547)) (node (lf 3422740499) (lf 66524279136281) (lf 1941613) (lf 16241279054)) (node (lf 270365) (lf 125358554317000) (lf 8121122872) (lf 270365)) (node (lf 1400875) (lf 7583965201) (lf 3342701) (lf 1400875))) (node (node (lf 92918464454791) (lf 100617462112403) (lf 2007269) (lf 11677491246)) (node (lf 954862087519248530) (lf 1116994424494424216) (lf 1974385) (lf 16643981402)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 134156258083004) (lf 10773348927599370633250)) (node (lf 129204361715851) (lf 1744981) (lf 9664413712) (lf 129204361715851))) (node (node (lf 11476787339) (lf 7852171315) (lf 66528037642343) (lf 12214640694)) (node (lf 7969822190145161560200) (lf 1548349) (lf 64329148424243) (lf 136355146301546)) (node (lf 88858040197222780681601030) (lf 13691871370) (lf 3260709) (lf 88858040197222780681601030)) (node (lf 15906250925) (lf 5839044630) (lf 10201251864) (lf 15906250925))) (node (node (lf 9731956875) (lf 31339772796951) (lf 132506789159081) (lf 133053390143546)) (node (lf 121506840682651) (lf 3825606689) (lf 13724904574675183108148) (lf 121506840682651)) (node (lf 3288670247) (lf 44535523139599) (lf 3293509) (lf 3288670247)) (node (lf 96768768688294) (lf 1810525) (lf 10469687324) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 797232803100295312) (lf 133606435250403) (lf 15435874339)) (node (lf 10403094675) (lf 8120639529) (lf 13429734148748914294828) (lf 1876054)) (node (lf 10805813401) (lf 56630687899719) (lf 136905574121688) (lf 10805813401)) (node (lf 32438747488267) (lf 114912656949392) (lf 3342709) (lf 32438747488267))) (node (node (lf 92919001391241) (lf 102816619585683) (lf 57181517660230) (lf 11677769774)) (node (lf 47830433718279) (lf 32439015923739) (lf 62129655382064) (lf 16107044965)) (node (lf 1417385) (lf 15638077641) (lf 3227907) (lf 1417385)) (node (lf 8633913990596238000266) (lf 14564368595) (lf 128652524994576) (lf 8633913990596238000266))) (node (node (lf 13624500363) (lf 12685058227) (lf 66528037642313) (lf 131953610063926)) (node (lf 50031738707987) (lf 11658617006051033448476) (lf 63228495937586) (lf 50031738707987)) (node (lf 96218610196615) (lf 7315529805) (lf 3326247) (lf 96218610196615)) (node (lf 1433647) (lf 136354006204616) (lf 126454038577176) (lf 1433647))) (node (node (lf 11745239183) (lf 30790016876566) (lf 9150666052578913616040) (lf 737347)) (node (lf 6936696433977169445004) (lf 3758489632) (lf 136905641320629) (lf 6936696433977169445004)) (node (lf 7046897705) (lf 43985767317518) (lf 3293523) (lf 7046897705)) (node (lf 1450033) (lf 6241820701) (lf 128653330300956) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 1876069) (lf 16107044899)) (node (lf 14161436819) (lf 136901614297269) (lf 15906726093) (lf 16241279062)) (node (lf 319523) (lf 98531217821732469624815622) (lf 1121530463204868280) (lf 319523)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 83572547584016) (lf 90067113590792198824411146))) (node (node (lf 1138699) (lf 6863008549520194945170) (lf 128108608643239) (lf 131953073193006)) (node (lf 10256632912558071889926) (lf 32438948806682) (lf 132506789224625) (lf 16643981413)) (node (lf 1876149) (lf 15638012041) (lf 3162391) (lf 1876149)) (node (lf 7315234859) (lf 14832836821) (lf 85772107743256) (lf 7315234859))) (node (node (lf 95118293082253) (lf 12416622741) (lf 108807751488355205353373736) (lf 12482887738)) (node (lf 10537361547) (lf 12685107373) (lf 133605898215603) (lf 10537361547)) (node (lf 100617059360903) (lf 15906480331) (lf 3309881) (lf 100617059360903)) (node (lf 26391433527334) (lf 51133398278219) (lf 136349643374616) (lf 26391433527334))) (node (node (lf 97316510998665) (lf 12349530278) (lf 59380809154602) (lf 16643981379)) (node (lf 8117414155484147122316) (lf 811075) (lf 16712114357) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 5436465229) (lf 3260771) (lf 15637749927)) (node (lf 3288719377) (lf 14832738461) (lf 11677319203) (lf 3288719377))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 6174670880) (lf 12483584058)) (node (lf 7674638256168252850312) (lf 3825655833) (lf 129758144512170) (lf 15435874382)) (node (lf 10738679950) (lf 1745101) (lf 66528306077753) (lf 10738679950)) (node (lf 15637881001) (lf 5436448785) (lf 3342697) (lf 15637881001))) (node (node (lf 13356032135) (lf 63225878437907) (lf 1876195) (lf 16644333688)) (node (lf 99516339658901) (lf 136901614182553) (lf 132507057627309) (lf 15704342618)) (node (lf 1400995) (lf 7047028807) (lf 16376496316) (lf 1400995)) (node (lf 129205167038635) (lf 133604958691475) (lf 102264245534736) (lf 129205167038635))) (node (node (lf 5033385995) (lf 1482805) (lf 127558852591782) (lf 12214452278)) (node (lf 972878685320454292) (lf 103366643826842) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 30239724199943) (lf 50033081278475) (lf 3178789) (lf 30239724199943)) (node (lf 15906218155) (lf 16443416725) (lf 102264782405656) (lf 15906218155))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 136904835915945) (lf 126456320278586)) (node (lf 12550627467) (lf 4094107697) (lf 2007157) (lf 12550627467)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 3195205) (lf 8486285992611741450374)) (node (lf 97318524510351) (lf 50583642456090) (lf 102265050841116) (lf 97318524510351)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 106993846205060452603936802) (lf 1335382)) (node (lf 5570224147) (lf 3825639449) (lf 62129722712141) (lf 16643981390)) (node (lf 2214797329) (lf 1630279) (lf 8121024568) (lf 2214797329)) (node (lf 32438747504683) (lf 132505178579089) (lf 3285391) (lf 32438747504683))) (node (node (lf 110510650499207) (lf 133602945179827) (lf 1892455) (lf 11677581358)) (node (lf 30238247673875) (lf 1531963) (lf 62129454063665) (lf 15435874405)) (node (lf 1384611) (lf 15638012103) (lf 3162371) (lf 1384611)) (node (lf 129205167022219) (lf 6241820755) (lf 9664503824) (lf 129205167022219))) (node (node (lf 13624270987) (lf 7852204085) (lf 62129454243913) (lf 15369420854)) (node (lf 1269787) (lf 4094124085) (lf 63779392733266) (lf 133057014022256)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 3309861) (lf 88859811084653856798556166)) (node (lf 15906349229) (lf 47834259308566) (lf 10201284632) (lf 15906349229))) (node (node (lf 96216999387275) (lf 30239992635415) (lf 136904835670185) (lf 136351925076026)) (node (lf 103914386186389) (lf 4026990640) (lf 13724918087123332661300) (lf 103914386186389)) (node (lf 3825541159) (lf 44535523106831) (lf 3342661) (lf 3825541159)) (node (lf 96768768688270) (lf 6241869909) (lf 10469720092) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 1080961229026328744) (lf 1053968771944571042) (lf 15436374118)) (node (lf 12013707411) (lf 8120639513) (lf 16175177963) (lf 15435874390)) (node (lf 10805813393) (lf 56630687948871) (lf 136905574121656) (lf 10805813393)) (node (lf 58827831894059) (lf 1728595) (lf 3252619) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 57181517660198) (lf 15369355310)) (node (lf 47832447000599) (lf 32989308665898) (lf 62129386946608) (lf 16108003440)) (node (lf 1482921) (lf 14027399305) (lf 3293443) (lf 1482921)) (node (lf 1417261) (lf 14832804051) (lf 131951059927056) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 12148170901) (lf 66528037642281) (lf 133053121708086)) (node (lf 50031738707979) (lf 103916399665309) (lf 134706483716307) (lf 50031738707979)) (node (lf 127005338443943) (lf 7315628109) (lf 3162411) (lf 127005338443943)) (node (lf 26941189349415) (lf 119311240331416) (lf 128653061865496) (lf 26941189349415))) (node (node (lf 11745222795) (lf 30239925518358) (lf 1925227) (lf 15704342595)) (node (lf 8117288054694580748428) (lf 581699) (lf 16443662549) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 43985767284750) (lf 3244381) (lf 11879653543)) (node (lf 3288719405) (lf 6241755165) (lf 131951865233436) (lf 3288719405)))) (node (node (node (lf 11208302727) (lf 63225610018867) (lf 827491) (lf 16107462768)) (node (lf 945853788618653843) (lf 101717107875993) (lf 15906726061) (lf 16643981398)) (node (lf 352291) (lf 15436677319) (lf 16443613405) (lf 352291)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 85771570872336) (lf 90068884478223274941366282))) (node (node (lf 1812062219) (lf 8929061901273753084066) (lf 127558852821190) (lf 133052584837166)) (node (lf 10256777027746147745798) (lf 103916399648939) (lf 132506990739664) (lf 16644874360)) (node (lf 1026919682631073954) (lf 1663051) (lf 3211543) (lf 1026919682631073954)) (node (lf 4094042157) (lf 16443449557) (lf 10200834072) (lf 4094042157))) (node (node (lf 112710479126669) (lf 16443187381) (lf 136905372803303) (lf 12482953274)) (node (lf 12550643867) (lf 12685107357) (lf 134156727894226) (lf 12550643867)) (node (lf 127005875364007) (lf 14832771277) (lf 3277117) (lf 127005875364007)) (node (lf 26391433527310) (lf 51133398278171) (lf 10469269532) (lf 26391433527310))) (node (node (lf 114910844559497) (lf 12282380454) (lf 58830449360938) (lf 704590)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 136905641074869) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 5436465225) (lf 3309923) (lf 12416589993)) (node (lf 7583703087) (lf 121510263619740) (lf 11678277678) (lf 7583703087))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 655392) (lf 639011)) (node (lf 1204243) (lf 8120639543) (lf 129758144315562) (lf 15704342606)) (node (lf 1318945) (lf 1876173) (lf 8121122920) (lf 1318945)) (node (lf 15637749897) (lf 7583965257) (lf 3178861) (lf 15637749897))) (node (node (lf 891803995215036551) (lf 92487031301390908245950482) (lf 1908965) (lf 100067235512366)) (node (lf 117108525703317) (lf 833265998702641304) (lf 15906480301) (lf 16107044954)) (node (lf 1466531) (lf 7047094345) (lf 16376365244) (lf 1466531)) (node (lf 102816082649227) (lf 16242082003) (lf 9664315408) (lf 102816082649227))) (node (node (lf 11476770955) (lf 3825639475) (lf 127008761233574) (lf 12214517814)) (node (lf 972878684850651272) (lf 103366643761306) (lf 1990771) (lf 131957099724906)) (node (lf 56628540203047) (lf 129206375243915) (lf 3195173) (lf 56628540203047)) (node (lf 12685025453) (lf 5839142982) (lf 10201096216) (lf 12685025453))) (node (node (lf 43433863536651) (lf 1499191) (lf 136905372803273) (lf 128655343566906)) (node (lf 837755303000948874) (lf 4094107681) (lf 66528306159701) (lf 837755303000948874)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 3227973) (lf 8486322021408760414342)) (node (lf 97318524477583) (lf 50583642390554) (lf 10469531676) (lf 97318524477583)))) (node (node (node (lf 89070240874630) (lf 132503030833297) (lf 106994141352965631956762658) (lf 737315)) (node (lf 3422773267) (lf 8120639541) (lf 62129722712109) (lf 737366)) (node (lf 270361) (lf 47834058006599) (lf 136905641238745) (lf 270361)) (node (lf 58827026571307) (lf 132505178546321) (lf 3277173) (lf 58827026571307))) (node (node (lf 92919001325703) (lf 102816485367955) (lf 57731273482311) (lf 11677646894)) (node (lf 47830433718291) (lf 33539064487979) (lf 62129655578704) (lf 15704342629)) (node (lf 1417379) (lf 13490512009) (lf 3187075) (lf 1417379)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 15369109520) (lf 6862972516324592599178))) (node (node (lf 11476885643) (lf 7852236853) (lf 66527500755017) (lf 126456051843126)) (node (lf 32437539397651) (lf 4094124077) (lf 63779392733234) (lf 136355548954736)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 3326245) (lf 88859811120682653817520134)) (node (lf 15906218125) (lf 136903762026649) (lf 10201374744) (lf 15906218125))) (node (node (lf 9731956871) (lf 30790016974886) (lf 8855486620552901755048) (lf 639043)) (node (lf 121506572230805) (lf 4026990624) (lf 16712114419) (lf 121506572230805)) (node (lf 3825606697) (lf 43435743043599) (lf 3162439) (lf 3825606697)) (node (lf 96768768655502) (lf 6241869901) (lf 10469810204) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 1080961228892078224) (lf 1089997568963535010) (lf 15704342563)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 132507057873101) (lf 15704342614)) (node (lf 10805780625) (lf 47834057990151) (lf 136905573990584) (lf 10805780625)) (node (lf 58827026554891) (lf 50033618231379) (lf 3187075) (lf 58827026554891))) (node (node (lf 900812294115631238) (lf 133602945163411) (lf 57181517430822) (lf 126455514972206)) (node (lf 47832446984211) (lf 32989308665882) (lf 132507057856721) (lf 16241279077)) (node (lf 1482925) (lf 15638143177) (lf 3326211) (lf 1482925)) (node (lf 3288703019) (lf 16443416787) (lf 133050571571216) (lf 3288703019))) (node (node (lf 86321394720907) (lf 16443154611) (lf 108807456308923179341512744) (lf 136351656640566)) (node (lf 10404224881745549475850) (lf 12685107381) (lf 134706483716275) (lf 10404224881745549475850)) (node (lf 100616656707719) (lf 14027432139) (lf 3309867) (lf 100616656707719)) (node (lf 26941189349391) (lf 136354006204568) (lf 131951596797976) (lf 26941189349391))) (node (node (lf 11745222791) (lf 101167352135846) (lf 59380809351242) (lf 16107044931)) (node (lf 8117414157133615939732) (lf 614467) (lf 16443662517) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 43435675926542) (lf 3318163) (lf 12416524455)) (node (lf 3288719401) (lf 12839352759550854397980) (lf 133051376877596) (lf 3288719401)))) (node (node (node (lf 13355786375) (lf 63225878454323) (lf 860261) (lf 16241279011)) (node (lf 86321931657363) (lf 136901614297257) (lf 130307900154029) (lf 827482)) (node (lf 417827) (lf 13423403142) (lf 16443613373) (lf 417827)) (node (lf 102816082665643) (lf 50033618214931) (lf 10939924496) (lf 102816082665643))) (node (node (lf 2885804043) (lf 8929043885775664726162) (lf 127558852821158) (lf 136351119769646)) (node (lf 1253401) (lf 103916399583387) (lf 132506990739632) (lf 128658296356966)) (node (lf 1368103) (lf 50033081294923) (lf 3277079) (lf 1368103)) (node (lf 7315267629) (lf 14564368533) (lf 10939990040) (lf 7315267629))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 132506789404873) (lf 12482986042)) (node (lf 102814874558611) (lf 12685058205) (lf 134156727894194) (lf 102814874558611)) (node (lf 127005338427527) (lf 15906513101) (lf 3326269) (lf 127005338427527)) (node (lf 26391433494542) (lf 51133398212635) (lf 10940022812) (lf 26391433494542))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 130307900334283) (lf 737358)) (node (lf 1319067) (lf 1679561) (lf 16443416757) (lf 1319067)) (node (lf 11879653513) (lf 7583965263) (lf 3342691) (lf 11879653513)) (node (lf 7583703085) (lf 6241787937) (lf 12214255651) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1682369c4210921 0xdc236ac20303fa 0xcc418546d786fe 0x1b6e209843c8db3) (w 0x153236ec44b0a0d 0xbf4095856b0aee 0x9f40bb82788dbf 0x1b8e13f82788dc3)) (q (w 0x1622372c3570db1 0x12442a486e78b2a 0x1b9c2b345498256 0x7c2248c2fd0922) (w 0x62c16346e78352 0x1bae0ad827a8dd3 0xbca376c2350585 0xfc42fa46ef83fa))) (q (q (w 0xb442fa46f18d4e 0x1bd60ca81dc8de7 0x1bde0938239001d 0x89c2a285970ab1) (w 0xa1c13742278256 0x7e422a84b08ab3 0x1be600e803883f3 0x1bee0f6804d090d)) (q (w 0x1bf60d182070932 0x149237fc2510475 0x12f2380c1c3038a 0x18340074703892a) (w 0x1846308800e8e0b 0x7aa302c605001d 0x10ac291470782ba 0x180400747098852)))) (q (q (q (w 0x191c143869c8c03 0x1c360ae827c8e17 0x4f2387c2a104f1 0xbf2306c6930c1a) (w 0x10ac29247118ac6 0x14e42a747138852 0x13bc28b45398256 0x1c5621584de8a9f)) (q (w 0x1c5e162804f0585 0x1c6620f85090d75 0x1c6e07280e30c21 0x137a38ec1a903d5) (w 0x104c242471f89de 0x1c8e27785128e43 0x1c9634c845d0d29 0x1112393c4a10981))) (q (q (w 0x7c2394c15508c2 0xe74351472b82ba 0x19aa397c6c30e5b 0x3a398c5f705a2) (w 0x3bc05547338bfa 0x3a39ac0930786 0x95405546098c12 0x1ce60d381ec8e6f)) (q (w 0x130a0b2c12302c9 0xccc238473b82f6 0x145239ec4c1097e 0x9e239fc4270856) (w 0xcdc26147418466 0x73424347438662 0x12c03f47458386 0x61439e4747808e))))) (q (q (q (q (w 0x1d2e24584be8e93 0x1d3609981370551 0x1d3e12882590589 0x15143a8c5970a59) (w 0x65c3a9c12b0002 0x1124284418f831e 0x1d5e09f84388eab 0xda3acc3bf0155)) (q (w 0x14b4000475b8672 0x7040d9452d8a5e 0xa1414385da8a5f 0x19b40ca863e8ebb) (w 0x1d8614386268ebf 0x10e2145c28b0a15 0x109420b4763828e 0x14424444178252))) (q (q (w 0x10c41374051809e 0x130419983928ecb 0x1342444767897e 0xa1c17947698096) (w 0x1db624a84848ed7 0x148a3b7c4e5099d 0xb44177477189ca 0x139416585268ee7)) (q (w 0x1dde24a85228eeb 0x149a3bcc3bd0a01 0x1394293477b84ae 0x148a3bfc3eb0efb) (w 0x7b23c0c52904c2 0x7b23c1c1c3038e 0x88c15b478582ea 0x1e260ca847a8f0f)))) (q (q (q (w 0x14a23c5c4e50a49 0x117c25e478d8916 0x1e4624584bc8f1f 0x142a3c9c3c10a51) (w 0x1124286479589ca 0x149a3ccc4c30f2f 0x7ec2da479b89f2 0x74c0fe879d8c76)) (q (w 0x1b5636a879c8f3f 0x85a3cec3bb0615 0x60423847a1826e 0x9f2238c4bd0982) (w 0xed418547a38432 0x145c0c2846e8f4b 0x6ac0f847a78a26 0x9e40bb81648f53))) (q (q (w 0x16fc00747ab84fa 0x43a885628b7f 0x8843a9456385fa 0x4b400747518436) (w 0x1eb620484de825b 0x14523d7c23504f9 0x8d416447b18892 0x1ed616585288f67)) (q (w 0x1a523dbc3bd0a45 0x3442f547b9828e 0x109420a47bb8d1e 0x1ef6195831e882b) (w 0x13723dfc38b080d 0x61428b47c18782 0x8d427147c38a26 0x8ae11582788f8b)))))) (q (q (q (q (q (w 0x1f1e19f83450ac5 0x1f2619983290889 0x1f2e324839d0c8d 0x158a3e6c45d0985) (w 0x130a3e7c39f072e 0x14340f987d18892 0x4f23e9c29505e6 0x57c0aa800f0342)) (q (w 0x95c13082c28fab 0x1e163c281f08faf 0x1f662268387095d 0x4123edc4f50615) (w 0x1f7e03587dd822e 0x4f23f0c4950c75 0x1f0c3d382510932 0xdfc25747e38a2e))) (q (q (w 0x1f9e08585e08fcb 0x118421f47e981b6 0x13d426e47eb82b2 0x101a3f7c4130fdb) (w 0x13d427047f186fa 0x101c1bf863a8fe7 0x1fde31687f5892a 0x1ac1ba83810b41)) (q (w 0x18b418a810500c6 0x1fdc08386370c5e 0xfc420147f98fde 0x36c31885e10ff7) (w 0x1fb23f4c7f90fd2 0xdf43e3447f88fe 0x414031837506ee 0x41c31883cb0172)))) (q (q (q (w 0x18cc2fd862b0fea 0xc54316862f0756 0x17f400780870c5a 0x1fca3f6c62f0c6e) (w 0x1fa400787ed012e 0x7140d747ed8bfa 0x1fe627184890dee 0x1fb431382370fe5)) (q (w 0x1fa400787f90826 0x178223fc47f0bfa 0x149c3f4c3f105ba 0x170408787f68fdb) (w 0x13c427087e3079e 0x17023f1c6350bfa 0xa7413d47f3818a 0x1fb23fcc1570fef))) (q (q (w 0x15b417e47ed87d6 0xdc42b0837b0adb 0x113c0a587c70aa6 0x10cc21c839f08a2) (w 0x13d426e8409078e 0xeac31985fb0c56 0x18bc0088631062a 0x84409e414b8c5a)) (q (w 0x12640378029010a 0xe042e0863b0b42 0x100405a837906fe 0x17f43fa81070796) (w 0x1fb411883150c6a 0xa4060455389ea 0x44408785a10b82 0x1bfc12a87f5020e))))) (q (q (q (q (w 0x13d427085530476 0x18bc00285fd0c62 0x18fc0a582670c5a 0x1fbc31b847f0fc6) (w 0x11fe08784028297 0xc2a2a9c37f0965 0x52e31a814b0936 0xc2c1d983b70f4d)) (q (w 0x52e0a586350936 0x18fc22587e50c59 0x18dc245863b0296 0x5f413d414b892a) (w 0x10fc0bb85188f4f 0x56421f47e388ca 0x8b426f47f588ca 0x159c17e47fd89e6))) (q (q (w 0x10fc012831e8acf 0x12ba400c43d0fff 0x18b41bf88010892 0x18ec0a584130916) (w 0x200e22e85128297 0x148a0a5c4950295 0x4442d0480589de 0x20261bf8400900f)) (q (w 0x18b2405c17b08dd 0x18ec40283eb1012 0x15ac17e480d8296 0x203e20484dc8ad7) (w 0x102426e84e50a0d 0x204631d86370896 0x10ca409c3eb0a45 0x205631d86370896)))) (q (q (q (w 0x204631683151022 0x18da0dfc1bf0921 0x2034317863f1022 0x20361c684c08923) (w 0x1d1425e84690279 0x14941ac835d04a6 0x17f4277880509c2 0x124431a830b0296)) (q (w 0x205e13c87609023 0xb2c08882ef04fe 0x1684291852909ae 0xd5c1ae838d0906) (w 0x52c408863f08e2 0x124624886350616 0x204619e80d107cd 0x4f416d87450c52))) (q (q (w 0xfe412987c30bc2 0x201429283eb0776 0x13840a586350bfa 0x13c6318849109e2) (w 0x206631b86dd0c75 0x121424180530695 0x137420488149037 0x100240ac637062a)) (q (w 0x207623883791026 0x18fc31a862d102a 0x13c60a584f10c5e 0x102440ac33d0905) (w 0x124427a84f0903f 0x13c61f584048923 0x1b5a410c31506e1 0x70c0d74823862a))))))) (q (q (q (q (q (q (w 0x11242834825857a 0x1242413c63f1002 0x209429447ef8fde 0x17f439084e300a6) (w 0x18d43f7830b06b2 0x12440a584130906 0x17f622e84bc8923 0x18a23f7c28505e5)) (q (w 0x5e437c48258572 0x1cde04a87368df3 0x90220ac1290829 0x48c0b14241824e) (w 0x1406215850082c7 0x8fa20cc1290831 0x4940d7423f824e 0x6ce09281b2835f))) (q (q (w 0x59a0d8c1250361 0x49c12141678246 0x8f6093823c8487 0x12a211dc1270475) (w 0x109c23744a98852 0x11ce213847288df 0x1de237fc1270dfd 0x49429747798856)) (q (w 0x67608e819c8a5f 0x13aa22bc41f08ad 0xbd418d44eb8846 0x116620f84588637) (w 0x13b222dc41f08b5 0x108424944ed8846 0xe8e17c83a28927 0x53a0cdc11d0335)))) (q (q (q (w 0x46c0a6414f8236 0xc6617a8318829b 0x1032207c121081d 0x484208440d8242) (w 0x1ea603a87a88823 0x1f52113c11f044d 0x4740c747d5824a 0xbde17b87c6831f)) (q (w 0x23e3c2f90f9d 0x14dc00045358a6a 0x14c629880008a6f 0x4aa000c5330001) (w 0x151c09545338a8a 0x151e2a5812a8a8b 0xbf2095c54d0255 0x15a417e454b8aca))) (q (q (w 0x15362cb857885fb 0x14ea2b2c5970add 0x165c2a8453b8b2e 0x15562cb85548aa3) (w 0x1512298c5990a61 0x16642a545458b32 0x62ca80008a97 0x15ea2b3c5950acd)) (q (w 0x16342a345698b1a 0xbf62c682fc8a8f 0x15ca2a0c5770a81 0x15dc29a456f8aee) (w 0x15ae2bb856a8a6b 0x14da2afc5610abd 0x48c00745378ac2 0x4c6098800e8247))))) (q (q (q (q (w 0x3a094c129001d 0x49c0074125824a 0x4be097800e824f 0x3a2b0c615001d) (w 0x187400745738c42 0x15e62ef800e8aef 0x3a2bdc625001d 0x167c007458d8c32)) (q (w 0x1e003813c801f 0x4f2005c00b0279 0xbec207400d801a 0x103617d840c827b) (w 0x4f2207c2fb0821 0x1074206413d883a 0x103e20e840e881b 0x2082208c4250831))) (q (q (w 0x1c09344198686 0xd8c26041278016 0x113c22886de8b2b 0x114602781b0889f) (w 0x6c22cbc0050f55 0x166616482c50386 0x138a2cfc3b50f81 0x66a1dbc4df076e)) (q (w 0x1c442ab852d01a6 0xc3c0dd83550ad6 0xf8c1f4803f062e 0xdcc1b8847708fa) (w 0xd0c2fd862b0c66 0x155e0e684a88337 0x37416245df8a4e 0xc5c18785628c2b)))) (q (q (q (w 0x187622986de8c33 0x11da310c395101d 0x26c1d446258812 0x1f060b885388f57) (w 0x2c00680070e65 0x1f3e00280e68e67 0xdc2410c23704f1 0x8642684829861a)) (q (w 0x20b605380f69057 0x1fce13f82950fe5 0x48a417c0b50791 0xf41f448318042) (w 0xc3c17b483386e6 0x20de27284cc906b 0x206a2c1c56b0b05 0x160422b4839892a))) (q (q (w 0x177c291483b8a8a 0x126425f45df89f2 0x20fe18a8432907b 0x14a22cbc09b0b2d) (w 0x984280484184c2 0x33410c82c49087 0x9ae13584d0908b 0x210e29188430a51)) (q (w 0x204c293814b0aad 0x18d418584f507d6 0xdfc31e84010aaf 0xfc3e348478c76) (w 0x11f436b8373062e 0x17ec31983430336 0x104c413419b86fe 0x15f409e819b0c72)))))) (q (q (q (q (q (w 0x100422983ed0ad6 0x18ac319862f0a0e 0x18b41bf863d0c7e 0x18ec31f8819085a) (w 0x18b43188847069a 0x20c0318372869b 0x18e40f986d50686 0xd9c24d835f0966)) (q (w 0xdfc20088130916 0xd6424148198c76 0xd3427288189093 0xd36318862d108e) (w 0x7cc1c6880705e1 0xb2c403c4bf097a 0x206625083eb0a52 0x1004423c3790979))) (q (q (w 0xf1a40cc4a11032 0xe542b5813d0626 0x14cc26e812b0a9a 0x11dc0c88409051e) (w 0x1fb4245862908f6 0x18ac31983ef1026 0x115a425c63d0bf6 0x13742c08415085a)) (q (w 0xc9c1bd83950a96 0x13d4425840107c6 0x5cc40c830b0756 0xd0c28585070892) (w 0x18ac31986350c72 0x12ac31e86310c5a 0xb840d784849033 0x14a42f084d50fd2)))) (q (q (q (w 0x212e1f583f11026 0x2072426c33d07c5 0x52c31a841309aa 0x212c42644d58922) (w 0x135440d8483068e 0x20640a58491072a 0x18bc31e86310c7e 0xf1c0698618868f)) (q (w 0x137410c8395056e 0xc2c0cc8409076e 0x18a4165847b08ee 0x1fb4293848b0942) (w 0xfac1f783b11026 0x17ec31586330c6a 0x124a30cc34309ca 0x6ee23e84770376))) (q (q (w 0x13742b384090b12 0xe541cb837d06f6 0xd0c30c83e30802 0x1394255862b0c66) (w 0x1ddc424881a8c33 0x186431c814b09aa 0x18b4317834709ca 0x18921a3c63d0c62)) (q (w 0x18d439944d58916 0x189423088068c4b 0x14a427b82cb05c2 0x17841f584a11026) (w 0x42c201473387e2 0xd361a3834c9033 0x1fa61f587e90a51 0x134413f8219102d))))) (q (q (q (q (w 0x14da40bc7710a16 0x11ec1f480430112 0x20cc29b481d8686 0x1034269808b05ee) (w 0x15f440b848b103a 0xfbc1f6856b0ada 0xc54187831707d6 0xdfc1e383c90802)) (q (w 0x17ec31586330c76 0x18bc045c39d0c5a 0xfbc40e856c902f 0xf241f1830f062e) (w 0x18e41d58343078e 0x122c25084950616 0x17ec31586330c6a 0xf143f9850a9067))) (q (q (w 0xfac40988430ee2 0x18fc1ce8833098e 0xd0c1f147718c5a 0xf8c1b484008fe7) (w 0x1dc4425c3c706d3 0x18b4317839d102e 0x5c18d47718c7e 0x5e1bf83730dae)) (q (w 0x18a416581b70571 0x13a43f685270256 0xfac2fd863309ca 0xc6c1ed84cc8637) (w 0x5c1a183df081a 0x152c2b585710afa 0x12cc225845508a6 0xfbc3158633095e)))) (q (q (q (w 0x115a00bc37f07da 0x1324285850702e6 0x16042c481bb0816 0x1fcc1cd854b0ace) (w 0xe7442541738686 0x18c43b8834c8377 0xfe41fd830a8637 0x18ea1cdc529069b)) (q (w 0x14e42c547719012 0x18fc04580168fdb 0x210a00bc62d0c76 0x5c2458813077a) (w 0x1fda00bc3eb098e 0xc141e9408b82b2 0x5c31e85570fef 0x18ba00bc62d0ee2))) (q (q (w 0x18e42abc7f3073a 0xb7c2924817892a 0x141c08584e50bc2 0x84410784490c4a) (w 0xe042d084c1097a 0x213e201840106f2 0x213a3dbc3bb0f6d 0x11da40bc63f102e)) (q (w 0xecc407c343101e 0x128431c830b09ea 0x214631a848b0296 0x2144429c7b707a5) (w 0x5c31688170c7a 0x20ca40bc6310636 0x210a419c62f073a 0xd1c26388330f6e)))))))) (q (q (q (q (q (q (q (w 0xc6c00b881707d6 0x170200bc6310c5a 0xdec0b9431b821e 0xbba0b9c40106fa) (w 0xa3c2854347821e 0x7fc2b5812b09d2 0x12bc259845508a6 0x205e1f683ef06fe)) (q (w 0x205a419c107080d 0xc0426388430916 0xfac1bf8833002e 0x18ac2fd863f1012) (w 0x5ac09548178c66 0x213e24a884e9067 0x18cc42781730c71 0x205c31d863f0c56))) (q (q (w 0x213e12b82c482e7 0x1702428c409099d 0xe042d081190fa6 0x5c083840706f2) (w 0x210e1808842802f 0x122c24a881d0c71 0x5a40ec5fb0c56 0xc3c2b6881d1086)) (q (w 0xe741e483c7062e 0x131c31586330c5e 0xfb41f783eb0c7e 0x18ec0b983f10bc2) (w 0xca425e4017902e 0xccc25f4173865a 0x128418548178982 0xf9c01e8376903b)))) (q (q (q (w 0x10e400c82f70a5a 0x1c442be840f0796 0xe7c200837b0ad6 0x210e18a884b072e) (w 0x20243f048558c6e 0xf2c00983768fc3 0xdec3e38857862e 0x11ec200804306fa)) (q (w 0x1f8431c834307ce 0x212c2fd86330916 0x104c31b47e18c5e 0xbfc190881b1086) (w 0x18ac31984750922 0x212c1ca863d0bf6 0x11f418a813c9087 0x14b401e804306ee))) (q (q (w 0x15ac388857d10ae 0xf9c200837d06f6 0x1f8442186390686 0x18bc425839f072e) (w 0x5c2fd862b0c66 0x1f8636d8638807b 0xbc2421c4130905 0x934275485983e6)) (q (w 0x564222424d8a1a 0x936126850690b7 0x1b5a42ec24f05dd 0x1f8242fc3c707b6) (w 0x18f431b813d0336 0x18ac319856b0afa 0x163c1268449062a 0x217c186830f05fa))))) (q (q (q (q (w 0xfb41f7862b0c66 0xc8430c88268337 0x102409e857d0ad6 0x125431c834308ee) (w 0xfbc31586330916 0x18ec31b863d07da 0x5c01e862f0336 0x5cc42d42fd8c7e)) (q (w 0x142c18584610ec2 0xb7c27284f50c4a 0xbf4294881305c2 0xfc42f083eb0c6a) (w 0x18ec31b863d0e66 0x5c01e862f0336 0x11ec31c42fd8c7e 0x209230cc48b092a))) (q (q (w 0x186429487e90596 0xddc1be87c7007e 0xf6c1ee885706e2 0x18ec17e8315078e) (w 0x17ec319862f0336 0xf41f783eb0c7e 0x13dc26f4017802e 0x14da01fc22d007b)) (q (w 0xdd41b880410026 0xbf61be856a8337 0xfda30cc2df0c49 0x13721fbc5670aea) (w 0x5c3184575872a 0x12d41aa81be802f 0xcb421f41bf895e 0xd6440d432d888e)))) (q (q (q (w 0x8fa1aac4131086 0x18fe16482c704a6 0x1cce1bf87030c75 0x1d8619883370e05) (w 0x1f8627b823109bd 0xf1a070c0e1058d 0xe541e34813862a 0x209e0d282c6904b)) (q (w 0x1c0c40d845f082d 0x8d413b485b892a 0x142c3ba82ee90c3 0x219629c859290c7) (w 0x1162433c37f0809 0x940b144598b06 0x160e2508522804b 0x9621f80250879))) (q (q (w 0x9f413d82510481 0x21ae1f5840290d3 0xc2a436c27f0a29 0xcac400486f88ce) (w 0xf3c1854871887a 0xd7436c487387a2 0x5f431246d98776 0x12fc27d8519038e)) (q (w 0x12543bb845d0a52 0x21de12c862490eb 0x21e624e87450a51 0x145243dc17108b1) (w 0x14a243ec4fb0536 0x149a43fc49d05b6 0x220e27d888185ae 0x22161638097047d)))))) (q (q (q (q (q (w 0x8cc13e48878586 0x222e3f186249113 0x223624e82e10a51 0x18940e0884d090d) (w 0xfac28c84fb02fa 0x21d422e8803097e 0x20da426c39d092a 0x11242be8513081a)) (q (w 0x217c18781bf0ad6 0x18ac31983ef07da 0xdfc1ce842d08ea 0x5c0dd884d0c76) (w 0x186241bc63d0c62 0x18ba30cc5270f86 0xa7c3124837906e 0x12bc224851910fa))) (q (q (w 0x1462426c48b093a 0x146243ac465053e 0x125423484bf02fa 0x9243b284ce911f) (w 0x43c0ff82ef0256 0x146413f82a50b82 0x12bc313856b0892 0x122c42687d90966)) (q (w 0x5a42fd862b0c66 0xae23b2c88f0c76 0xd141ef8555033a 0xc4436986d70b0e) (w 0x146422481bf095e 0xbbc178827f03fe 0xfb41f7862b0c66 0xcc06441bf86fe)))) (q (q (q (w 0x17042d082a50b0f 0x6fc083810f0222 0x1fa429486290596 0x223c31d837f0eca) (w 0x186427284fb0c4a 0xfb41f885e1111a 0x5c23a83eb07de 0x20dc31b863d0c62)) (q (w 0x70427d8624837f 0xd5c1ac84c10eee 0x223c241881b090a 0x6fc20b8771092a) (w 0x18920dfc017106e 0x14a430cc2df05c2 0x1b4e1f583f10bc2 0xdfc257848b1012))) (q (q (w 0x5c22e84650c76 0x1dc631887658892 0x102c21983150c5d 0x18e431e87710c6e) (w 0x222a3ecc449037e 0xc9443d48378946 0xdfc36b84b3095e 0x18cc24588370c76)) (q (w 0x20de21685030c56 0x12f421e83791051 0x1b4c0bb84429053 0x20a431d86d7061a) (w 0x144c28c84fb106e 0x1702221c3ed07de 0x189c15086d3868e 0x9fc26782af0446))))) (q (q (q (q (w 0x18a4289851909ca 0x11dc23e848b0fd2 0x18f422186370816 0x6fc31c83430822) (w 0x110e3ec80170c62 0x18f2314c4a70a51 0x18c40df86390aae 0x10ec13d41bf8886)) (q (w 0x178430c85268887 0x9ea2abc3eb07e2 0x22342f047d982b2 0x1cca2f0c3eb07e2) (w 0xde4261473386f2 0x20a614f87d88fd3 0x18bc0dd85e10c4a 0x1dc443e863d0c62))) (q (q (w 0x104443845e1802e 0x1dc40df85e1106f 0x213606681048bc3 0xfa4083887b80c6) (w 0xc2a445c40706e6 0x14a43db82cb100e 0xfac31a8761092a 0xc3c05b82f68c6b)) (q (w 0x222c42f83c9062e 0x6ec1f686350c76 0x18cc399862f073a 0x6fc31e86310bf6) (w 0x20dc2f086270ee2 0x204a0ddc1bf0ee2 0x18dc31781bf873a 0x6ee31e86310376)))) (q (q (q (w 0x16822f0c41310e1 0xde41c084c1041e 0x52c1aa88048b43 0x734293414b88c6) (w 0x189e245852486ab 0xc2a30cc6190fcd 0x8d4162463586ba 0x178419088548e67)) (q (w 0x18ac31984750922 0xe540dd84c70bf6 0x209426e45fb9096 0x18ae31b8415062a) (w 0x18ce279823109c1 0x124431b83951025 0x52e31783370296 0x18dc18a885f0bf5))) (q (q (w 0x6ec00b814b0bc2 0x1ddc31d45e18c5e 0x52c2fd85e107d6 0x18bc0dd801709de) (w 0x1e44407414b8c62 0x20241ca83790c76 0x5c27787f30802 0x1d940a586390376)) (q (w 0xa9416586d28bc3 0x17841f585570a4e 0x13bc3b2851504fe 0x18bc31581bb002e) (w 0x52c0dd801709de 0xa8c18d414b8c62 0x16c03f431b8c4a 0x12bc30c86268aaf))))))) (q (q (q (q (q (q (w 0x11243e1837f080a 0x6ec0a584ef0a26 0x128c29244af802e 0xc6e18d86190bc3) (w 0x18e420a85750fe5 0x144c257863b08ba 0x5c0dd814b09de 0x14942d088768aeb)) (q (w 0x15d431845a1892a 0x18ec18d84050b42 0x13bc28b87c3095e 0xc6e00b81bb0296) (w 0x201429381cd10ed 0x1f0c28b831b07d6 0x5c0dd814b09de 0x13743d584de802f))) (q (q (w 0x6ee04485348297 0x59218dc18108dd 0x13b20b2c46908ba 0x92e26684d30496) (w 0x1492257c4f90615 0x177c1854575893a 0x147628e85128b43 0xc622efc17f006d)) (q (w 0xc661e483c70036 0x17ee24a876110a5 0xff22b8c54b0ae1 0x80429c46198602) (w 0x91c11341ff83fe 0x18961ac879c8403 0x12543b087b70615 0x18ae17f87f68c4f)))) (q (q (q (w 0x134a318c2390591 0x15ac2c846378432 0x18ee13f87948c73 0x1b4e23282a50a31) (w 0x58a3b0c379080d 0xa3c29c476582ea 0x1e4618284a88ee3 0x101c28684ad05e5)) (q (w 0x1eae1ce83c8895b 0x14323f3c39d078d 0x5c31647f785d6 0x18b637b82c4802f) (w 0x149a403c4fb0a2d 0x1b64289480f89f6 0x13dc29348258a46 0x212e27b8524906f))) (q (q (w 0x214e18583630979 0xf9242ac4090869 0xb742f1485f81a2 0x364300487787e2) (w 0x22460c581dc9117 0xb22449c2950cad 0x104c24448958352 0x222e06d888a912f)) (q (w 0x14ca44cc1ad0591 0x124a44dc1f503ee 0xfc440c435386a6 0xb3414682ee913b) (w 0x1c9e1c68726913f 0x22860fa81f70255 0x228e16382530591 0x1934006800b0c01))))) (q (q (q (q (w 0x229e1498538914b 0x1d9601081e70ec9 0x2292454c3f107c9 0xecc26e48a5800e) (w 0xb7429448ab877a 0x22be03881ee915b 0x22aa458c1a9058d 0x12ec0f748b38826)) (q (w 0x81c0f644bb8876 0x22de1d983a8916b 0x7c245cc2950a15 0x149a45dc1ef0a5e) (w 0x8340f748bd85be 0x23060aa843e917f 0x149a432c86509d5 0xd6c1a548c387d6))) (q (q (w 0xf62462c489090a 0x9321ebc3d70602 0x1934452424d8c72 0x18e611c82c487b3) (w 0x229607c809301f9 0x137a463c17b02cd 0x7aa464c23109e6 0x25c16148cb82aa)) (q (w 0x71c26048cd858e 0x234609f81f0919f 0x12ca469c223099d 0x235e24388d58916) (w 0x236609982070e79 0x8ea46dc3570725 0x237627184dd04ae 0x237e0f8804f1175)))) (q (q (q (w 0x9ea470c1a70c7d 0x48c0f848e382ba 0x71425f48e5824a 0x23a608785cc91cf) (w 0x1112475c19503b5 0x50c3a948ed866e 0xd8c1fe48ef8292 0x23ce293852511e3)) (q (w 0x1af247ac22309a1 0x88c13748f78e7e 0x23ee12b852491f3 0x1d4a47ec1fd0fdd) (w 0xad217dc2fb083a 0x240613788ff83aa 0x14a23bdc2530ef5 0x8c22349038386))) (q (q (w 0x1e3423d49058042 0x242622e843e920f 0x1f42485c13f03b5 0x102c35247d186f2) (w 0x243e20584ce921b 0x22ac488c4ef0295 0x127416d85249227 0x1bfc1288427024e)) (q (w 0x244c28b87c30a26 0x13bc26f84dd0136 0x12141ad84889227 0x245618a837486b7) (w 0x121248bc17d0a29 0xdfc1b949198932 0x2c00385729237 0x1c302491d8d72)))))) (q (q (q (q (q (w 0x7aa48fc6630016 0x2c00381250246 0x7ac02488309243 0x3448f404983da) (w 0x247e1f585289063 0x122491c0e5058d 0x344904925919a 0x249649282c69243)) (q (w 0xf042804927833e 0x24ae29489298a4a 0x4c2496c15b04f9 0x492497c07500ee) (w 0x7ac0f781a100ee 0x70c1624931840e 0xcb418f49338592 0x24de209843e926b))) (q (q (w 0x138249cc2590585 0x5dc0f5493b8132 0x24a443f493d82fa 0x111a43fc2db093a) (w 0xb6c4434929861a 0x13841da83a8927f 0x14024a1c5271283 0xd5429147938f26)) (q (w 0x7c40d188ba86ab 0x10a41fe8522928b 0xc2621583070612 0x12124a3c4a311b1) (w 0x252e0d18949893a 0x25360cf8783058d 0x1a2249cc2511271 0x9f21c5c3810716)))) (q (q (q (w 0x94413e494f8246 0x254e1f885e492a3 0x12fa4aac3f10bc5 0x5dc0b34957892a) (w 0x25660f681eb00ee 0x3a4adc34306e1 0x257603b807300ea 0x101a4afc2d90019)) (q (w 0x120429249618702 0x2596277852492c7 0x1fc042836100c1 0x3243ac80c080c3) (w 0x1f1a3acc02f06c3 0x12a21a2c345067e 0x18ac062496786c6 0x25ae0bf80c092d3))) (q (q (w 0x17a4b6c0e30209 0xd9607980f706ca 0x23124b7c0dd0209 0x109c40049718352) (w 0x24ec31c43038606 0x14944b385268c73 0x7ba4b3c25d1277 0x22ba4b9c90502be)) (q (w 0x12dc1c8497582a6 0x18d24bbc35f0666 0x68c48c46358782 0x145c19b880a92f3) (w 0x72c0f5480b8a2a 0x12c0d9497b838a 0x4cc49e897d83de 0x12c24bfc17d02ee))))) (q (q (q (q (w 0xd406149818896 0x125442087769307 0x149431a85289083 0x261622e84be8c6b) (w 0x261e27d82d70a49 0x14924c4c3790809 0xd0c1f3498b892a 0x263e1c7830a931b)) (q (w 0x1b6a4c8c19508f1 0x10fa4c9c3370656 0xb84295499588ca 0x43c3f74997869a) (w 0x266620584388fdf 0x9024cdc12304f5 0x136612b84d90136 0x1bea025c04b03d5))) (q (q (w 0x12c0f746fb8356 0x17e1b3805e8097 0x26760c0817b03dd 0x267e071822f0589) (w 0x109420a81551241 0xbd418784589343 0x1e342594459883e 0x1e361bf880907d6)) (q (w 0xf9a4d1c49b0a51 0x13f418549a587e2 0x32e05280ca89fb 0xbc24d3c4ff0615) (w 0x26ae16889a98216 0x32e43982a30195 0x26b617f830507a9 0x251a093c00d024d)))) (q (q (q (w 0x48417d49478272 0x21fe09b887e85f7 0x265a405c73f1015 0x4d43ac49978272) (w 0x116618a84588eb3 0x23ba065c13b0195 0x107c22748ef8236 0x8e611c8638889f)) (q (w 0x238231cc13911b1 0x143ac48d98012 0x216e17f885a8eb3 0x20c2470c2d105e1) (w 0x56c43448318cc6 0x26c624a8652935f 0x1b6e36d84130ffd 0x130c25f835f0725))) (q (q (w 0x1ffe20584348727 0x17a23e7c0030f9d 0x6ca4d9c59d0702 0x26d60f5804b038a) (w 0xd2a4dbc315086d 0x94c13c49b986ae 0xc1c214881a9377 0x12fa4dfc425137b)) (q (w 0x18e24e0c4270852 0x18e60e681c30e0e 0x270e0ae81510e79 0x202a4e2c4ef0a29) (w 0x8dc13e480b89de 0x26961a189a4938f 0x11ca024c04f0091 0x324e4c43f065a))))))))) (q (q (q (q (q (q (q (q (w 0x13c08249cb8456 0x52a4e6c07503da 0x14c0d749cf8b3e 0x274e24289d18906) (w 0x210c02981c1035d 0x5d413d49d58e42 0x9ec0ad812293af 0x14524edc9cb13b3)) (q (w 0x3447249dd84c2 0x2c006857a93bf 0x278e35e89e1800e 0x11f249ac935088d) (w 0x8b413c49e58686 0x27a60d181ea93cf 0xb124f5c33b0071 0x120425f49ed88a2))) (q (q (w 0x27c625184be93df 0x128c29449f38892 0x27de1ce84cc93eb 0x1e4e25187930bc1) (w 0x4a24fcc1c50585 0x1094003800b001a 0x27f6114812693f7 0x15724ffc00d0245)) (q (w 0x8340f6455d8a8e 0xb1c16c89fc9403 0x1c40f84a038592 0x281e11a8278940b) (w 0x55e0ab89fd04f1 0x259a0ffc1ff0ad9 0x1e442804967826e 0x145a3c8c93b1256)))) (q (q (q (w 0x1462504c4f90776 0x9da198c3330662 0x5644fe427782ba 0x9c2505c27904f6) (w 0xa7c4fd4a0d8446 0xb5c1624a0f8536 0x2c00685be9423 0x284e2e880070ba2)) (q (w 0x3400580070b19 0x54413d4a158d62 0x49250cc29d142f 0x182250dc00d000e) (w 0x1a0c006800b000e 0x145428f84be943b 0x288631a84c0943f 0x1972012c45d0049))) (q (q (w 0x288e332865f037e 0x12a28dc8730a35 0x7aa512c12f02ce 0x1782513c13f0316) (w 0x6cc0f64a298a22 0x28b600180211457 0x2472517c00b001d 0x6944a4491d801a)) (q (w 0x28c60d286ec9293 0x9d2519c1fd05e1 0x28de0448a358442 0x23e247ac39d11e9) (w 0x144a218c5090862 0x1afa51cc42b084e 0xdd41b983150686 0x28f60be82149477))))) (q (q (q (q (w 0x20c040817f0429 0xa8c1528a1c82ff 0x28fe3a089d8842b 0x25ea520c0731401) (w 0x72c041497b82ba 0xfac07c4a43839e 0x291e0a981ee948b 0xd1a524c0770209)) (q (w 0x8243064a4b852a 0x58413d4a4d840a 0x29461938506949f 0x76c0ee8015029d) (w 0xb3c16688a6802b 0x53e0fe82f10dde 0x229e21f899d1391 0x52529c32d0615))) (q (q (w 0x1b7252ac5330aa2 0x154420180150762 0x53c167856d0a66 0xa4c14782f1032a) (w 0xdfc33e40158dde 0x14cc2a8814c94af 0x23e41668019029b 0x1546111827105de)) (q (w 0x1da452cc1ab03d9 0x1ce603687388ed3 0x145252dc9051269 0x5544ca4a5d88ba) (w 0x183252fc413132b 0x1d2a530c20b040e 0x364082474b8892 0x138c1db83a894c7)))) (q (q (q (w 0x299e4be88ca94cb 0x1832534c329063d 0x255a535c2df05c2 0x205c1a64a6d88c2) (w 0x1d52537c4a30a52 0xcd4261475589ca 0x126c4da43358676 0x1f0c4e2887302f6)) (q (w 0xe0c0ff4a71854a 0x30400e875a83ff 0x29ce12c825f018a 0x1052463c021118d) (w 0x183253ac8730936 0x217a41bca6b106e 0xebc276485f87e2 0x1a643df85a8875f))) (q (q (w 0x12fa53bc20b0412 0x5ac0a64a7988d2 0x88c2ac8a0d0032 0x1dac21882cd059e) (w 0x182c348869d0e16 0x191c34d8223099e 0x10c64398518829b 0x283615284a108d2)) (q (w 0x283453dc4a30c19 0x46402f4a7d8d26 0x95c07b80fb0a56 0x2404b8095026e) (w 0x17a11ec243047a 0x3dc07d8119039e 0x23740048097012a 0x149c29484d709b2)))))) (q (q (q (q (q (w 0x82441b405f847a 0x29c453540fb840a 0x1a4c27788050a4e 0xbbc0f9870b047b) (w 0x191c111869b05e2 0xa1417742438cba 0x191c12185cb09b3 0x9d400d83768487)) (q (w 0x19f4031813f0686 0x14b40ce81ed03d6 0x62c0db85330aaa 0xbbc15a82830502) (w 0xbc415b80d501a6 0x1a44338868f10b2 0x74c323865d0c16 0x33415b419d8486))) (q (q (w 0x172a0dbc0a501ee 0x88c0db8243821e 0x82434d8a6b0c1a 0x4442d480fb040a) (w 0x213415c40fb820e 0x41c0f6818b036f 0x3ec08885a900e6 0x3ee32e8647033a)) (q (w 0x29dc27d81cb0c19 0x191c0f9876b0d3a 0x3ec16585290a4e 0x1a74385850a833b) (w 0x67429384e5047a 0x15420cec0fb0596 0x12cc0b8842f05ca 0xdfc3f283db06e2)))) (q (q (q (w 0x133c268869910ce 0x53411184fb14fa 0x1394245819d0d36 0x1a3c33e85270a52) (w 0x74c323860b0d22 0x197407d82cf0596 0x6760f982f2829b 0x1a7211ec5cb050a)) (q (w 0x149c27284ef0a16 0x14ae06a82ba885f 0x14b40f5868f0316 0x23e409f816b0a66) (w 0x9c43f780ad0162 0xa1430586910ce2 0x8f4217869b0446 0x191c0a685cb050a))) (q (q (w 0x3ec16682cf0596 0x97406040ad8cba 0x29407e852700f6 0x90c10282090c1a) (w 0x2c608885a9020e 0x299427b84811341 0x23e434d414d838a 0x7b409f814d02d7)) (q (w 0x298c293852903de 0x90c32e864700be 0xb9c2d480730162 0xb2c05681070222) (w 0x23842f5405f81f6 0x7cc32e805f015b 0x2c602f85eb0216 0x149a07dc70b05dd))))) (q (q (q (q (w 0xb4407d414d89de 0x29740b3423d8216 0xb8c516813504b2 0x20143bb81cd136a) (w 0x1e1c34d424389de 0x191c11e8243085f 0x1eec05885eb05a2 0x10ba058c65d00be)) (q (w 0x1a6411e80b1029a 0x1eec1f8810b10ce 0x17ac168867d0d1e 0x17e323865d00be) (w 0x1a62058c11105e5 0x16a410682439012 0x11ea217c1f30162 0xd0c2ac83e70566))) (q (q (w 0x12544da8697027e 0x90c32e88170916 0xfac349834d085e 0x8f42f542438d3a) (w 0x17c323870b0486 0x8f632e868f0cfa 0x16a427d886d0161 0x81c105820d0c1a)) (q (w 0x1492121c1f308ce 0x29ac30684fb11aa 0x1a640f982050412 0x16a40888404885f) (w 0x90c34c837f085e 0x90e1f58693069a 0x7cc12189ab0bd5 0x1d0c28e88168487)))) (q (q (q (w 0xa94306442f88ce 0x1fc065833100b6 0x172c0398035010a 0x41c088810f0b52) (w 0x10bc34c837f080a 0xfac349834d07f6 0xcc640c85ea80ff 0x19f411e824300fe)) (q (w 0x17e32e805f07d6 0x1fe0c2895712fd 0x205c510423d94f6 0x14761f884048487) (w 0x78421c8195081d 0x14ec05e80130036 0x86c110889b0a9a 0x51c137827311f2))) (q (q (w 0x10e4192845a8aa3 0x28dc15b4325886a 0x139446942218442 0xa240a0826e8aab) (w 0x20de03181048513 0x2612436c1950569 0x154417648d38916 0x1a4434e870b1496)) (q (w 0x1542510c6470c16 0x21b2516c2ed068e 0x244c38f86970432 0x112421a8409146f) (w 0x191c0a384ef0a2a 0x11244ab869894e3 0x77c21b81f303fa 0x4ac29a80130036))))))) (q (q (q (q (q (q (w 0x9d434b8193031a 0x1a6c111886d056a 0x9fc141828114e2 0x1a443388221145a) (w 0x288432381470c16 0x288602f862f0cba 0x65434b84950e41 0x2f400981e10316)) (q (w 0x86c34c812b0a82 0x9cc0fe81f703ea 0x88452582ed0ab2 0x191c32e860b0d22) (w 0x19740b5805f0c5e 0x354347416b8c8e 0xad415c87510443 0x19c417681f503aa))) (q (q (w 0x51432e860b0d22 0x17c31786470282 0x292e0ea82ec945b 0x1c2c34a8a2d02d5) (w 0x1a620b5ca210d3a 0x122c0f981fd130a 0x1a5c0ca847903b6 0x1a5451b84090826)) (q (w 0x1a5c24d8720946f 0x172c436818b10e6 0xa1413482b50a9e 0x191c3498a2d04fe) (w 0x17c3178695146e 0xebc2694a2d8cba 0x164c20683af899e 0xa0429985390a9a)))) (q (q (q (w 0x292c1374a378506 0x21b415a818d146e 0x1a44516869b0446 0x18bc323865d0c16) (w 0x244a516c50300be 0x28b40b54a4b8826 0xec4275416b9442 0x164c2a8828b08fe)) (q (w 0xabc0ed81f70a72 0xb3c0a3855911f2 0x19c33e428b859a 0x76c00981f70ea2) (w 0x156413982af03c2 0xb3c30586910ce2 0x137c3aa843e89d7 0x7f437a45518826))) (q (q (w 0x11e41a780410926 0x1d442a8869708fa 0x162c3388219055e 0x182c16786910a72) (w 0x1e5c21f4551859a 0x1d46385869d0826 0x11f415d80450375 0x9c43a88697032a)) (q (w 0x14cc2a6813d0aa2 0x4fc0a281410256 0xb3416784c709d6 0x1a74385828b0d2a) (w 0x191c02f862f02d6 0x19c4348860b0cba 0x14d40c9852a8377 0x134c273808d0746))))) (q (q (q (q (w 0x11ea1d1c56f099e 0x11420388fd06a6 0x22405e8535021e 0xe8c20681950576) (w 0x14e42a0854d0b16 0xa240a2812b0a66 0x1a6c111827111f2 0x1a44338828b0376)) (q (w 0x17c31786470c16 0x19740b582cd059e 0x172a022c70b0d3a 0x144c0fe88730fde) (w 0x10d424a84490d32 0xfec0a58409082a 0x13bc4b2814d07f2 0x2f60a3842d0d26))) (q (q (w 0x13b434783b107c9 0x4c29a808d09a2 0x77c2c981930562 0xb94095853903b6) (w 0x88c47c82750506 0x19c40a380bd0d36 0xb3c165860b0d22 0x140c16885eb059a)) (q (w 0x104c4c886968027 0x122c1fc814b0812 0x1a542778965029a 0xb944758a36811b) (w 0x2f611182cf04de 0x88429a80d30d1d 0xebc20681950576 0x14cc29c854d0b26)))) (q (q (q (w 0x2f40a281410256 0x4c046869b0446 0xb2c30586910ce2 0xb442f582cd059e) (w 0x19740b580450a06 0x4e02f862f0c8e 0xc04182859f0b41 0x17e0c681da808b)) (q (w 0x149a05ec09b0475 0x1254260416b89ea 0x104c27a8a528377 0x1494204876e8443) (w 0x65434b84950eda 0x1c12144c2bb0316 0xa2e08287df00de 0x18321a9c4131269))) (q (q (w 0x18321d1c29b053e 0x72c24344eb88d2 0x1294437452b8382 0x263a252c4c10986) (w 0x15462528541871a 0x15be108820f0c19 0x7cc0ee80650b52 0xad404782008b3f)) (q (w 0x36c4ec42018572 0x205c46d84868ea3 0x68c24c8a410982 0x81402d80828eab) (w 0x298c3a881048edf 0x81c31c475180e6 0xa6414e860d0f26 0x21be4e1827a8f2f)))))) (q (q (q (q (q (w 0x13dc46dc2590a49 0x1fe105807e91d7 0x81c0d189c303d5 0x236e12e88da91fb) (w 0x1a4c24a88fd0c1a 0x1f4e3b087d2931f 0x10524e1c69d0b96 0x9de116803d04ee)) (q (w 0x238c4a38a170c19 0x102c269427784ee 0x298414c89c29443 0x57420a4a2d8026) (w 0x944475803d136a 0x28de40b863491d7 0x183411e86390485 0x1fc4c7869311d6))) (q (q (w 0x1e5c4e146398026 0x18e60098a2d0c72 0x6ac0ae84170ed9 0x272c4ec89e70f52) (w 0x21bc47e820b14c2 0x1fa23cbc693092a 0x1414179840703e6 0x102c21a84cf0892)) (q (w 0x238c10c813f0d2a 0x9dc34d827904f6 0x1a7400987970d2e 0x17aa13bc6990c72) (w 0x205c28889970ee6 0xe8c530823d097e 0x4c32e827f0536 0xfac1a68330847b)))) (q (q (q (w 0x298443e884108ce 0xbc2198c0130d26 0x13ec29286398596 0x7cc530887d0972) (w 0x26d23cbc0130d32 0xfac2918435027e 0x112434d840b0806 0x105443e84fb0ffa)) (q (w 0x1a5c00988e30d2a 0x22ac11b83a88f53 0x13bc26f854f09ba 0x18344f98434846f) (w 0x9ec205813f02a2 0x10543d482370d36 0x1a5c00988e30d2a 0x11a44ed47978f2e))) (q (q (w 0xcc425f86fb0eaa 0x1e5c0098693092a 0x8f634c8277047a 0x19f413bc37f080d) (w 0x1bee225850c8663 0x8f631783310479 0x26041c182930a91 0x101c16782cd05e6)) (q (w 0xcdc18d454985e2 0xd3218dc54f138a 0x153c4e2814d066e 0x1e5e27885288eab) (w 0x255a3d4c27f0339 0x125434987a90e92 0x18340e387928e93 0x236c0be89d50f53))))) (q (q (q (q (w 0xb2c17747e9892a 0x6ec40b86350ffb 0x1a4c24a87490fd2 0x1a523a4c27f03a6) (w 0x152630586910a92 0x9fc3a486ef0d31 0x1fa64f380128e93 0x1fa420b89d10ed9)) (q (w 0x12543a481d3026e 0x18e43cb47e9847a 0x604381837910df 0x23ae0f984950c1a) (w 0x1db42f084d704f1 0x4c47581c1038e 0x16a40fd863891d7 0x1ddc27a830b071a))) (q (q (w 0x4cc31a82e3069a 0x23ac0dd873d102e 0x8f424a87490d26 0x70c3c948eb8fd2) (w 0x1db42418053035e 0x74c3f488eb082e 0xfa3f4c495047a 0xd3405648eb8826)) (q (w 0xe3c3c740ad8d26 0x7cc10980ad0f1f 0x26240dd48fd892a 0x4dc42083eb11fa) (w 0x8f40e9865d026a 0x18340e1863491fb 0x1c840dd8a6d102e 0x260624a869313aa)))) (q (q (q (w 0x1ea4009874913ad 0x1db23d4c1d31302 0x183431a81c30886 0x6ec4ab8a6d102e) (w 0x12543f488fd0f52 0x8f43a480130d26 0x1d261bf84b48887 0x11d434e85490cb9)) (q (w 0x8f4221869903fa 0x149c24d82208a93 0xb442f5834d0a52 0x56419682f10596) (w 0x7f432e86930c1a 0x88600988eb0826 0x1c8409f818b03b5 0x884099849d1392))) (q (q (w 0x88634c81fd0826 0x139c26683ad0805 0xe1c2bf856d081a 0x1a6c203814f0706) (w 0x1a642a4842d0442 0x1a4433884750886 0x1a7411e865d0c16 0x8864358528829f)) (q (w 0x2121d6c0650cf9 0x4640198189096e 0x8841d685a90422 0x17ac1658063027e) (w 0x238417886f503b6 0x4c14e865d032a 0x80610082ee8313 0x143422487610985)))))))) (q (q (q (q (q (q (q (w 0x7cc0fa820105ca 0x1a4430681690312 0x19740ca801304ce 0xeb42d44189898e) (w 0x1cf40f9820f0dea 0x197434981330946 0x4c01f81888403 0x6263f68492807f)) (q (w 0xbcc16782cd0526 0xc442b343ad85e2 0x1624219867d0756 0x124c224838d0616) (w 0x12fc26088170b52 0xeb40f981fb03ea 0x264423e848b069e 0x80401f869b0816))) (q (q (w 0x1a4433884ab1386 0x65434e860b0d26 0x5201fc65d0d2a 0x7f42038383070e) (w 0x105401f80158d32 0x99c30586910ce2 0x1a5c32e869d0026 0x11f41a78492807f)) (q (w 0xa4c52a42019322 0xbc416782cd05e6 0x4c133860b0d22 0x10b432e81950d3a) (w 0xae406782268623 0x91416f85eb056a 0x65400982670d22 0x2642067c4c70cba)))) (q (q (q (w 0x12fc21f848b0812 0x130a113c46102b2 0x1e921d5c45f071e 0x138429285270942) (w 0x183411684f7019e 0x4c32e8693044e 0x12843ed40cf8756 0x17ac1a685290a4e)) (q (w 0xeb634982cb05a2 0x1a3c3dd83eb1319 0x19f418584f50a46 0x130431a838d05c2) (w 0x1a4c1d680cf0946 0x1972067c3ab0cba 0x29407b43ad8f76 0xeb4535834d0232))) (q (q (w 0x89c15c860d019a 0x19740ca80130d26 0x13fc132440d8756 0x174144830b0432) (w 0x29407b80fd019a 0xd34009865d0532 0xae2144c1190d26 0x19741658a6b075a)) (q (w 0xd3408c80f88887 0x103406683ad00b6 0x19740ca86930572 0xf1428043ad8756) (w 0x128c02d899701fa 0xd3408c82890c1a 0x110c1d682d10bd6 0x1a6c20889c30fd6))))) (q (q (q (q (w 0x7d42d483ab019e 0xc440f981fb03ee 0x1a5c0ca80130d26 0x1a5c00a803f0cba) (w 0x1a44338869d029e 0x4c133865d0c16 0x21ac4024015847a 0x29ba067c495007f)) (q (w 0xb440d785eb0382 0x120c17880530596 0x1a4c06784170eda 0x17aa029c4950cba) (w 0x29ac067c68f0a3a 0x205c1bc84690c6a 0x14c0f981bb12ae 0x14e0e98693092a))) (q (q (w 0x13bc3aa85e10745 0x50c0c440fd8d26 0x264423e81db069e 0x17ac07e869b0816) (w 0xb2c16782d1059a 0x4c305869105e2 0x50e32e81950956 0x8dc0a7c27f05dd)) (q (w 0x162c24942378026 0x264423e8539069e 0x1a6c205886d043e 0x12ac3058691046e) (w 0x7d40fb865d032a 0x102c10042378286 0x14e407e858b0d36 0xb2c16882cd0bd6)))) (q (q (q (w 0x50c0fb81f5046e 0x14c34b8415032a 0x197430586910d2a 0x121a029c4ab0026) (w 0xe8c0c585190dca 0x1a4c33e81c70b3e 0xde441284f90f2e 0x1a4c24a870312ae)) (q (w 0x4c029845d10fa 0x128c113860c81fb 0x197417881f3130a 0x1a5c009845d10fa) (w 0x128c0b988008287 0x10443fa843d0c1a 0xb2c16885eb011a 0x117443e80fd0286))) (q (q (w 0x4c32e8053085a 0x3f60fe863880a7 0x8f400a80530d32 0x122c52b84b28287) (w 0x17ac3aa841713a6 0x1a4c1d182f105a2 0x8820b9c0130cba 0x74c0b98201893a)) (q (w 0x5ce029869903fa 0x21d40e9c32b0889 0x2b4306846302b2 0x4c292852909f6) (w 0x74c1ea40ad8cba 0x183427c887302b2 0x1a4c43e85150a32 0xd343cd41d38746)))))) (q (q (q (q (q (w 0x126c0e984630616 0xbc416885eb015a 0x2b6009865d0d26 0x2b20e9c27f05e5) (w 0x7f40a181730402 0x8f400a80530d32 0x8942c983ae815b 0x5b402088ef0a72)) (q (w 0xbcc23e86f503b6 0x1a44338869b0816 0x52a0a1c1950c16 0xb340a184ef008a) (w 0x1a5420a82f1059e 0x1a640fe85030d26 0x13ec49d40458d2e 0x7f4485843e8287))) (q (q (w 0xe6a0b9c0530d32 0x5ce349817308c6 0x4fc21f84490961 0x10440b9848b03b6) (w 0x28cc16885eb011a 0x65407e8045085a 0x1a640fe80ad0d2e 0x197411e801500a6)) (q (w 0x27c076828a802b 0x29ac14e80330182 0x56c52681ee808b 0x36c3a887050532) (w 0x14e0398a63020a 0x83c10884f70c19 0xd3440b838f10b6 0x1a4c24a85250a52)))) (q (q (q (w 0x14a41f58808811b 0x235404686990cfa 0x19f4046869906fe 0x114046869903fa) (w 0x23600980530c5e 0x41406687a30575 0x1bd40ed8063027e 0x165c04e40ad832a)) (q (w 0x864066828b013e 0x2b4174886d0572 0x16a408585eb020e 0x4c08785cb0222) (w 0x3f6317865d032a 0xc2a0b9c78f0735 0x334250834d105a 0x1a6415c81730756))) (q (q (w 0x2b40f981fd05d2 0x23434b819501fa 0x18bc022865d0d26 0x172c08885a900a6) (w 0x41c08585eb021e 0x102c23e40458026 0x56022801480a7 0xc92022c29f142d)) (q (w 0x9ea046c5390b0a 0xd0c3c440fd9216 0x89e14385e28403 0x38211bc1fb0ed5) (w 0x2c4a740e1834e 0x8f64fe800d000e 0xa260e681c5058d 0xc461ec84690ca5))))) (q (q (q (q (w 0x4fc0ec81ef002d 0xb4a1a7c1f300c6 0x127c24343a38aba 0x103618a8762875b) (w 0x2812221c099116d 0x136c48944938352 0x12c64398516893f 0x12de0e681c71309)) (q (w 0xbc226dc04303c1 0x26cc203454983f6 0x159e19d80368abb 0xe2c2d3837f0b69) (w 0x162e23284448b13 0xf522c9c3810cfd 0x145c28a83bb066e 0x11a410884c28b2f))) (q (q (w 0x18e610281ec8b3f 0x224c2e1465d833e 0xe042d546e58eba 0x5443d381ee8ea3) (w 0x1d8e0058a1a8ebb 0x1e2627d82a30a2d 0x1e3e0a688f112c9 0x27ea3cbc49b0441)) (q (w 0x2ac063479b8f86 0x1e8e51985f4818f 0x14a23d2c49b10e5 0x119c1a6830b0942) (w 0x1ea628b851909f2 0x247a3ddc14703bd 0x125436547db892a 0x12542d947e98d9e)))) (q (q (q (w 0x1df426847ed8b6a 0xa6411e477d87d6 0xb6c4fc47f5853a 0x1fd63fa8278904b) (w 0x20b609b81c51109 0x8fc00481b11199 0x216e416893b09f6 0x51c43ec3151331)) (q (w 0x224e4f682c2910b 0x23562348211097d 0x1212470c6b91239 0x209a477c9fb0ec6) (w 0x29d40a5482785b6 0x1f0c4e283cf08ca 0x13bc1188127054a 0x1e2411f48f18852))) (q (q (w 0x6c4250800910e6 0xa2421482c710b6 0x23f62c4840690b7 0x10a416b8127141a) (w 0x247625986a69217 0x2474259851d0be9 0x216c24a85890f3e 0x5c144848b1216)) (q (w 0x1012485c28911e2 0xd74260891d8b12 0xfac1e081c107fa 0xb6c2948525058e) (w 0xd6443987c2923f 0x244c243842513f6 0x16aa4a7c80509de 0x29e409349818a92))))))) (q (q (q (q (q (q (w 0xbc42d781f30daa 0x6c446682cb0a92 0x263611f8009002e 0x16ac1c081fb10dd) (w 0x1fec3d1486f8cfe 0xd2c20b83570bfa 0xb2c15e8487090a 0x244c6886f0442)) (q (w 0x261c48f803f047e 0xbc23d1c0171216 0x1454234886f8f3e 0x10a428f8763054a) (w 0xfa485c2cb002e 0x1940ee403f820e 0x19fc2d5891f83f6 0x263e2a485a6931b))) (q (q (w 0xfc44cbc39d0fe5 0x15242ce85b70b66 0x1b541bc81ba8a93 0xfc4178840503e6) (w 0x263c2a4891f0b3a 0x242c01f8017131a 0xb2416582db0316 0x41c3d182c51422)) (q (w 0xfe08b80ff0226 0x70427c8a370949 0xb6c14482c70bc2 0x1e8e16d89f4894b) (w 0x1572485ca0d11a9 0x16aa2aec40307e2 0x15743558649046e 0xa1c2d1455d802e)))) (q (q (q (w 0x45c2ae498d8b72 0xfe01f81070226 0x1576285877f0805 0x154a3dac3eb0f69) (w 0x7ec0ed455383fa 0xe4c47e49c38b4e 0x5d40bd851907a2 0x129448e49cb8542)) (q (w 0x27f4144852907d6 0x1296150873f1396 0x14641e8839310dd 0xb6c093817502f6) (w 0x1cfc00b84a50596 0x9e413d82290542 0x41c15080ff022e 0x154c2bb44a5807e))) (q (q (w 0x122c00b8791035a 0x1d0c063491d9256 0x5ec48e83930602 0x49c0ab817902ea) (w 0x24ac0c582891386 0x1d0400b8713058e 0x4fc13c8229046a 0x21bc00b40c784f6)) (q (w 0xe4e2a4898082af 0x105a0abc49502ad 0x55c24284251416 0xb6c15e898f0726) (w 0x9e411a80c70596 0xa2449540c7802e 0x1c4c1628127046a 0xa7414c823d05b6))))) (q (q (q (q (w 0x3fc08b8309018e 0x129401f81070226 0x158443e858c807f 0xf1405540c78ae6) (w 0xb5442740ab8126 0x5c3cf82f282af 0x49c3b182c8857b 0xe0408980ce8727)) (q (w 0xfc083867d0b52 0x13041c683fc807f 0xfd41f9856c819f 0x1e8c1e080ce87e7) (w 0x33e10785e10946 0x1fd201fc117007d 0x24429643f5904a 0x19c1b583e707c6))) (q (q (w 0x1cec13d409180d2 0x1fd21b5c29d0422 0x147432f44a593fa 0x16941c081130bca) (w 0x17a22a4c1070cb6 0x7ec17882d112c2 0x16743fd85aa8e77 0x41c08980170e76)) (q (w 0xfe08b803f0a92 0x9ec332813f136d 0xa8428c844908ba 0x1cee39f87548a93) (w 0x17ca3cfc16512ad 0xb443988965092a 0xb844fa47fb8596 0x19fc06885e8909f)))) (q (q (q (w 0x21f6439878890df 0x157236fc3ed0dbd 0x107c283491d85ca 0x1dc417749818846) (w 0x101c201837d07e6 0x4fc13f827a87e7 0x1fb23b8c1df05e6 0x15aa3f6c48b0402)) (q (w 0x14624c7c3ef07da 0x62c0f049c388ba 0x19443ed84029397 0x9fc2ae47db8ca6) (w 0xb0c412876293a3 0x20944168126904b 0x83c47748258e26 0x221a416c4950376))) (q (q (w 0x292c41288ef034a 0x14a40a6882491df 0x1e2447748259106 0x1e3a4eac7130da6) (w 0x17da3c7c54f079e 0x16c07c49d787e2 0x3041df873693b7 0x3451747378192)) (q (w 0xb6c1c949ed800e 0x95c093439385ae 0x9ec00e873693e7 0x942b049f584f2) (w 0x1c00689fb0016 0xd427e851693f3 0x260a065c0cb10e6 0x22941fd834d10e6)))))) (q (q (q (q (w 0x16c1708139013e 0x32c1fd852689fb 0x32e15184fb05be 0x1462452c2e113b5) (w 0x276e439830b08ce 0x9e24fec0a70615 0x1cfc2368a05824e 0x2940604a0b8542)) (q (w 0xc2c19d80c89437 0x21cc28c851709f2 0x18a219dc2a10e7e 0xcec314c2e107f6) (w 0x145c50584ae8677 0x1cfc43987890a32 0x5ec13d44af8542 0x1c0914a0b8a32))) (q (q (w 0x1cfc505827b0016 0x28b60bc80c09417 0x3de05282df01ed 0x9ec003801d1435) (w 0x1d7c3654a2f8ff2 0x4ac0c682b48ebf 0xa3c14982790432 0x11244234a3784fe)) (q (w 0x33e53780ce908f 0x5ca2c3c29d0b0d 0x1fd240ec3ab103a 0x292c3604a4d846a) (w 0x1274170896494a7 0x16c0198a1c94ab 0x1daa52bc083010a 0xa6413c4a6b83fa)))) (q (q (q (w 0x13443bf83e494e3 0x10244944a75873a 0x29e61a5848694ef 0x29ee0c28177087d) (w 0xa0c14080b7031d 0x29f601980c0831f 0x9d413780b9031d 0x76c0c582c30432)) (q (w 0x42a180d6831f 0xd6c072834a8003 0x62c20482c70912 0x51c18a81db0872) (w 0x12264b785e281af 0x23c425185530d4d 0x13bc4b289430916 0x11743a486a68a87))) (w 0x150c208843f0892 0x63c09f81470d46 0x1a94339869f0d1e 0xa87)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,12483739734),(10,1523798),(11,1425454),(18,75264524642109965081100456),(30,133605830860978),(31,11678261401),(34,136901480013993),(36,792729752087707787),(37,96768768655499),(40,129207784136843),(41,517972787932512298),(47,265738769448411174),(48,435806883542358030672054009992),(63,1085469777194246313),(69,127005875314841),(70,19940691821695221934719340174572306466),(72,7890085144293779429479474461425679),(85,1103480875222524053),(86,6752228965745907073071),(88,3758489617),(94,950361788171845811),(99,4908922549540711499245010031337510),(101,75264044801547781702623377),(103,72846193193858565427011729),(107,4766831778833996340730666189979695),(112,846779546028187787),(123,8117382631936224346265),(125,1116992768917864480),(126,828762939971723306),(145,91819019944070),(146,94018043199622),(147,1026919683100868776),(148,124804368777350),(149,14905419600110310195234),(150,92918531571846),(151,95117554827398),(152,99515601338502),(158,194621209362531),(161,9187559541273404022956),(165,134156727894228),(166,136905506914492),(167,12415631392),(171,1103484725190959258),(177,819750800968704134),(178,9187564044322335940742),(179,1035927981128999046),(181,133605428469948),(185,72846488535441069550313617),(191,594274089419844137426158207116),(196,277331515718200797126260490274),(199,31240650976490800638201225251018629158),(205,1012659133566734209357168435218),(206,11878727712),(215,837765199746654346),(216,1053937981860438154),(217,1053944578930204810),(219,720654009731866666),(221,132506923434160),(223,517970588104056911),(233,12415533088),(252,544997684566941737),(255,2292159898610926742703633380810786),(256,3984978655114472939567),(266,1121498023584800846),(272,15839232032),(275,819740902209036316),(277,101167352160403),(283,544965794635972625),(284,1099011912359174291),(285,837769598330101906),(286,8412557571359268765864),(287,1089971177462849682),(288,1089973376486105234),(289,1085497267870728368),(293,13724918086023686815826),(294,299615947730294216935980204098),(309,4280162584141565976599),(315,7583948832),(324,130304678666394),(325,5903651742052110180438),(350,1080959577744670752),(379,2028466290842674116885172300431366),(381,29922832695026112912244742),(382,122407428963142850071593026),(385,15504023778),(388,1876124),(392,75264229273503114548084790),(396,12027736551054878818376),(397,9187573055373639614641),(402,108807751488354105707266086),(406,127008761258150),(408,7584006176),(410,132504641470601),(413,9187302802557660012697),(418,2028466291749516073564784185065478),(419,4026990617),(422,125359158263965),(423,3288653839),(425,1094503917570801798),(426,16376365229),(429,129207784546474),(432,55617229250801190030164104),(434,465517444485211665817465389194),(436,414381199000723527),(437,8892267492867153535121),(453,16106790929),(457,1026924631440031898),(461,1062974869808316573),(465,247606446115881701997610811420),(469,1085494517279621265),(470,1058458625931321514),(471,13724918086023686553650),(475,133605831123122),(491,16644776088),(492,819754099772031030),(505,20106601872821693441633670548578107421),(506,8744783614469987516569),(507,247616118703174372530829410332),(518,3800470679781707800623),(519,194621209395299),(520,16242262243),(522,15705358563),(523,16242229475),(524,3948067152569081397327),(535,1121528813199106224),(536,9187523509178923942041),(545,14564352155),(551,2454431560583041301546289728946210),(552,1053937981860438171),(555,13282160193960348811304),(556,297137346941367964621597106216),(557,13282196226605859799080),(567,1080992019110232232),(568,74962293209726508034818248),(569,1117024664621220008),(575,753689),(580,6899902026670013857820),(584,8966176081197418266670),(585,8670811983992216232071),(591,9187573052623585460403),(594,8412557571358731862169),(596,1080994218401956012),(598,66528037240864),(599,1121508469683617945),(600,9187577552374452387993),(603,1121528813870096557),(605,72846377854976078946623630),(618,130307362480202),(620,32989040082969),(621,211690075019395083),(629,9187564044322738634838),(630,1675405039931916340),(632,14831714336),(638,75262015565122431941238929),(640,1117027414004367540),(653,75264635327079107953885337),(654,50033148035101),(661,129206173704365),(662,14351864145614343323654),(663,1053944579265749130),(664,14499438098204019736582),(665,14315123789751604543522),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,3186967),(672,1085492868750647441),(673,338960121185687459706809772179939838525487),(674,14499591230488700059682),(675,14794739135668052885538),(676,5050916743697058761083612622872634),(677,14499591248083033849922),(678,3187043),(679,136905506881720),(680,75264524628591469214933137),(681,62129655373871),(682,1103445137201520695),(683,53199119357155448965939336),(684,66524144877606),(686,103362213642272),(687,3350845),(688,1035908187906162790),(689,2028448957264014187361744988487686),(690,3187015),(691,1049431081818857606),(692,3285347),(693,14942313105852063088706),(694,15052993570294320398402),(695,1085466478122246230),(696,12064621030353373036610),(697,1089951383434608754),(698,134156190711981),(699,1080944184179867760),(700,702641815480746012),(701,1116972981198831736),(705,134156593627341),(707,7969817691493806317713),(708,16107307089),(709,1121523314097201318),(710,1053922586415644778),(713,6040461329),(714,1085489020191482032),(715,1121530462466408600),(716,8633918497494601515146),(719,1121528812326428817),(720,75264487762133718606119112),(735,684627416971264024),(751,900817241917956230),(752,134156593365165),(765,136355617005785),(766,1121528814205984976),(768,819735405792378934),(770,837749804301860922),(772,80273610948686),(774,98967590600790),(776,80273610948698),(778,103366643826845),(780,121509726724252),(782,164715443065075300034506961113725666656290),(784,134156726853715),(786,1026942225639629000),(787,1085496718115152076),(788,13758734493),(789,16644776141),(790,8965964399367460831366),(792,1094477525197996179),(793,1121529911972421813),(794,1062974870412394684),(795,98414009008210),(796,788225053955334286),(797,16443187321),(799,8929066404872709161106),(814,842269349196734606),(873,1121523315305160857),(874,131953073455153),(875,62127709175878),(876,125359158403281),(877,1094503917638443208),(878,66528239034471),(879,16617236436732647413787316113671258146),(880,12282380457),(881,12282380345),(882,136351656902713),(883,1058448728514674830),(884,103366643630123),(885,101167352111239),(886,1094478076094898346),(887,62126165450784),(888,131951865233501),(889,1080949679992578107),(890,481917598943272974),(891,1094477525801844870),(892,109962371203209),(893,66528037625912),(894,1085496714558021771),(895,837771247731761298),(896,16375980203),(897,132506923630800),(898,80273610948694),(899,1040432131049119914),(900,1876188),(901,136351656362041),(902,127005875388591),(903,136901480038553),(904,14315123807345938333762),(905,1876156),(906,133606032556210),(907,103366643826827),(908,136347227299896),(909,102814740168794),(910,1058448728581857446),(911,136905506963634),(912,1094504467595583658),(913,136905507012824),(914,1121524407836917846),(915,132504909906065),(916,1085494517078286505),(917,1040432130981970062),(918,1035891143059628115),(919,1089997560506671187),(920,1089973374874959933),(921,1094478076094898330),(922,121508115734677),(923,6789208051429814771848),(924,842269899086766219),(925,1121529910496002205),(926,74962293209726508034556072),(927,16711983288),(928,102816686727315),(929,132505715417264),(930,129206173802669),(931,6494024117452704669832),(933,132502963200105),(934,136351858475181),(935,102816753819802),(936,79170877661263),(937,2028404384168011861222355525255174),(938,9187573048773751275677),(939,91816133935174),(940,6789163015433541066887),(941,977373487780929670),(942,100617059377294),(943,9150639005139001606187),(944,1712160),(945,1026919682631098536),(946,100067437764751),(947,1085497266260017296),(948,1058470169058599051),(949,66524144861216),(950,132506923581610),(951,62870599759597222430384270),(952,824185123242246158),(953,32439351377949),(954,14764908605),(955,134156593750236),(956,1117027414004408500),(957,14765433011),(958,846739958106046514),(959,12617424989),(960,15839494325),(961,103915594293390),(962,96218677321870),(963,517946946456313882),(964,136903694655641),(965,15839232117),(966,103361676959792),(967,9187573026783250055321),(968,74962330121231250302075052),(969,9150675064173530349741),(970,16442662968),(971,129206375120928),(972,1085481871217729592),(973,9187577551825501847724),(974,1026942225639637192),(975,75264524660096875262959750),(976,1080963428250878096),(977,132505916629165),(978,9187546031026962374809),(979,100617193595046),(980,75264524628593669043585181),(981,63228026216470),(982,134156727500899),(983,133603213631654),(984,136905573728361),(985,1094477526070542490),(986,15838453821),(987,15839469781),(988,1035875196986581031),(989,463901001410535438),(990,14564253830),(991,7583563793),(992,123616539322239865447612450),(993,136905573990569),(994,1094498968359362743),(995,2028466291749516060052333485178886),(996,127007620407462),(997,100063276326966),(998,1121528813870252208),(999,102265051635847),(1000,132502963167313),(1001,132499271581721),(1002,69823878608786598065922194),(1003,134702725243050),(1004,127005942538409),(1005,6936795488426737975328),(1006,84672664182926),(1007,84672664182923),(1008,133605830910133),(1009,1121523315976634537),(1010,62129655578703),(1011,63228026216518),(1012,1117023007769755754),(1013,1085494518957400233),(1014,586827104083256920464173686800),(1015,3691380761),(1016,5302198304),(1017,481935743771099215),(1018,8412557571359134548121),(1019,66527433203745),(1020,100616656593031),(1021,616566984207642577948639731771),(1022,12684034080),(1023,517972787999858726),(1024,127558852821192),(1025,1121530463808970968),(1026,136905507045596),(1027,136903694680245),(1028,7584055375),(1029,9187573055373639614631),(1030,1085497266327126161),(1031,136903963148469),(1032,914281307998478365),(1033,56630687973455),(1034,129758144512075),(1035,132506990485680),(1036,753693),(1037,129758144512204),(1038,596756922814306201434680696977),(1039,129758143471691),(1040,133603012305043),(1041,508963388580814922),(1042,9187469443992022073512),(1043,129205167038618),(1044,136904701305001),(1045,98414076256338),(1046,72846451628431127596040337),(1047,47834259185689),(1048,837768498281513018),(1049,122105197364106410166902818),(1050,16617195862012337906097615151594356742),(1051,10738679823),(1052,132506923581644),(1053,2271889873848535090615370251567138),(1054,1085496718383251629),(1055,468430992672743503),(1056,132506923532469),(1057,1094504467595583690),(1058,103366642786331),(1059,132506989699153),(1060,1062978719844114637),(1061,133606502006965),(1062,10738581531),(1063,132505916514461),(1064,124802355322930),(1065,72846340947973834312122568),(1066,124801549918246),(1067,47834058014727),(1068,11878760480),(1069,338961451407637692144921321534454697771161),(1070,64325188755488),(1071,50033282474013),(1072,1094477526137757862),(1073,120954399686688),(1074,289712427268365146958739079202),(1075,62128581632032),(1076,1089973376687325330),(1077,1810464),(1078,481918149437308975),(1079,85767141941275),(1080,127558852821209),(1081,1121521666105114777),(1082,1121523315305275561),(1083,6973711533054328791094),(1084,129207381868717),(1085,10737639439),(1086,1121521665232511129),(1087,1117025764266959021),(1088,134155184070837),(1089,136903963140277),(1090,34760565381070958293868591),(1091,8929070911221921120426),(1092,102816619479187),(1093,819741454247182390),(1094,129207381631133),(1095,1121528814138753193),(1096,94011465785358),(1097,8633923006042299809964),(1098,1058448728716075162),(1099,1094503917571096746),(1100,1058448728715903115),(1101,14315123789751940145186),(1102,745501),(1103,32439150051353),(1104,14905419600110645796898),(1105,102816485294234),(1106,8117346603139205382289),(1107,74962256293718159898493070),(1108,50033282228250),(1109,133605831155925),(1110,129757137559709),(1111,792729752825897095),(1112,1058449279075868826),(1113,1094503917571219669),(1114,1085463729074946190),(1115,14564352146),(1116,8121122841),(1117,8633913992245169733770),(1118,134155184021661),(1119,1085463728604979342),(1120,1044962122311000233),(1121,16376103005),(1122,129207784259722),(1123,1049465169229701263),(1124,1121529913046163637),(1125,1040428282691272873),(1126,103366643761299),(1127,1085497266528559277),(1128,96218677100583),(1129,1121528813869989997),(1130,1121528814205477009),(1131,8670879535234290417712),(1132,8929066404873044705419),(1133,15839207605),(1134,8966135548799832473746),(1135,8633913992245169840270),(1136,1089970077414260850),(1137,127005942538415),(1138,788210208669253766),(1139,1085495065357689003),(1140,10201284641),(1141,1094503917570941109),(1142,1040450824424702118),(1143,5050901892951608709114061051560104),(1144,75264598456086417005445273),(1145,134154647208092),(1146,4280162589091381600311),(1147,15369437304),(1148,517946396499173414),(1149,129754990026931),(1150,16107307040),(1151,2213875028714240466983),(1152,18136064262251954406039599),(1153,129757137445035),(1154,127008760782983),(1155,990895279295774762),(1156,1121528813870399654),(1157,9187564041573221212305),(1158,1053905541636317274),(1159,522480785875066930),(1160,136905506963668),(1161,1121529913650462902),(1162,463918595744325646),(1163,1121530463204548777),(1164,1085496717980573866),(1165,62127709175822),(1166,846743254493175840),(1167,43433863757841),(1168,8412526042313250930856),(1169,103366643761291),(1170,846779546095444138),(1171,846779546095444141),(1172,127008760971335),(1173,1117025764334076084),(1174,100617260753031),(1175,99517547561103),(1176,1085463729074913426),(1177,102816283992218),(1178,127008760971398),(1179,1094503917638443174),(1180,102816753819818),(1181,1099010266178748588),(1182,101716571013289),(1183,8929066404873380405418),(1184,1099011914573693074),(1185,1099011912359100562),(1186,6862977020473640075402),(1187,1117025214175502509),(1188,129207784399021),(1189,129207784300717),(1190,842269349196808334),(1191,5050921701503652777108331113562265),(1192,101717107974310),(1193,837755298839748666),(1194,819740900330266678),(1195,132506923630768),(1196,8486335539904828006570),(1197,481935193277063238),(1198,96217066496016),(1199,68915745429565822809120915),(1200,5301862417),(1201,1099007516929917099),(1202,136905507045564),(1203,1080992566047350965),(1204,9150508399649356980372),(1205,6789199049178630791316),(1206,102815075819662),(1207,102815075901582),(1208,1058470169796796554),(1209,1040455770549117063),(1210,792729753027223687),(1211,15906709713),(1212,1085496717980590253),(1213,1067480117562171565),(1214,70729023428980979902275750),(1215,1053944579802652841),(1216,991333),(1217,7969898751338826858641),(1218,1121528814205984944),(1219,136905036882101),(1220,14026506272),(1221,134156593750204),(1222,1116992772810154000),(1223,14942313110800872046658),(1224,486447590205251631),(1225,1094503917571219657),(1226,1121523315976298665),(1227,4243233072696968011855),(1228,517972787932479526),(1229,828762946549137542),(1230,128104850071694),(1231,103366643851411),(1232,70730536080009972552138919),(1233,129207381893308),(1234,481935193209544730),(1235,1103507266723184821),(1236,4026925085),(1237,3959816221),(1238,14564303000),(1239,8929061901823173083271),(1240,1067482316517802038),(1241,85771571306524),(1242,8744810635517526139046),(1243,468430991934480422),(1244,14027415690),(1245,103916198355125),(1246,15772459234),(1247,1925349),(1248,16175112368),(1249,1121528813870317752),(1250,136905507012792),(1251,133602945056915),(1252,9150666051479267508390),(1253,94011398602766),(1254,96768768606347),(1255,134156727894237),(1256,103366509142048),(1257,8707921672960638042284),(1258,616565172479390379303746584729),(1259,1089956879381799003),(1260,828762948495360138),(1261,75264524628591471094071449),(1262,1121523863249158325),(1263,564555066033151200969620537478),(1264,9150611980242568675448),(1265,1116991675178483832),(1266,481939042305957930),(1267,133603012305077),(1268,1058442681200779430),(1269,1049431082355728518),(1270,8412526040113757683728),(1271,8892389116999019921579),(1272,132506721845421),(1273,1103507265045233832),(1274,6789226065828324253831),(1275,522480785270988887),(1276,5050916747323688632475662165540966),(1277,124806650757288),(1278,8412634141897239240853),(1279,68915413320611904489603206),(1280,1085463728873414798),(1281,68915671624569631903293594),(1282,8412544060560386654376),(1283,133603213639863),(1284,136904030462136),(1285,75263602093213457482875026),(1286,9187564046524983091353),(1287,1121521114201645228),(1288,102816485359770),(1289,810742502202212376),(1290,1053941280395296874),(1291,101167352111273),(1292,100617059377305),(1293,6789217058629136621704),(1294,98967590600782),(1295,9187564043773586899120),(1296,517972787932577842),(1297,1035930176594763834),(1298,569507430690109531080629567622),(1299,96768767647783),(1300,9187564044323275612333),(1301,70729023428980979902038154),(1302,6789163019282100199572),(1303,564556275254118716381108314247),(1304,8966176069101918019757),(1305,62126433886240),(1306,265742617134940179),(1307,8194546602503348962860994105040930),(1308,16711983320),(1309,70730646359605113329934350),(1310,1080965627274182828),(1311,842274297670393994),(1312,132502896590993),(1313,8744693534779314937998),(1314,6936696433977169379421),(1315,792729753027199111),(1316,96218006110343),(1317,1121529913650503862),(1318,8966144543354502086809),(1319,127005942538375),(1320,66528238772297),(1321,75264598469623604367458406),(1322,1121529913650028701),(1323,4219186909172329913376526564442190),(1324,1058442681200525451),(1325,127008760971407),(1326,1121530463808970936),(1327,9187573052624927580329),(1328,1085466478122491990),(1329,87971467518094),(1330,133605830836370),(1331,579425760714622238660811366566),(1332,14027382918),(1333,544997681010171936),(1334,1085496718316142761),(1335,8892357567608949940381),(1336,100617462104217),(1337,57128423454842468720386192),(1338,6936493735705556959258),(1339,127004733890631),(1340,1062978718367301770),(1341,127008761127081),(1342,6789163015433339699345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076050,get4 s2076050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c43989770a25 0x25944a188f1094e 0x19ce4b6871309de 0x1a8c4ea879710e5) (w 0x17b4085871301ae 0x18c4b6854312de 0x25bc2f640d78d1e 0x1aac14382f30216)) (q (w 0x19fc01f801701ae 0x224446640d780c6 0x23c416145438a86 0x2594489849d0902) (w 0x261c3d287888e93 0x1d6615287588f2f 0x69438d87a58ec6 0x25bc11f82c3058a))) (q (q (w 0x29f403c497792da 0x1d8c0028095054a 0xb1c413823f035a 0x1e5c4bb8103058a) (w 0x1e638985430e92 0x17b406e8891058d 0x1aac14382f30216 0x19fc32480d700f2)) (q (w 0x167203cc03f002e 0xaf406bc10b0222 0x3743c7827f0ce6 0x250c47885e10512) (w 0x2594277803f12da 0xb1414488f0857b 0xaf64b282bd0206 0x41413680cd14e9)))) (q (q (q (w 0x1a14223830d079a 0x63c1ce813f028e 0x19bc34086870d16 0x216c162418f8822) (w 0xfa41f580cd0a52 0x1afc39783430fe6 0x19ce44e85f28a87 0xfa41f3839d13ad)) (q (w 0x33406e86730686 0x216c4c3823e904f 0x25b40c78827058a 0xf3c1fe418f80c6) (w 0x261c3c4888306c6 0x216e163888701ba 0xd0c18686d70e49 0x1a5434b8447087e))) (q (q (w 0x51c0ee818f0cfa 0x63e20881db027e 0x3743cb87a50249 0x8fa36bc1a5035a) (w 0x1c4c36b82c50f2e 0x3743ac46d792da 0x6943cb81050ec6 0x21cc1a689a28eb3)) (q (w 0x18c0ee47a587a2 0x62c0c786d71123 0x5c03c82bd10b6 0x42c3b5418f807e) (w 0x142a36bc68d0bd2 0x17e427288f1850e 0xf9c1f583f10a4e 0x37436b86730686))))) (q (q (q (q (w 0x20dc0ee4673819a 0x25de163818b0daf 0xeec06146738ce6 0x1cd400383fd005e) (w 0x1494293849d06c6 0x394462812909ae 0xb1c466823101ba 0x30a4d1c7130586)) (q (w 0x14a401783fd0c56 0x2ac24081290ec6 0x250c53284f709ea 0x6940d687130582) (w 0x25bc082862b9346 0x1e40c7867312da 0x273a4a1c03f002e 0x25be29285270902))) (q (q (w 0x268c0c588911285 0xfc00b80790ce6 0xc41854943831e 0x30409483630776) (w 0x23142928527018a 0x39412a87d71272 0xb0c16388cd110e 0xe741f240318e26)) (q (w 0x17e436883f104ab 0x9b43d549d58d3a 0x42c2f585f714ea 0x3744ea81db0ed6) (w 0xc40c58105019a 0x23ec495426d8ce6 0x62c448826c91f7 0x63c4a186730062)))) (q (q (q (w 0x63e03c803f002e 0xb141f58883047d 0x191432888270fe6 0x1802136c6550f96) (w 0x25b413681ad0eb2 0x216c0c581dd00c6 0x191c03c8713057a 0x9b601f8017031e)) (q (w 0x33406e895507cd 0x19ce322834312ee 0x1b5c06e80e30c55 0x1222315c9a30316) (w 0x1f6c0ee810b00c6 0x18ac018818b0f1a 0x191413686730ca2 0xfc00b8079031e))) (q (q (w 0x11dc31087f28063 0x25940a6848b07d6 0x12a203cc34309de 0x73c1b38831141a) (w 0x149c29480f909f6 0xfa41f58953019a 0x1e4335839d0fe6 0x197c33186670686)) (q (w 0x21cc3c4879a831f 0x2594489849d0936 0x154c33441cf89de 0xf8a136c48b092a) (w 0x13941f584cd103e 0xe7413685250a52 0x198c0c781cf0cd6 0x65c00043678cbe)))))) (q (q (q (q (q (w 0x1fcc1f3847b073e 0x149c29283eb0916 0x142c1a184e510ae 0x197c32c86030cce) (w 0x9b429244898cb6 0x1224254c50b09ca 0x19b414382f30216 0x54320865b06ce)) (q (w 0xc601f80170062 0x18864fa81291189 0x8641f583f50a51 0xe743898a7507ca) (w 0x1c6c2b987050c57 0x33406e80e513ea 0xa8415e874112ee 0x4a2339c03f002e))) (q (q (w 0x38c532841502c2 0x8d43d782c50e2e 0x42c4e889f48daf 0x1c5e35585ed0c22) (w 0x1a2c36489a50bed 0x17aa38bc7170c56 0x1a3c33e8697134a 0x37407180e50e2e)) (q (w 0x19cc36b8977019a 0x188238bc03f002e 0x1d0406e80e50582 0x28c4526462184f2) (w 0xa7431089768e83 0x19cc3a0887f094a 0xfc00b87130e2e 0x181413f8a2e8c43)))) (q (q (q (w 0x36406d84890946 0xfac4a983f10a52 0xd0c33180cd07ce 0x122632d865f0cce) (w 0xffc0cb87c70fe5 0xdcc0ee830f06f6 0x414031877106ee 0x1e3442b86690912)) (q (w 0x199c1a1818f0cda 0x197c3308603002a 0x5c01886210cb6 0xf443124197807e) (w 0x9b42a48529090e 0x1e340ed86690316 0xa8413d813f0cc6 0x95c39a88368913))) (q (q (w 0x149429480c503be 0x9ec13685fb027e 0x1e3413f866904f2 0x1224336865b0952) (w 0x188400a81970cb6 0xc601f80170062 0x65e1f587950a4d 0x1002136c37d0801)) (q (w 0x12260cb850d0fa2 0x13cc28b44a9850e 0x125c40645498546 0x19ce0a389b68c43) (w 0x1c5e33987d10831 0x1cd63f983eb120d 0x1a9c3668343073a 0x1d6636386990d12))))) (q (q (q (q (w 0x209410a8a0913b5 0x169c48580cf0e4e 0x9435147958e26 0x16ac354890b110a) (w 0x28523cdc4110d4a 0x242c067872710fa 0x150a3d7c7130b66 0xd0c38b847b11a6)) (q (w 0x1a522a1c7130f36 0x242c1a1802500a6 0x14e34785a90d36 0x19541a187cb0e69) (w 0x1ebc02985430c92 0x10440c587590f2a 0x7cc38982bd10b6 0x14e00b81fb03fa))) (q (q (w 0x14c00a83670cb5 0x14e01f80170062 0xa2215ec2870a19 0x17d4292893b01ba) (w 0x1574285810b09ca 0xd9e32986cf050e 0xcc1dd83c30185 0x8c427a89e10a4e)) (q (w 0x1ba423d45438e26 0x23ec53a848b019a 0x86418585430da2 0x1c9c36288930756) (w 0x16e41a18717019e 0x12a434686ab0d96 0x263c45045438e26 0xbac14784030fe2)))) (q (q (q (w 0x191432b86e98912 0x192c2ff86430c92 0x29dc34a471783e6 0x7640a3847d06ee) (w 0x8642ac813f03aa 0x1a7406783431126 0x1a3c33e85a90d2e 0x7cc1b387170a86)) (q (w 0x5c38981fb03fa 0x12a433641d9807e 0x14c0ec86410cd2 0x5c01881fd03e6) (w 0x76618a843880a7 0x49a1b3c6730d45 0x206c1db84990462 0xede36d841308c2))) (q (q (w 0x150e33982bd0d89 0x27041d583b70615 0x1e5c47743b78c42 0x1332339c71308ca) (w 0x10f420484810f16 0x1b043f3830d0ce6 0x1a9c366839d037e 0x13363a486990d12)) (q (w 0x125423489870ec5 0x216c0d284cd12ae 0x1b02266c7130e92 0x156409f8147087e) (w 0xb1416382190902 0x14942fa844901ba 0x1574272810b057a 0x4122acc2870a16))))))) (q (q (q (q (q (q (w 0x1564367455d80de 0x7cc0fe84cd0ca6 0x12541998634899b 0x1334199c9570376) (w 0xc40f980170e26 0xccc33444cd80a6 0x7cc02984cd0cc6 0x14e00b803103fa)) (q (w 0x1b1c36b89970d99 0x133635386890d32 0x3122acc06303c1 0x21cc4ed8517078a) (w 0x20ac1fa43c58542 0xe74293852909ca 0x1b5c26686cd07d6 0xfd635386990d6a))) (q (q (w 0x1f7c119806f0aed 0x18ac06682c5020a 0x1a9c1fa87410d9a 0x1ad433486d50d32) (w 0x1c9c25743f583fa 0x12be4e085ab019e 0x169c1ce877d0fe5 0x1c9c1e244cd8b6e)) (q (w 0x86425784cd078b 0x270415087af04f2 0xbac3b0836a895f 0x1aac0678489094a) (w 0x19ce0f989c10b56 0x16cc26688450c55 0x1ba436844cd8b6e 0x1a2c30f86790d6e)))) (q (q (q (w 0x1e4c0d846db83e6 0xb1416387df0452 0x133436d862b019a 0x7ec0f984af0ce6) (w 0x48c072828a8363 0xa743fc823304f6 0x16a406784a50fea 0x7cc36b81b11382)) (q (w 0x1ba433640cf83f6 0x198432d865f031e 0x33c00a86030cb2 0xc402983f503e6) (w 0x2704199803f002e 0xfc00b805307ea 0x2312018c03103e6 0x444178405393f6))) (q (q (w 0x1d8c0058052819f 0x63e11385f880a7 0x6c632482870d55 0x89e32282870d19) (w 0x8a61ec828713c5 0x1eaa119c9a90bd9 0x17dc272839d04d6 0x12d422489c50a2a)) (q (w 0x17d42f4827f06fe 0x9ae178810b05da 0xa2e2f188771031 0x9ac1fac89d0bd5) (w 0xb7416582330516 0x1aac0858a6a8517 0x12be32486a70bda 0xbb2266c8190bd1))))) (q (q (q (q (w 0x196640c862b831e 0x196632c83f10c55 0xb74165828b095e 0xb7416582328517) (w 0x51c38f80c68467 0x2c003800d085a 0x27e402989fb024e 0x2354067859c818f)) (q (w 0x11a415285150a3e 0xb2c2f185e9018e 0x227416d82dd05ae 0xb74184823307ea) (w 0xb2c4d4862a8467 0x5c145823305ba 0xa2e20686c08467 0x7f437888190be9))) (q (q (w 0x287448585a687eb 0x31e06383d8895f 0x18ae23482a5143d 0x12bc31580c70c19) (w 0x19ce0f989c103f6 0x89c36bc10b05dd 0x6c436b46db8bd2 0x1b5e16e82cb0bda)) (q (w 0x1ba620087d10579 0xd0c23d81d706e5 0x148c2f9848b0e6b 0x1d0628584e50eee) (w 0xbbc37483eb07fe 0x7cc2fc85e3031e 0x11242a146db8db6 0xa1c365895714da)))) (q (q (q (w 0x1b5c44e86da8e93 0xfd433982cb05ba 0xb5c16e82db0466 0x1f9c3354233802e) (w 0x12d42458459100a 0xfac1f783ed0aa6 0xdfc32f85031012 0xa1c17643f582d2)) (q (w 0x20c41fa86d78cda 0x190416582e105be 0xfd4135865887eb 0x196c32082cb0cd2) (w 0x26a42f243f58cbe 0x206232cc2cb05c2 0xb7c36dc5e512a6 0x196c331890b018e))) (q (q (w 0x169436b865f0cb2 0x190416583f5019e 0x1304085898887eb 0xb840e685e512a6) (w 0x18ac43987891062 0x1cd4333462b8cc6 0x139429187770916 0xfac17783ff0a16)) (q (w 0x18ac33682870dd2 0x7ec33485a50e4e 0x197c1fa81f303fa 0x8cc00a86410cb6) (w 0x8ce01882cb002e 0xa7413d81790e6d 0xb6c184823d0fea 0xc401f82d705ba)))))) (q (q (q (q (q (w 0xb7c418423d8466 0x1f7c09643f585c2 0x9e4060809501da 0xfd414e87f90066) (w 0xb2c06785a50db6 0xfd436d462b8cbe 0x1d0c4fe46598cbe 0xcc2c382e30182)) (q (w 0x196409a8133053a 0x7ec33485a50e4e 0x198c31581f303fa 0xc401f8017047a) (w 0x36c3ef40318466 0xf3c05380c48467 0x290c01a839a847b 0xc621cdc05b0102))) (q (q (w 0x14e42b2856d072e 0x112e22584550a66 0xe1c1c182cf059a 0x65c20082ed057a) (w 0x27922b2c2870cfe 0x8f42a8462b832a 0x4ba11ec73f041e 0x36c06c80c30052)) (q (w 0x15441e780a701e6 0x1c00685768cb3 0x16c32c46d78016 0x42c2f446599382) (w 0x114c1f786de8db7 0x134a22ac80908aa 0x100a36fc223073a 0x23d4345473585ce)))) (q (q (q (w 0x21c3a9473789ca 0x18240a281410326 0x1ac03781df03ba 0x1a04303866f00c6) (w 0x60402e8430828b 0x295c51e8a1d02fe 0x10041bc81450736 0x1bbc08885a70196)) (q (w 0xb3416786830e6a 0x139447a41458d12 0x53439b852682ff 0x85410785a68737) (w 0xbcc21789db0222 0xfe41f58735028a 0x19fc1cd834d07f6 0x1cdc28b41458d06))) (q (q (w 0x514176827f0eaa 0xe6c34183fb10e6 0x26ac32285e90cfe 0x10c61078658828b) (w 0x16ac48580cb018e 0x1a9c39a82f30222 0x31a32cc6a11012 0x154c35384a3141a)) (q (w 0x149c29484fb0916 0x1966350865907d6 0x1cde0ed82af04dd 0x7741cb82b107c9) (w 0xdf43a9c0910ada 0x14cc29c840106f6 0x5043c686b30cee 0xb3c39a87370236))))) (q (q (q (q (w 0xbe41e34759859a 0xdf43a982f985ea 0x14cc29c840106f6 0x1abc24e80c68ea7) (w 0x264448580cb02e6 0x107421085ad0d5a 0x51c0a087530836 0xbcc39b81110236)) (q (w 0xb3416787590e6a 0x1254364441b8cb2 0x8042a986cd0b5b 0x14a4272848b11ea) (w 0x106c1f5814d0a4e 0x8f4063441b8cb2 0x1a9c11ec90b0196 0xbea32cc73f0b56))) (q (q (w 0x354069818d0172 0x29d415a83c909a6 0x16da3acc223073a 0x19643ac86cd047a) (w 0x1e3411ec73f0eaa 0x44413f82830502 0x106e20d82f105da 0x1cd439b81410ea5)) (q (w 0x17da32cc2cd059e 0x1dde0a6852702fe 0xa043c787590bed 0x1964176827f0506) (w 0x17bc2ee877707d6 0x106e4d5841b0bda 0x194c485843107b1 0x4442d180cb1012)))) (q (q (q (w 0x32e326873505e6 0x8042a989b10ca1 0x9fc4ed44318916 0x2024065865305da) (w 0x14a427c83eb07f6 0x19242f184310a4a 0x26ac0a2841b0c9a 0x32e01f80170062)) (q (w 0x10bc1f5834d0999 0x1a0c32286890736 0xba420141458cfe 0x178427c85508737) (w 0x1c9c4398789018e 0x1a842d586a71216 0x73c03c86c68837 0xa0447c442f8d6a))) (q (q (w 0x88c3ac82b503aa 0x10bc36644cd83ee 0xa8c15280c6885f 0x91448580c68cb3) (w 0x19643aa823d0b6e 0x106c21789c114de 0x8f61758402818f 0x17dc0e780790be5)) (q (w 0x42c11e82ee80f3 0x10bc4e080c700f2 0x106c0fb839b099a 0x7cc0fe81fb028a) (w 0x8042d6842e80f3 0x14a4272848b11ea 0x1e41f5814d0a4e 0x7f40fd81450836)))))))) (q (q (q (q (q (q (q (w 0x90c329407983e6 0x106c03c84310c9a 0x7cc0fe81fb028a 0xc401f80170196) (w 0x1e601882ad002a 0xb340a381411075 0xbb439b8565059e 0xaf40cb8401064e)) (q (w 0x7f42548688818f 0x1a3411380c703e6 0x19bc30386810c8a 0x504136883a818f) (w 0x65c16782cd028e 0x6c415e82ed0e6e 0x32e34f860f0d56 0x5043a984230e31))) (q (q (w 0xb3c39a87370236 0x23c43f44141859a 0x14a4272848b0402 0x1bd43f441458a4e) (w 0x10042a1809102e6 0x14cc2a2858108b6 0x1aec33d82810506 0x33c2dc86cf0c46)) (q (w 0x9fc47b834d0642 0xfac0a082ed050e 0x9a415a4173828a 0x5cc0c6819783b6) (w 0xfac0a082ed031e 0x31c3c680cb028a 0x211c20040cb9356 0x194c27283eb0a0e)))) (q (q (q (w 0x10c43c685250a52 0x31c06586490cae 0x1aac25486a68197 0xc8422d85428283) (w 0xfe41a68581103a 0x1b3c2dc85f90a8a 0x5ce35e86bb0c46 0x15ac22b83971025)) (q (w 0x22842a2837b0b02 0x2604200861b0cee 0x5cc15e84a904da 0x7ec0fa81fd03e6) (w 0x24020b9c3eb03ee 0xbbc08581730436 0x5141f5839b047a 0x5060fe81f30282))) (q (q (w 0x7f40a087170ca5 0x5c03c80c70196 0x1e601882ad002a 0x31e1bf84550969) (w 0x8640ef887b056d 0x9fc13d8279027e 0xde43cc40cb85da 0x7cc201840105d6)) (q (w 0x5163f8856a8283 0x14320b9c2eb146e 0xb9c1c383830896 0x18720e7c4030802) (w 0x1394245850703f2 0xfbc1f685270a52 0x282a0e7c1cf07d6 0xcec3d28a630f12))))) (q (q (q (q (w 0x77c2f4868700c6 0x140c47b89ab015a 0x7e6150827b027e 0x7ec34483c50b4d) (w 0x23dc0fc81f303fa 0x1b320fcc2a10a06 0x1a9c2fa8a750e76 0x1a943d287a884db)) (q (w 0xa8428188f70bda 0x90409b8a2e8707 0x1fec39d80db0ae6 0xadc136838314ea) (w 0x18c08280cd012e 0x26ac05681df0f1a 0x4fc28188f7055a 0xa8413c821904f6))) (q (q (w 0xac42ac81048707 0x9b6168826d019a 0x8ac27e81590019 0x231439d8577082e) (w 0x4143ef85f50042 0x1b1c06680d10316 0x9b443682b7056a 0x140c47b86a70daa)) (q (w 0x9e410c827b027e 0x16aa0acc1fd0542 0xa8428188f7078a 0x23dc1e285b284db) (w 0x13c21e2c2a10a06 0x6ec20dc52906f2 0x1a417d442f892a 0x78423e80d501a6)))) (q (q (q (w 0xf140ca83430576 0x4fc16682e9085e 0xa8413c821904f6 0x7dc0fd81f503e6) (w 0x41401081648897 0xadc1e280cd12ae 0x564136844b10da 0x7e41c181f303f6)) (q (w 0xa8413c821904f6 0xb3c16681ce82b3 0x73e39a850a82cb 0x7e629484e507d6) (w 0x59434484950a4a 0x181c340868d0d0e 0x1a9a0b2c67f0cde 0x15d4517426d8f1a))) (q (q (w 0x1b34462812909ae 0x4145318a7501b6 0x76c031818b0562 0x9e409f821903be) (w 0x2b436386b504f6 0x14c27285748707 0x9fc14e82990a16 0x1ad42fa86c70706)) (q (w 0xe0e056826d0d9e 0x41453180db0b19 0x28bc09f81df00c6 0x2852225c6b104f6) (w 0x112e225829d0532 0x112c2f084a303f1 0x1b420fcc6cb0be6 0x139410c84d7099e)))))) (q (q (q (q (q (w 0x83c2dc444b8812 0xa6417980530222 0x112c13c827f053a 0xfec1a6881b102e) (w 0x73c21584950bf2 0x149429484e507d6 0x1e341c181f9092a 0x26ac05680cb02ca)) (q (w 0x15ac2728a50815b 0xbac51b8527080e 0xfac1f783ed05ca 0x1a3434481410912) (w 0x19fc33786070d02 0x24720b2c1fd03e6 0x18ec13c41cf85d2 0x21b424582190a4a))) (q (q (w 0x28b400641f98402 0x2314094822b013e 0x4143ef85f50042 0xad406680d10316) (w 0x9ec13c8219056e 0x14a175c6b50d4e 0x1ad4175829d0532 0xfac11e850a85d7)) (q (w 0x1274292852909ca 0x73c0fc86c705d6 0x7f436a86cf0d4e 0x1aac10086ca839f) (w 0xfac294848b0912 0xba4172839b085e 0xfb40b941f983e6 0x185c0a0848907de)))) (q (q (q (w 0x1b2c35286750d5e 0x15620a0c1f903e6 0x9f40b9c105027e 0x21b415c8219019a) (w 0xccc0a0423d832a 0x73c4e081f9047a 0x56405681f302ca 0x5401f801700f2)) (q (w 0x156a03cc031055a 0x5b414b86430a6a 0x47c123808f04d2 0xae40ed806700d2) (w 0x2b60ca86f510da 0x654436826903b5 0x56608583f28283 0x1cfc28f849b0961))) (q (q (w 0xc6c3a381ae82cb 0x1a2c0b6ca4b129e 0x5944e984090dbe 0x1a1c50e84af0066) (w 0x169c0a082e105be 0xab433f86450bd2 0x6be13f873f0596 0x116440287e70d91)) (q (w 0xfac1f683ef0916 0xdfc4048553096a 0xb7c50a890b0d8e 0x16cc2f9828305c2) (w 0x44428186510d4a 0xbb413f873f05e2 0x27142db41cf8596 0x168c25a86df0892))))) (q (q (q (q (w 0x7e62d585890b6a 0x292c29185550d51 0x103440486a307d6 0xf1a123c6490d4e) (w 0x116414bc37107b6 0x202425a83ed07de 0x1b32172c50306fe 0x5b417286530dbe)) (q (w 0x10240fc8033048e 0x5a60b482ad13a6 0x168c4e286df0b6d 0x5a446a84690b56) (w 0xb7c4e980530812 0xab40b2873f05c2 0x105c504880482d3 0x70c25b85511232))) (q (q (w 0x17c20b6c73f038e 0x13ec2048a5d081a 0x9ac0b682e313a6 0x5a42f685e30b3a) (w 0x6bc05681cf02ca 0xbc408882ed04fe 0xab400b80bf1356 0x5c06585030596)) (q (w 0xb8450e40ad8596 0x21cc15c878910de 0x1a1c393890b032a 0xb2c34185a70d12) (w 0x1b1c10086a682d3 0x128432c84b082db 0x122c0e6851f02da 0x102438f416d8852)))) (q (q (q (w 0x864111847d0d9a 0x194c0ca886d0686 0x19220d7c6c70d4e 0x75c0db41cf86ce) (w 0xde40e78a3b00c6 0x12fc26089850892 0xb2c0b4816d035e 0x20442f8416983e6)) (q (w 0x2014170874507d6 0x206c3c484170ce6 0x7ec2d8862110e6 0x12540f989851382) (w 0x24541a7843682db 0xde40e7816d062a 0x255c0dd89850892 0x1b320d7c1f3092a))) (q (q (w 0x194c36f840d14a6 0x12140e189d2836f 0x9fc0ea88f8839f 0x73c1118165056a) (w 0x6dc20489130d9a 0xab40d786a70ca6 0x21520b2c1fd0596 0x255c0a3881b0892)) (q (w 0x1a240b68621092a 0x59433f86450b4e 0x7ec0fe81f302d2 0x5a61e286c682cb) (w 0xbac068833b0be9 0x5a43cf86d50d4e 0xadc06681050042 0x7ec0fe81f3047a))))))) (q (q (q (q (q (q (w 0xa8413c821904f6 0xab400a80ad02ca 0x1942056c0170596 0x4f20b2c6cb057a) (w 0x14dc17d857f043e 0x11f417a831701aa 0x256c15c811f011e 0x65443683430832)) (q (w 0x1304224837902ca 0x7dc0fa81f3097e 0x88c47f88f8811f 0x137c04d86fe82d3) (w 0xc3414b409b89ba 0x1b2404d8415088a 0x29c060817702d2 0xe3c50a830b0066))) (q (q (w 0xffc3a084c305be 0xa1c224815905de 0x1abc30b81650dd2 0x1fb410086cb0cea) (w 0x147c29084310942 0xab4047848b039a 0x7ec0fa81fd0596 0x23e0f989c103ee)) (q (w 0x21b41d8821b10c9 0x1a94374850b02d2 0x1a7c30786ab0362 0x7dc0fa81f30c92) (w 0xf7c0c4847a8137 0x1ba415c821b07de 0x1a1c346819510da 0x23c30386810c8a)))) (q (q (q (w 0x7f40f982cb0136 0x1b32047c1f703ea 0x86423e84e50f5a 0x21b41a1850b02d2) (w 0x1a9c3298287032a 0x23c36786890d8e 0x1b42047c1fd0596 0xaf42a186df0826)) (q (w 0x1fdc203409b8812 0x1a320b6c657014f 0x5b415e86ab0136 0x6ec0e7844906f2) (w 0x7cc156849512ae 0x137405e84de8137 0x1024209828a817b 0x139436682df017a))) (q (q (w 0x56428581690bea 0x186c3598677050e 0x26c36786890ca6 0x7f416582ad011e) (w 0xf4a047c1f703ea 0x161c060838f077e 0x285414e803306d6 0x5642f982e105be)) (q (w 0x19d435786170b66 0x26e16586cb0d0e 0x1b4413e839d0c6d 0x161c39e84130876) (w 0x1aac20489c10b72 0x73c2248379014e 0x12544ab81bb0bf6 0x17d204dc1f30136))))) (q (q (q (q (w 0x19dc175815905c2 0x1a24363861b0d66 0x8f404d86d50d9e 0x7f416582ad011e) (w 0x540fb81fb03ea 0x1e40568017055a 0x193a047c03f0062 0xde40b285430832)) (q (w 0x12fc260844908c2 0x10c410087488137 0x263204dc09b0916 0xb7c114809b0422) (w 0x6c4113818f05c2 0x112441f864e8137 0x11d44ab874914da 0x29c20481ce814f))) (q (q (w 0xab404d8211092a 0xb8416f8229044e 0x1b2a04dc98d031e 0x29e17682870282) (w 0xa3c063848f0aa5 0x190c32b86530ca2 0xbb4053864b0bfe 0x1b4439086c4814f)) (q (w 0x73c20486df081a 0xa1c36785530916 0x62c0cb4141855a 0x50616582ed0282) (w 0x34c06a80690ac5 0x12d415c81dd08a6 0xdfc1f683ef031a 0x194c404828f018e)))) (q (q (q (w 0x192c2ff86430cae 0x89c04d80a70282 0x44417680cb0362 0x23c16589ab05e2) (w 0x5c00a8079015a 0xc601882ad007e 0x24a201fc4691389 0x12842fe4079827e)) (q (w 0x26e0e08762811f 0x51c3ff40a78302 0x49c0068a64815b 0x94c13084de818f) (w 0x31e4fd80c68197 0x14e02989fb1379 0x27ec46289bd0ec5 0x4dc27b893a8283))) (q (q (w 0x5962cb852682b3 0x3400580070c21 0x5b635a86d682d3 0x27b20b4c6a102d1) (w 0x49c38f418d8b5e 0x22ac23683d4832f 0x27fa0d7c9c50a9e 0x197a0d8c00b000e)) (q (w 0xdfc2e441b792a6 0x75e04f80c0839f 0x27aa0eeca4f1335 0x98c05541f9830e) (w 0x7ee16e83f48157 0x298a10dc25912cd 0x4d4539421f8226 0x8a612c89ba844f)))))) (q (q (q (q (q (w 0x62211ec1370f25 0x4e42a841898842 0x9ae0998a24848f 0x91a126c9810499) (w 0x1f9c3384247841e 0x1d8a145c2f50cf2 0xc543514297838a 0x24d215bc3cb0f56)) (q (w 0x1c005800d0246 0x17c406886a285cb 0xbd60a8871c85d7 0x7aa17dc335006d) (w 0xfc4355433592fa 0xd3e0368a588677 0x17121b3c11112b9 0x1d6c060436b821e))) (q (q (w 0xb3c29c4383818a 0xf161ce8a208737 0x16aa1f9c75704f5 0x26427143f58b26) (w 0x43c2cd4421812e 0x42c2bc442f8222 0x112e22e88708863 0x169a1a4c3590691)) (q (w 0x4442d544538222 0x115e08885b288ab 0x78222cc10f0ba9 0x83c0b441e1828e) (w 0xd742ca446d8422 0xd741b1847088eb 0xd64295847486bb 0x19fc1bf86a688e3)))) (q (q (q (w 0x121608585ec88eb 0x30a244c20d0755 0x125440b448f813e 0x12be17f86188953) (w 0x17d2258c9b5097d 0x100c36d88090216 0x1a0c40486b4899b 0x8c40cf812689bb)) (q (w 0x138e070862c89bf 0x137e16384df0589 0x166227ec15f115d 0xdfc36345078dee) (w 0x14de16c89fa8a43 0xb0a2a1c1550b15 0x138c37b80df024a 0xd0c29040df81c2))) (q (q (w 0x492070c37706ea 0xb2c49244e3834e 0x194a290c2ef03e6 0x27922a2c6c1028e) (w 0x148417945518316 0xc6e0be831a8a43 0x5a0cbc9fb032d 0x154e031806503da)) (q (w 0x7b2010c02102cd 0x7422aac1eb118e 0x97415341d1833e 0x156e25089848ab3) (w 0x7ac49a81a30821 0x10122b1c20509fa 0x7422b2c37b07de 0x233a0e8c2d900b6))))) (q (q (q (q (w 0x72c3e645758946 0x3c404045798bfa 0x15fe03a88b481e3 0x1222c3c0e51131) (w 0x36c07a40498012 0x65415d458b80ae 0x165614a88628b27 0x69c4a687850015)) (q (w 0x167614f82788b33 0x1e613a80790799 0xf3623489170985 0x149a2d6c39d07d1) (w 0x220c30645fd84b2 0xd641a5460f802a 0x2c00389de86b3 0x81c47388b48017))) (q (q (w 0x186622e88008c2f 0x1c8c3f1888f0821 0x125431a461d88d2 0x120c1ab881a8c43) (w 0x120e103892686af 0x128c3b684711205 0x18b649c851688e3 0x18de40083290879)) (q (w 0x272452d899d087d 0x18e60d186388c77 0x138232cc39d09a1 0x1832129c26104a6) (w 0x7ac465843b107a 0x212130c1a914c2 0x412337c0710052 0xc406e867380e6)))) (q (q (q (w 0x42c2f5810f0b96 0x16a22f5c107002a 0x130a2f5c5eb0222 0x9644ee467588c2) (w 0x1a063b083cc8cef 0x17ac3d184ef0c1e 0x8e011831e8d43 0xc7e28985590a31)) (q (w 0x165a2acc4b70905 0xcc2357c54f10e6 0x2641d443318bd6 0x7b401081ea8d63) (w 0x1ad609b81428043 0x1daa35ec4b9087d 0x1f5c29246c78bd6 0x1b1c32346d585ae))) (q (q (w 0x1b5e0d4876c8d8f 0x14340b8c1711075 0x182c34882450fe2 0x17ac17781bd085a) (w 0x110419480228c17 0x11840aa867503de 0x8c305860c8047 0x17ac33e8521033e)) (q (w 0x7cc00983310d32 0x1106281870b0d8e 0x62c23c848b0485 0x102c17785210596) (w 0x7cc38584410d2a 0x1a4c2f585030d8e 0x1a6436b86970d36 0x12fa220c0130662))))))))) (q (q (q (q (q (q (q (q (w 0x11e4245898709d6 0x172a275c18b033e 0x128428f860b8a36 0x148449e84bf050a) (w 0x13ac49280210aaa 0x4c34986470bd6 0x182a275c3310d32 0x9fc14284a10972)) (q (w 0x298417984fb130e 0x1a5420584eb03e6 0x1a4c32385eb0026 0x13ae19886990d2e) (w 0xa8c19583bb07a9 0x183427d85151006 0x11742ac843d0c1e 0x110434e84eb132a))) (q (q (w 0x1a64009869b0dae 0x1c2c28444418662 0x9a419244eb8a06 0x6a424a86d4864b) (w 0x1104208841704c2 0x98619886990026 0x221c53682cb10b1 0x17ac36a893f0c1a)) (q (w 0x104424a8013082e 0x12a2220c3310d32 0x84e31a85410426 0x84c254c19d0981) (w 0x17ac30684fb0e16 0x149429483c10d26 0x84e1988699092a 0x14a449586d90c39)))) (q (q (q (w 0x11843818135092a 0x19f21e0c411082e 0x147e10885a9123e 0x4c30682d70425) (w 0x84c28f8a6c8427 0xcc434c82610c5e 0x11040d2818b082e 0x101a220c4110026)) (q (w 0x84a28fc3790bd6 0x6ec38181a50302 0xcc434c80130eda 0x155628f82610882) (w 0x261c1b184b90a35 0x10fa28dc88309f6 0x1eec09f86950e4a 0x15bc2d4806503be))) (q (q (w 0x9fc14285cb0a36 0x7cc3b582f30d3a 0x77e34c86930bd6 0xd0c3f984c908ed) (w 0x13fc293868f07d6 0x183418584eb05ae 0x1c9433a845f0d3a 0x128425180ad0d2a)) (q (w 0x130c26084490916 0x1a4c323801303be 0x110434d83310d32 0x19f42aa86970a3e) (w 0x2502056c2610c5e 0x11ea0efc2390462 0x1dc52342618686 0x298449281a70e0a))))) (q (q (q (q (w 0x149c11c81df0c1a 0x19f4130868e834f 0x6a434b818b0916 0x90c27b8a61124a) (w 0x1a4c0d384f714c2 0xcc434c8013015a 0x1f0c36c83cc834f 0x3ec34986a10473)) (q (w 0x4c1988699015a 0x3ea121c5eb0596 0xb5c306824309de 0x17ac00981a70596) (w 0x8dc2d440fb815a 0x1a4c2f584a90a82 0x7cc2a084c2834f 0x8de11b82f30b52))) (q (q (w 0x69c250830b08d6 0x13bc27a869d0e16 0x1a6434986470bd6 0x3ec31780ad0662) (w 0x1a4c2f582368487 0xd8c349830b08d6 0x8de31785250a4e 0x7cc13786750f71)) (q (w 0x864202876b06f2 0x17ac11b83b509c2 0x8de317852707d6 0x8e634982390d39) (w 0x149c11c8287046d 0xcc434c80ad0ffa 0x1c2a11bc5eb0c8e 0x90c11b827f007e)))) (q (q (q (w 0x2b419886990c1a 0x1144161403f81f6 0x8c416b82131422 0x4c056803f026a) (w 0x1c2c0d3403f81f6 0x259427a862f0d3a 0xb6c25185e10906 0xcc434c8647007e)) (q (w 0x1ac2009c013015a 0xb54490403f876a 0x1e140b340ad85b2 0xc541e540fb83e2) (w 0x84e3e383c6834f 0x52620781490871 0x1e4211bc4131189 0x1b410b421b8436))) (q (q (w 0x19b2036c04b03e2 0x131c11e4239850e 0x90e11182ba847b 0x232a198c1fd03b5) (w 0x4644c143cd8416 0x6ec0c087028233 0x7f60fe84b48883 0x6a40f681750dcd)) (q (w 0xb7406e82c688a3 0x31419c879c88d7 0xb7430a447b8182 0x6b60d689228953) (w 0x2a605580a911e5 0x132614e829902d1 0x206a075c0eb01e1 0x3c624a81bb071a)))))) (q (q (q (q (q (w 0x1a1c34283c50cf9 0x1a921c6c67f0d16 0x17ca275c6a9121e 0xe74275451b921e) (w 0x43c0e744eb89a2 0x147e1168a70839f 0x15560bb874f0ec5 0x25122acc29b13cd)) (q (w 0x57449a8003120a 0xef43a183d48bc3 0xf2a1deca5d1386 0x54419a460b816a) (w 0x27ec38a460f9242 0x8d43d981c30aaa 0x9f4399825902ee 0x24fa2aac23504f2))) (q (q (w 0x10a414b4615826e 0x8ae14c822a852f 0x162a214c1a10afd 0x1c4c31a457f822a) (w 0x1106220882c8b17 0x5c21aec2ff06b9 0x3942cc4171883e 0x8e10580228b33)) (q (w 0x7b21e0c4250781 0xc1c1ae462f8352 0xd7603a8598860f 0x27ea2ccc4650829) (w 0x259231ac2db05ae 0x18d4185852706c6 0xd8e277846508c6 0x10d2323c6350a4d)))) (q (q (q (w 0x864532441f883e 0xf8c0668a44886b 0x9dc2fa43e987d2 0x1344275872e8d1f) (w 0x1a4e3bd812689d7 0x1a5e209894b00a5 0x81c26089b9090d 0x1a8624c81a30dfa)) (q (w 0xd5c26080a70979 0x29e41c835b092e 0x232a06fc2dd01bd 0x1e9a1abc8c10302) (w 0xaac502417582ea 0x8e611c864086b7 0x125e34682770d9d 0x7360a681cd1009))) (q (q (w 0x25d223bc34308ed 0x5f443046b18412 0x12f20a8c15105ea 0x299a17ac4c10302) (w 0x12f609984151342 0x5c2363c4f71179 0x9742fe444f889e 0x43608684068bfb)) (q (w 0x1b561dd86d910a5 0x174a36bc8eb1495 0x204c1e4864f016a 0x1ba601080308793) (w 0x1b237ac077004d 0xa42ab406d8356 0xd0c1b9407180e2 0x5644b782c286e7))))) (q (q (q (q (w 0x30a37ec2d70462 0xd6237fc0c904b6 0x13bc3e1404d809a 0x1e1c3ba88f48e0b) (w 0x1c5614285cc8e17 0x90404b809501e9 0x17640df85d2812f 0x196434540f58b9a)) (q (w 0x1732120c67d0cfe 0x17c238bc6ab1172 0x1c662fa85f90dba 0x1cc38fc1110b71) (w 0xfd2390c107020a 0x100c20389b307e2 0x129650c84a487eb 0xa0c44d805f0a65))) (q (q (w 0x19c0f0405f8502 0x2dc51a40678326 0x28e412c8196816f 0x65e0a6854f0e0a) (w 0x16ea0b5c3f902d5 0x14ce08781e18216 0x1c9e333840b0cc9 0x65a397c38106e9)) (q (w 0x212441c4197839a 0x13bc3574733892a 0x159e0c385668d5f 0x1cd645989930615) (w 0x30a310c6210e05 0xfac20047378052 0x4361c0810c8e77 0x30a39ec3eb0e11)))) (q (q (q (w 0x1c2434940c38766 0x1adc4fb86908e13 0x1076211841d0d3e 0x30a211c005135d) (w 0xd5417140c38772 0x2642aa43b98a4e 0x26611a87c514ca 0x56c0cf820703d5)) (q (w 0x1d0609a87a08d23 0x229a3a4c499090d 0x27223a9c90502be 0x24223aac43f030a) (w 0x26a3abc1b113f6 0x1dc45d475984a2 0x5d43ac475b8252 0x10da0bac9d904fa))) (q (q (w 0x8b453247598f62 0x5d60f181748ec3 0x1dae03b87cf0209 0x523bac07303d9) (w 0x20843688999062a 0x1b142bd82ef04fe 0x4fc0ae815b00ea 0xac436581eb03da)) (q (w 0x62c0f9868d0cda 0x6c397457b8ebe 0x188c140812b0a6a 0x22432b86bb0cf6) (w 0x4fc137827502de 0x7cc34681eb0aa6 0x62c3ba416f8cae 0x41408382f084eb))))))) (q (q (q (q (q (q (w 0x16e4039827503e6 0x1d7c33682b1019a 0x5bc390857a84eb 0x6640c58275019e) (w 0x33436581910ebe 0x5be33682b10566 0xec4193837b089d 0x1434203824f037a)) (q (w 0xbbc20182f30a16 0xa5408786790c3e 0x75413041998bb2 0xe8c124826f0d16) (w 0x1fbc17781f503ee 0x14a424584950d92 0x1adc30f82ad05ba 0x1b341f885f707d6))) (q (q (w 0x43c31e82850dde 0xb340a288a0849f 0xa1408787ef05de 0xfbc127866b0d16) (w 0x1adc33c861f07da 0x1764354847f0c7a 0x128c51484c4828b 0x101427c88c2849f)) (q (w 0xb2c12783790a82 0xbcc1a388e103e6 0x1ae413f829b053e 0x128c110424f821e) (w 0x8862ec810f11c2 0x1a6c22d81d5136d 0x152c245858104c2 0xfb41be86c3098a)))) (q (q (q (w 0x100c20387eb0a82 0x145420886c909f2 0x1adc33c846912ae 0x1b4425585650d72) (w 0x75631e81f703e6 0x1b241f882010745 0x13ec0c4898b0806 0xb2c0ea8221048a)) (q (w 0x1b4412786b70c3e 0x43c2b284ab0332 0x1aa40a286550d16 0x18f40fb81f50bb2) (w 0x101c1f682fc8313 0xbbc14688a10806 0x1adc33c861f0312 0x1764087863d0aca))) (q (q (w 0x3f20c4c68b0d52 0x15b207ec63d0372 0x100c20383ed06fa 0x3f417841b98aca) (w 0xbca07ec63d03ea 0x187c29c828d0312 0x3f433c86b70372 0x66436886a9049e)) (q (w 0x51432a868b0956 0xbca07ec5d9021e 0x1b320a2c1f70522 0x51407e818984ee) (w 0x1764087863d0d16 0x1a2c08685b681fb 0x195207ec5d901fa 0x3f20a2c6d1057a))))) (q (q (q (q (w 0x1f5c28a40fd8062 0x9920ccc1a91272 0x6a43eb41d58546 0x13ec05281d483eb) (w 0xa1c14286d10bb2 0x754371865483ab 0x82c470873105e6 0x3f415681f3040e)) (q (w 0x13020eac2190596 0x1aa2100c8170b16 0x1254364868b04c2 0xb2c0ea82010916) (w 0xcd20eac2bb0572 0x622110c13302f6 0xdc20c4c68b03aa 0x122c45641d587b6))) (q (q (w 0x93e3498278848b 0x218a13ac3eb0bf9 0x11844f7429187d6 0x2382159c023079a) (w 0xb3607e82050412 0xbf62bc845d0c6d 0x1a2a159c20b0565 0x9da1a3c11112c2)) (q (w 0xe8e2ec868b021e 0x6ec24582610d91 0x1a2c20383790982 0x29040c5820d0d52) (w 0x6ee1a385b701fa 0x17641d186cd021e 0x5744c281448747 0xde422484190d86)))) (q (q (q (w 0x98424584c1097e 0x1a6c354868b0d92 0x62c03988bf041a 0xd1c2db80fd1482) (w 0x57c20b80f0828b 0x87c0a2834f0ae6 0x22fc0dd810b0bee 0xe8c07e8073041a)) (q (w 0x1e32078c3470b6e 0xae4165818905d2 0x62c3358105019a 0xe8c08b81ed0c5e) (w 0x1cc34580f10d9a 0x5161a385b701fa 0x1b0c20b88151045 0x7cc259848b0d36))) (q (q (w 0x3c4366837f028a 0x1cec2bf41898d16 0x1cc10f80a50ae6 0xd1c2db82cd0746) (w 0x1a2c07886cd06fe 0x62407e815f028a 0x6ee085851c8313 0x15cc01488db0181)) (q (w 0x87c052818900da 0x12cc24581bb0bee 0x5140f98209059a 0x3f403986a90c72) (w 0xd1c2db83a3022e 0x1a2c07886cd06fe 0x15ac1f6880880db 0x62c4f2813d0afa)))))) (q (q (q (q (q (w 0x12d424681f303da 0xc3c21e84490fca 0x10644ad86c3061a 0xdfc03684110d92) (w 0x16dc03980f10d9a 0x1a2c354869b068e 0x1b607e86b70cf2 0x22c2078c3df1235)) (q (w 0x284207ec2d501ba 0xde43e6413d845e 0x6260af8492828b 0x130a166c50505dd) (w 0x210450943478442 0x1504107821107f2 0xd3e2e8870312ae 0x13f41d1ca630b7d))) (q (q (w 0x22fc1c786f90e8e 0xe3e520820d00e6 0xd3a1d8c4190ba9 0xc541d884370892) (w 0x7841bc838f0ba6 0x17242e588e9020e 0x10bc03988bf027e 0x21400e81f8869f)) (q (w 0x83445f834f0986 0x7e62178073020e 0x20c00e80570745 0x41c0f081ef010a) (w 0x3ca042c42f00e6 0x28e06c80a305be 0x16fc079c0db0209 0x1cc03d801d0146)))) (q (q (q (w 0x1ee10282091426 0x1cc08383a303c1 0x235c2ea40a3885e 0x28c0af85d30832) (w 0x20402e80570696 0x41c0f081e300f6 0x1cc2e485cb11d2 0x7e42eb81cf085e)) (q (w 0x258a02bc08503e6 0xb2c10c803d09ee 0x90c03682b90576 0x5d41b5852f0b86) (w 0x7842e880cd01ba 0x21410282091426 0x1cc02b81f10316 0x4140028003085e))) (q (q (w 0xf62178073020e 0x41406d80d90249 0x78402b81f1007a 0xf62178073020e) (w 0x41406d80d90b7d 0x10bc03981e1020e 0x1b41af884280af 0xca41218391063a)) (q (w 0x1f40ba80270b86 0x7c40f788bb0316 0x26e400280730ba2 0x1134109405d8006) (w 0x208c21b8041067e 0x57c2e98315122a 0x3741b5805d027e 0x173c2de8105019a))))) (q (q (q (q (w 0x172c474810703c2 0x73c21780730b92 0x4401e81f90bae 0x73c0fe403d80ae) (w 0xaf42ed845d0bae 0x3d2020c4450892 0x102402f826f086a 0x19c20680b70a5a)) (q (w 0x16f402085d3028e 0x17242e585cf0b8e 0x44002803d0b82 0x41c08280dd06d6) (w 0x15e217806f03c2 0xaac2c98a550ba9 0x21a410c8251018e 0x15c2e1827b04fa))) (q (q (w 0x17042e880270056 0xdac0668005007a 0x1bc083810501ba 0x8da013c1e1085e) (w 0x164c15d85d50316 0x15e31585d48057 0x86453284090826 0x1b2015c5c90056)) (q (w 0x23a42e9802b0fce 0x41c08280cd0b96 0xdc41ff83e680bb 0xc741908813068a) (w 0x9c186805d085a 0x172c47485cf0b7a 0xc01e85c10b92 0xdac0668011000a)))) (q (q (q (w 0x1bc083810501ba 0x103a013c1e1085e 0x2ec2c9853f0ad2 0x237453282670432) (w 0x204c2048395073e 0x69c07a84c70872 0x1762e5842d062a 0x1b447c82e70f0d)) (q (w 0x174c0b085c30056 0xdac013813f00ba 0x1bc08280cd01ba 0x78400180050022) (w 0x17244748107085e 0x412008c03d0b82 0x16fc06d802780d6 0x65411b85d48057))) (q (q (w 0xba40ed405d8316 0x2ec3d5405f8572 0x231429e84090dbe 0x1742ea853100da) (w 0x17c0c581950326 0x16f40158009010e 0x172c47481070b8e 0x272c235402b827e)) (q (w 0x1762d687e706de 0x9e16480270ded 0xedc37c87470a0d 0x76c2eb81f30756) (w 0x1b4013818b0662 0xac1b580dd00ba 0x172c4748107027e 0x1752015c5c10b92)))))))) (q (q (q (q (q (q (w 0x17241a980270aa2 0x134c10c84a880bb 0x37402e806d073a 0x20d43f3405f8b96) (w 0x95426983ed044a 0x15a033c39d0b5a 0xdac033806d06a6 0xac49a840900be)) (q (w 0x172c47485cf0b7a 0xf400885c10b92 0xae083842f03c2 0x1b400c89cb112d) (w 0xffc2ea82550796 0xddc1ba833d0686 0x23a40158069062e 0xf42e085c90b96))) (q (q (w 0x24d4204805c8033 0x1704013818b02e6 0x18c26d4027819a 0xc5c04481050002) (w 0x606687e70f56 0x1ac2e188890b7d 0xc3409f81050082 0x9c03687e70002)) (q (w 0x42c2e385bd055a 0x172c4748107085e 0x4401e85c10b92 0x62e98019019a) (w 0x461f683ef0e21 0x1002013c3690b91 0x9c3e3802b86f6 0xc3c18b852d0022)))) (q (q (q (w 0x172c2e785c70b7a 0x9e06a80d30b92 0xdec3e3806906ed 0xf841ee840106fa) (w 0x172c47485cf0b7a 0x172c01383c70b92 0xdac47485c101aa 0xf42e980190002)) (q (w 0x660ea84008003 0xddc1a181490689 0xffc388854d0122 0xe5c00c837d06f6) (w 0x418a8813073a 0x172c2e4803d0b82 0x173c2e385bd11d2 0x9e1f7802a8003))) (q (q (w 0xae2eb80b50ca5 0x1b201ec42b13e5 0x131c495404189ee 0x17605e806c80af) (w 0x206a02fc63100d9 0xea43a983050972 0x299446e8937093e 0x104c002897302be)) (q (w 0x1abc01882a680cf 0x14940e584a7124e 0x10944fd86350c8e 0x1ae05a800080d3) (w 0x1ee10482050015 0x18644c284990821 0x20616a89fa80fb 0x90a042c20713d1))))) (q (q (q (q (w 0x8b40364087909a 0x28e118806c8123 0x1b205bc4f300d9 0x104c03640bd89c2) (w 0x526263850081eb 0x1b20b0c4c70821 0x131c11f417389ae 0x64e277806c82eb)) (q (w 0x1b20cac4f500d9 0x131c1d341a7874a 0x75611a806c839f 0x1de20edc4c7082d) (w 0x208403641e1898e 0x7f6248806c83f3 0x1b20a5c14b00d9 0x131c43442139156))) (q (q (w 0x8c6464806c845b 0x1b211ac4c711b1 0x1bb40364237940e 0xae64e2806c847f) (w 0x1b215ec63300d9 0x1f84036430591ba 0x5360a6806c862f 0x1b2190c54f00d9)) (q (w 0x292c036432994ca 0xcf652f806c8663 0x1b219fc4c7110d 0x131c47d40cb8196) (w 0x31e063806c868b 0xa2a0acc15900d9 0x6bc036428b898e 0xd3e405806c835f)))) (q (q (q (w 0x1b21afc42100d9 0xc6c036436989be 0xdc63d9806c8637 0x1b21bbc91100d9) (w 0x131c2b1438f8e46 0x77e0ef806c8723 0xf02129c25300d9 0x273c0364395898e)) (q (w 0xe36263838c872f 0x1b21b1c36300d9 0x131c31f439f8aaa 0xe962ac806c8747) (w 0x1b21d3c4c70c29 0x1bf403641cd839a 0x37e06f806c8763 0x1b21dbc6c700d9))) (q (q (w 0x131c12043c18d2e 0xf2e382806c8483 0x1b204bc4c7012d 0x5ac036415182a2) (w 0xf36357806c82d7 0x1b21edc76100d9 0x131c27543dd8e6a 0xf86263841c87bf)) (q (w 0x1b21f3c4c70845 0x2640364197832e 0x10364e3806c8133 0x86a1a9c35300d9) (w 0x212c036421b898e 0x10462a4806c881f 0x1b2209c51f00d9 0x1a4036406780ce)))))) (q (q (q (q (q (w 0x1f6263807c80d3 0x10fa036c6d700d9 0x49e09389fb084e 0x29e220bc6f30cd1) (w 0x504314849d0346 0x10bc06b8299053a 0x107610182f28283 0x3ea210c3810809)) (q (w 0x108e00180750356 0xca2213c7d503d9 0x4f211dc23b1342 0x12844d3432981c6) (w 0x10ae09d85290a4e 0x191221ac40b08f1 0x7fa21bc65104c2 0x227c1f681ff870e))) (q (q (w 0x43c23f87ef080e 0x113e08780008873 0x10e222dc1b70805 0x17742f185ef0bce) (w 0x10e61f886f10b76 0x11a633482770cb5 0xe9a235c0d104a9 0xfc432443a7833e)) (q (w 0x11e62f188190bc6 0x7fc2b6839b05e1 0x1f0417941ff870e 0xb34282856d059e) (w 0x194a166c4e709d2 0x101c1bc82770982 0x82403981ee859f 0x43c2e1420982aa)))) (q (q (q (w 0x3be0778118870f 0x19ca08cc0eb0209 0x1cc08c86d901de 0x19341a680350062) (w 0x42c2f181110b46 0xf62077c107070e 0xcc44588a501ee 0x155c1ec40f78052)) (q (w 0x286a08cc64d00f6 0x222c35881190bfa 0x3dc01880730ce6 0x178a077c0ef020e) (w 0x3be1c380ef0216 0x3be07781110b45 0xe5a07bc7d504d5 0x1943dd411981ea))) (q (q (w 0x1960f98207002e 0xe1e09b82db00ad 0x35c52080310a65 0x8021cdc2e10386) (w 0x10ba246c4a3041e 0x18a43b382070062 0x128c1cd848d01ae 0x123608585e48737)) (q (w 0x4cc4c282070049 0xe6c435884e804b 0x17a43b9865a8923 0x17cc3b986668927) (w 0x161419283ae8933 0xa0c2a385390b1e 0xb2c10042818502 0x180c140819d05de))))) (q (q (w 0x128c0da84ab0cc2 0x7dc04642838736 0x67c010408d828e 0x107c04641f78266) (w 0x6740fb8017028e 0x6d413384ab05e6 0xa04134841e811b 0x133c08f821d011a)) (w 0xa0c16d852509ca 0xe6c25181b50956 0x11b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10200817688),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(8,14315123812294747291714),(9,1491030),(10,1523798),(11,1425454),(12,409873201192624198),(16,8486322025807343861928),(17,1085494518957334697),(18,75264524664630714949877933),(19,6107553869),(21,8855256894083166822423),(24,1425561),(30,134702188298408),(31,14832787611),(32,16443154546),(34,136901480013993),(36,96768768565387),(37,96768768655499),(38,14832722063),(40,129207784136843),(41,129204697268392),(43,1117022462577901683),(46,9003029023752843591794),(47,842266599142613106),(48,435806883542358030672054009992),(50,72844311558362866643296273),(51,71032915135891115821031538),(52,616567892414779951941514756210),(53,684594975807381527),(54,1121525515335147634),(56,435807790716356108556700885127),(60,69823804402924402805981206),(61,8412526042863006523534),(62,75264524642095671027277939),(63,1085469777194246313),(64,8375673092609590755485),(66,1085496714558021798),(67,5903597677960021598250),(69,127005875314841),(70,4888630219188593281978731829084215),(71,1121528813870252237),(72,100617462112370),(75,544749838977813500052443857011),(76,124257364795506),(77,1026919682966642856),(81,102816485367922),(83,1085496718115225780),(84,6936791009019655561365),(85,134700644655253),(86,68915745429563624255717533),(88,3758489617),(91,136905640812658),(94,134154512908402),(97,959382729845317768),(99,1026919682631073906),(101,124257498996850),(103,4026925073),(107,10470162465),(111,842269348122902642),(112,8855491047726470709262),(117,66800826086393288456257672),(119,12214255649),(120,4169383045456785006606),(121,87971467477131),(122,129208120270962),(123,37886689724129580317715244818426380422),(125,8486322025257252274310),(126,1058448728917401757),(134,5301805073),(140,1099007517198622834),(145,91819019944070),(146,94018043199622),(147,8523206508404574322854),(148,124804368777350),(149,14905419600110310195234),(150,92918531571846),(151,95117554827398),(152,99515601338502),(158,102816485163155),(160,71031218021921685289123873),(161,9187559541273404022956),(162,1121528813869989969),(164,1117027411990839411),(165,134155586928754),(166,136903963148402),(167,12415631392),(168,8670811988390866919538),(171,1103484725190959258),(172,1080992566047318130),(176,15705333875),(177,819750800968704134),(178,1121530460251816088),(179,1035927981128999046),(180,98967590600794),(181,117110606110834),(182,1080962878159519856),(183,9150639005135377096731),(184,277330306866150144393750085666),(185,134705409581170),(186,819754100241612915),(191,9039422560108445917239),(196,8671010148973494280327),(198,810742502202146832),(199,1116992773615460380),(201,16712114290),(202,16443416690),(203,136903963377778),(204,9187537022175688433839),(205,1012659133566734209357168435218),(211,117112149532786),(214,129205234262155),(215,9187496463389554835570),(216,1026919682631073959),(217,1053944578930204810),(219,102265051127866),(220,15052993574142812373024),(221,6107562013),(223,517970588104056911),(230,136903963025522),(231,14228807795),(232,71333523232276441975726225),(233,12415533088),(234,102816619585650),(235,6789122481387425915016),(236,463924643528040486),(237,15436898419),(238,1040432681274458250),(239,9003006506854553919602),(240,1117027412326383731),(250,1103511113872875695),(252,101167351881842),(253,103915124400186),(254,8670915580528077717550),(255,153824246902134472898986976000167484080160),(256,132506990379184),(260,127005338443921),(265,124259378307186),(266,1121498023584800846),(269,74962256307208068730814579),(271,86321931640974),(272,8634125667475641458857),(275,6973684503214724161680),(276,12685074613),(277,100617461899411),(278,837770147146121331),(280,1121520564580032626),(281,86321931624587),(282,6899902034917157068915),(283,102816686727282),(284,1116994974383554617),(285,38883691855559650948938427527842644082),(286,1117025211356913779),(287,846779546565165170),(288,63779392569394),(289,517946396431958042),(290,120958829699181),(291,1121528812594897041),(293,13724918086023686815826),(294,36574212369411884148392002),(295,8412706190696929132712),(297,115461405974642),(298,517964540790104090),(304,486447589735653418),(309,69519950035413761118060678),(310,1080967270702374960),(314,12416622685),(315,7583948832),(320,19940752691207860365226316961920942114),(324,130304678666394),(325,7718264899),(328,66526695063584),(331,130304208887976),(345,1085496718316134569),(347,1035891142052929558),(348,136904768422002),(350,1121511768487010418),(358,164716107881909672765056276547289361956896),(359,8707682954685415079968),(370,8523422707025748263080),(373,1035913683047768091),(378,132506990543017),(379,2028466290842674116885172300431366),(380,712771),(381,8892123369431062618246),(382,1121528813870399661),(385,15504023778),(386,8338874179505261527154),(387,1117025214175879373),(388,1876124),(392,75264229273503114548084790),(395,124257364779122),(396,12027736551054878818376),(397,9187559539073642471538),(399,9187523502580377649304),(400,136903694680178),(404,12550840467),(406,127008761258150),(408,1121525515335155826),(409,1085496718114914480),(410,8633913992795529773222),(413,136347495669789),(414,9187537021625127215218),(415,6936818044912748806259),(418,1117022462577893491),(419,72846414644858892733243561),(420,15705284811),(422,125359158263965),(423,9187559539074112217202),(425,1058472917166243954),(426,16376365229),(427,1040455770481967273),(428,14832722058),(429,74961813355662319786721432),(430,1026923531458699403),(431,124255217016946),(432,55617229250801190030164104),(433,616564568016534636626842181746),(434,465517444485211665817465389194),(435,96217066496033),(436,68915708536074926610923634),(437,102264782405665),(440,842273747041992818),(441,481935193277063182),(443,136904365998194),(449,55616786528941771397922950),(451,1117022462510735475),(453,16106790929),(454,1053968764360048690),(455,136904768684146),(456,8523183987107499745395),(457,1026924631440031898),(458,1085492317383893107),(459,134155587002482),(461,16174653473),(463,102816619380850),(465,6899902032168378056819),(466,136901480063090),(467,842273197621878899),(469,1085494517279621265),(470,1058458625931321514),(472,1099010263024574578),(475,120958427046002),(476,1098999267841179804),(478,9187564043223495475352),(480,8671010145125203771506),(482,4243233078744281964594),(484,8486322012607298027599),(485,136903694557298),(486,9187505490932123762802),(491,16644776088),(492,819754099772031030),(493,1017914133247574130),(494,8671010171516301705330),(495,8634112118189758013490),(496,942181),(499,837770147750010995),(500,56825417187133271686398026),(505,828762943663128646),(506,10470162464),(507,247616118703174372530829410332),(518,100616455217266),(519,129754990026866),(520,1121515066619011186),(521,100617461899378),(522,15705358563),(523,1080966175620202557),(524,3948067152569081397327),(525,129756399370272),(526,62126165327889),(528,50582836740113),(529,1058472368484507787),(531,571997213563184317154685239438),(532,132502896615563),(533,1085488469898657973),(535,10201727009),(536,702641815480746017),(538,517973337956999210),(539,8633895941007986835498),(540,72542264494365691754537019),(544,8892389114798721630353),(545,14564352155),(549,1121528813870399705),(551,1245217),(552,1058448728514699406),(553,9664315425),(554,9664413729),(555,128652524994593),(556,128653061865505),(557,102265050841120),(564,131953878056992),(565,4243165518152532975645),(566,1085466478122246234),(567,1080992019110232232),(568,1085496717980836013),(569,1117024664621220008),(570,16106864721),(571,486447590205513807),(572,12215091254),(573,68916926097749932372074644),(575,753689),(577,1085470876840091821),(578,10469720097),(580,1085494517279613073),(582,102265050841121),(583,7969714102104837218440),(584,16174653597),(585,837755297832828960),(587,136355548954656),(588,8633913981795782033440),(594,8412557571358933221529),(596,12550815901),(598,66528037240864),(599,14832705692),(600,72846414752945283790135462),(603,1121528813870096557),(605,72846377854976078946623630),(606,70730536107033769406750889),(612,833266547921461338),(614,16107405404),(618,130307362480202),(620,32989040082969),(622,16108003420),(625,842269349062525062),(630,1675405039931916340),(632,14831714336),(638,1040428282691068039),(653,70727916354087589706612764),(656,842269348994678816),(661,129206173704365),(662,14351864145614343323654),(667,8375673092610127626397),(669,3186967),(672,1085492868750647441),(673,1121523314097250473),(674,8855473083357954695207),(685,1121528813870227632),(686,87971266175111),(687,3350845),(688,1035908187906162790),(691,128102769434758),(693,14942313105852063088706),(694,15052993570294320398402),(695,1085466478122246230),(696,12064621030353373036610),(698,132505111339181),(699,1080944184179867760),(700,1121528813870252205),(705,134156593627341),(707,129205167079563),(708,16107307089),(710,1053922586415644778),(714,120954399490073),(715,1121530462466408600),(716,1121524965713928361),(718,136901480038569),(719,1121528812326428817),(720,75264487762133718606119112),(726,517963990765748250),(751,900817241917956230),(752,8523413677836462317741),(757,704545),(765,136355617005785),(766,14765465781),(768,819735405792378934),(770,837749804301860922),(772,80273610948686),(773,47833453879321),(774,98967590600790),(775,579424854020289055635369484460),(776,80273610948698),(779,1085495065290580110),(782,1121528813870317737),(784,8892389116999087227068),(786,1026942225639629000),(787,1085496718115152076),(788,13758734493),(790,9187577545776241746090),(791,1058448728581857422),(794,124807254859944),(795,127558852821201),(797,9150666051479267565734),(803,1099003118413635752),(812,522480784801194034),(814,842269349196734606),(823,62870636662092568835793031),(826,1085494517749383337),(827,136904768463029),(832,1121530463808462880),(839,1080949677777747996),(840,8892172917275381571719),(841,1026941673333424296),(848,132506923163821),(858,1121528264315601077),(862,8892398123648451748006),(873,1121523315305160857),(874,8892375604000712237256),(876,125359158403281),(877,10469621793),(878,66528239034471),(879,4243192539750297198647),(880,12282380457),(882,136351656902713),(883,1058448728514674830),(884,8486322025807008301209),(885,101167352111239),(887,62126165450784),(888,131951865233501),(890,891808944627974279),(893,66528037625912),(895,972877036053012616),(896,16375980203),(899,1040432131049119914),(900,120958292951208),(901,66495163239816956612108314),(902,127005875388591),(903,136901480038553),(905,1876156),(906,83568923975735),(907,136349643341914),(908,9150666050924813647900),(909,102814740168794),(910,1058448728581857446),(911,136349106503713),(914,1121524407836917846),(915,8634112156672665083962),(916,1085494517078286505),(917,1040432130981970062),(918,1035891143059628115),(921,132506923581661),(923,7969714099905478402183),(924,842269899086766219),(926,1876061),(927,16711983288),(928,131953543487632),(929,132505715417264),(930,129206173802669),(932,1085496716369961130),(933,132502963200105),(934,136351858475181),(935,102816753819802),(936,79170877661263),(937,9150666051479267565703),(938,9150666051479267647654),(939,75264524642111064458494120),(940,9187577528178417647654),(941,70730536107031019956355210),(942,100617059377294),(943,9150639005139001606187),(945,1026919682631098536),(946,100067437764751),(948,1058470169058599051),(949,837765748697038983),(950,132506923581610),(951,62870599759597222430384270),(952,824185123242246158),(953,32439351377949),(957,14765433011),(959,12617424989),(960,15839494325),(961,103915594293390),(962,96218677321870),(963,517946946456313882),(966,103361676959792),(977,132505916629165),(981,63228026216470),(986,15838453821),(987,15839469781),(990,14564253830),(991,7583563793),(996,127007620407462),(997,100063276326966),(998,1121528813870252208),(1001,132499271581721),(1002,69823878608786598065922194),(1004,127005942538409),(1006,84672664182926),(1007,84672664182923),(1010,62129655578703),(1011,63228026216518),(1013,1085494518957400233),(1015,3691380761),(1017,481935743771099215),(1022,12684034080),(1023,517972787999858726),(1024,127558852821192),(1027,136903694680245),(1028,7584055375),(1031,136903963148469),(1033,56630687973455),(1041,508963388580814922),(1044,136904701305001),(1047,47834259185689),(1048,837768498281513018),(1049,122105197364106410166902818),(1050,16617195862012337906097615151594356742),(1052,132506923581644),(1056,132506923532469),(1063,132505916514461),(1064,124802355322930),(1067,47834058014727),(1070,64325188755488),(1071,50033282474013),(1073,120954399686688),(1075,62128581632032),(1077,1810464),(1080,127558852821209),(1081,1121521666105114777),(1082,1121523315305275561),(1083,6973711533054328791094),(1084,129207381868717),(1088,134155184070837),(1089,136903963140277),(1093,819741454247182390),(1094,129207381631133),(1098,1058448728716075162),(1102,745501),(1103,32439150051353),(1104,14905419600110645796898),(1105,102816485294234),(1108,50033282228250),(1112,1058449279075868826),(1114,1085463729074946190),(1115,14564352146),(1117,8633913992245169733770),(1119,1085463728604979342),(1122,129207784259722),(1125,1040428282691272873),(1126,103366643761299),(1128,96218677100583),(1133,15839207605),(1135,8633913992245169840270),(1137,127005942538415),(1138,788210208669253766),(1140,10201284641),(1142,1040450824424702118),(1145,134154647208092),(1146,4280162589091381600311),(1148,517946396499173414),(1150,16107307040),(1158,1053905541636317274),(1168,8412526042313250930856),(1174,100617260753031),(1175,99517547561103),(1176,1085463729074913426),(1177,102816283992218),(1178,127008760971398),(1180,102816753819818),(1181,1099010266178748588),(1182,101716571013289),(1186,6862977020473640075402),(1187,1117025214175502509),(1188,129207784399021),(1189,129207784300717),(1190,842269349196808334),(1192,101717107974310),(1193,837755298839748666),(1196,8486335539904828006570),(1197,481935193277063238),(1199,68915745429565822809120915),(1200,5301862417),(1204,9150508399649356980372),(1205,6789199049178630791316),(1206,102815075819662),(1208,1058470169796796554),(1209,1040455770549117063),(1212,1085496717980590253),(1213,1067480117562171565),(1215,1053944579802652841),(1218,1121528814205984944),(1219,136905036882101),(1221,134156593750204),(1226,1121523315976298665),(1227,4243233072696968011855),(1228,517972787932479526),(1229,828762946549137542),(1230,128104850071694),(1231,103366643851411),(1238,14564303000),(1242,8744810635517526139046),(1244,14027415690),(1247,1925349),(1248,16175112368),(1249,1121528813870317752),(1252,9150666051479267508390),(1254,96768768606347),(1265,1116991675178483832),(1272,132506721845421),(1277,124806650757288),(1280,1085463728873414798),(1281,68915671624569631903293594),(1282,8412544060560386654376),(1287,1121521114201645228),(1288,102816485359770),(1289,810742502202212376),(1291,101167352111273),(1292,100617059377305),(1293,6789217058629136621704),(1294,98967590600782),(1297,1035930176594763834),(1299,96768767647783),(1301,70729023428980979902038154),(1305,62126433886240),(1311,842274297670393994),(1312,132502896590993),(1316,96218006110343),(1324,1058442681200525451),(1325,127008760971407),(1326,1121530463808970936),(1332,14027382918),(1334,1085496718316142761),(1336,100617462104217),(1341,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ca08fc4711071 0x128c100824700ca 0xb6c29284f90d0e 0x128c046840b0e4e) (w 0x1960ed811f0a06 0x8f41c382390ff9 0x1cb4009408d8946 0xfac34286a30fe6)) (q (w 0x199435f82db0a52 0x99c046811f00ca 0x1960ed839b0946 0xbac2f882d10f0d) (w 0x1db44868280811b 0x34408e818b0d3e 0x1dcc3c382b5050e 0xe6c0da84ab05a2))) (q (q (w 0x194046822303b6 0x102c2f940d18922 0x139408f851a823b 0xa0208fc4a30a4a) (w 0xbbc3b68287023a 0x17bc08f82cb0386 0x88c04680d10bba 0x6d425581db00ca)) (q (w 0x92032c4910736 0x149411e84e510a2 0x13c4291408d8946 0xde420484cf09ca) (w 0x1394143850881a3 0x1db40b784f106aa 0x12fc1bc844901a2 0x70c2ba8787056a)))) (q (q (q (w 0x23416584b7038e 0x128c13382ad0446 0x14a2046c0650736 0x12dc0b08621095e) (w 0x128c09c802508ba 0x23411c82ee804b 0x9411e83870596 0xe6c251826700ca)) (q (w 0x21ac0e640258922 0x23616f880e80cb 0x23b2068c463071d 0x88c32f411d8656) (w 0x296208fc2710f56 0x4c409a8163125e 0x51e08585f08273 0xfda055c0ab0189))) (q (q (w 0x193c1e481bf0732 0x58422586430c96 0xdfc1be86530c4e 0x21cc1a8847901d2) (w 0x100c322864d0026 0xc62074c0ef080e 0x1dec0f04163873a 0x11e443b84a90a4e)) (q (w 0x34c15d416f87d6 0x4ac05d8191044a 0x1944008856b0a76 0x1f9c313801b0646) (w 0x7fc00986530f56 0x192c14a8293051e 0x101c32686430bfe 0x190432b83ef07da))))) (q (q (q (q (w 0x3bc20180e902de 0xc9c166401b8c92 0x192c00d850d0a16 0xfbc20386430bfe) (w 0x3a40b786410cae 0x6e32480ef0806 0x2ee07789610c89 0xb7c1ec8211059d)) (q (w 0x194c42784a10a52 0x11e41fd80ef06fe 0x2ec2d186450036 0x9da00dc0ef080e) (w 0x2ee329864501de 0x86411184a90cb5 0x23d408885a481d3 0x2344137412b88aa))) (q (q (w 0x1e1c12182e70316 0x1c407b416f8446 0x2c03d81ed03de 0x1cc4ce821f100e) (w 0x1f720c8c0310a32 0xc403981170156 0x1f940b640ab8a2e 0x1124232848b143a)) (q (w 0x165c28a852306aa 0x1f2c42f85e2833b 0x42421041b58c92 0x42633f85ed0b56) (w 0x17342e283f108d5 0x2d408f41e18b76 0x100a0fbc0bb023f 0x7b20ffc3eb089e)))) (q (q (q (w 0x13f41c8821f01ee 0x7cc10185a500e6 0x6ec2f281fb0f1a 0x20c4012866906fe) (w 0xc432d865f0cc6 0x44420340f78c82 0x1fc10485890b4a 0x199c4c5866883f7)) (q (w 0x9741f587f31012 0x19a2100c2590bfa 0x24042814104ee 0x1784116839102c2) (w 0x80407b883102ba 0x197c1ce865b03f6 0x2162e28031002a 0x139c3f3883507c5))) (q (q (w 0x9c426880d30172 0x2e6111839d04aa 0x87c1c88205084d 0x18da069c03100e6) (w 0x117419987cd02c2 0x50613b85d681ef 0xbcc16581f301ee 0x9fc00085d105de)) (q (w 0x23d4157843683f7 0x1394245849d09a2 0xe7416585270a52 0x80e17482768403) (w 0xd3409f84090659 0x105c10088f90dbe 0x5410186a70ca6 0x16d2100c2cb0e26)))))) (q (q (q (q (q (w 0x105c17980d30222 0x219c09580ee8407 0x144c29484e507d6 0x12d425984490916) (w 0x1c4c06988730b12 0x582095c629002a 0x7bc0f58a5b0346 0x4fc47c81b4843b)) (q (w 0x804101812b043a 0xb2c38980311242 0x23e407788668257 0x80616587130406) (w 0x10fc026852b02c1 0xfac100813f03e2 0x72c29285290a22 0x4ac04d81f30062))) (q (q (w 0xa94151827f0542 0x85a0e5c2cb0e26 0x4ac0e5800b00e6 0xc413f82cb0e26) (w 0x4ae15282a30542 0xad20e5c1f305d9 0x80611188f9144e 0x72c10080ef05dd)) (q (w 0xa84018827f0256 0x3dc25b87568257 0x27ec18140f79382 0x4ac07b82070eae) (w 0x7ec01882a3054a 0x2c40c6412b810a 0xcbc08986fe8163 0x10f44008871095e)))) (q (q (q (w 0x236c4c584b902c2 0x2c412c85fd04ba 0xc413f8207041a 0x2ea058c17d03e6) (w 0x9b412a82b1010e 0xfac08b807305da 0xa6412c85fd0e82 0x6360f9803104fe)) (q (w 0x49c4bd81c700ad 0x634154815d0e1a 0x2c6018817d0162 0xa740ae821d1241) (w 0x25fc2408056831b 0x6341548a7b1196 0x1ef4247418d8e26 0x12c2228077024a))) (q (q (w 0x60c465811303de 0xaa41718177030a 0x49a0c1c0310e9a 0xa740ae870d043a) (w 0x60e018818d0306 0x6160f584810c75 0x20020c6c3b5039d 0x7b4257848108e6)) (q (w 0x4e404e810301b2 0xc449d818502be 0x7b209cc137026a 0x2404e81b30206) (w 0x124515409d8062 0x265c24c40498206 0x41408381130212 0x540d981e90fbe))))) (q (q (q (q (w 0x24bc0f641098062 0x4dc02483eb0212 0xccc4da809d0062 0x236c12d818d0272) (w 0x9642fe825d04a2 0x60c09b813b0532 0x5413f80310162 0x27643588628093)) (q (w 0x4ac02480010bb6 0x1f72024c08504fe 0x2c6018808580e6 0x2c407586d90dfd) (w 0x42601880730d06 0xd408480d30015 0x1b6c0398209069a 0xfac201810708a6))) (q (q (w 0x25a01ac0310d06 0x17a40e4870d0226 0x5f444e8a1d0552 0x19fc01a85fd0306) (w 0x10742d340358062 0x1a2434180d308a6 0x1b6c2494025804a 0xa841518645004a)) (q (w 0x1242e48035042a 0x6a40b0402584fe 0xd60be8a7b1196 0xcfc16381030e55) (w 0x12650e819f05b6 0x33406e88a90bd1 0xc401a80490e9e 0x19fc33e85c9073a)))) (q (q (q (w 0x12e44b94049804a 0x236c257880109c6 0x96409b821b0bfa 0x6a40b0874f01c6) (w 0xa8c3a780dd1272 0xb0439540978062 0xe9c00540d38e1a 0x37408180d30612)) (q (w 0x34e04b8031006a 0xd416383090725 0x32084c0d30062 0x42416c89fb0606) (w 0x25c018803502ea 0x42606982c70592 0x57438381c7024d 0xd416482c70212))) (q (q (w 0x34e06980970062 0x67c4fd83030ec5 0xc401a809701a6 0x33413a83e4812f) (w 0x29b42eb40d38e9e 0xd40b085c10dde 0xd613f817d14f6 0x6b40d289b90e91)) (q (w 0x15e417e84b702c2 0x10144bd87b48213 0xdfc377801705de 0x284c15581090bae) (w 0xe740698035054e 0x25c00085cd0b96 0x9613f80250092 0x50408482db0479))))))) (q (q (q (q (q (q (w 0x284a01ac5c90002 0x12628c880708ca 0x284c43883950281 0x1240b284fb0a1e) (w 0x772024c5c90002 0x12040d6833f119a 0x524180880102c2 0x22a42dd405780ae)) (q (w 0x25e16284a9019a 0x175a02bc25700ad 0x15c22484610fca 0x100c1f585270d26) (w 0x12404b83450916 0x172c2e6839d0ba2 0x9400085c9006a 0xfc40008402806b))) (q (q (w 0x173401a82dd0b76 0x27ec1048588806b 0x14644398871011e 0x1261bc873f0062) (w 0x12422e846502d9 0xfac13b84071106 0xc447183a70806 0x15e15980528093)) (q (w 0x117422581610332 0x2aa047c1091386 0x25e39f81170322 0x1ef40b0807708a1) (w 0xc43698543132a 0x34e1c584068157 0xb5c4c3849b0285 0x25c32e8873143a)))) (q (q (q (w 0x2ac06985a700e6 0x238c39f808f0092 0x58401140498062 0xce41e9408f8566) (w 0x284407f80c1018a 0x4dc01e826309fe 0x9941e188f2812f 0x34e16b85270952)) (q (w 0x25ca072c0e50469 0x8bc098815f0d7a 0xb5c04b852501a6 0x23c02488e301ca) (w 0x24c204bc1610062 0x1e002800702be 0x24cc1d180950181 0x22d417d81030202))) (q (q (w 0x6c40cf82071482 0xc0c04b8007126a 0xc404788e302c2 0x23940af86e6812f) (w 0x14c451810301c6 0x23c04b86a10352 0x25e01888e301ca 0x1d4c0af86e702c1)) (q (w 0x25ac10b40d380ee 0x7ac0398101038e 0x42601881a90dce 0x25341a5810112d1) (w 0x4240aa81b10e8a 0x233445182c9012a 0x6a44b8812901c6 0x233204ac031137e))))) (q (q (q (q (w 0xc40f481098726 0xca4005412781c6 0x48c0718127129a 0x584181863b02aa) (w 0x12404b80d3012a 0x12601888e301ca 0xc4072896d0245 0x2b44664097820e)) (q (w 0x7a43b2836701ae 0x5540af809700e6 0x25e0b083030062 0x30406e82bf0151) (w 0x2ac00f81050136 0x111c49a81ef03e2 0xc0c04b8a5b0c76 0x41c01888e302c2))) (q (q (w 0x2ac29b401f8092 0x25406b87411162 0x7ac03b80730206 0x25c40d480490dce) (w 0xc447180e5003e 0x48c0718108812b 0x6a404a815502be 0x238c072801f137e)) (q (w 0x3f406b401f8062 0x1a840d480531482 0x228c4af82c6812b 0x290406b80dd0746) (w 0x8bc1b38104812f 0x55c05282d504ca 0x2a6083803101ba 0x8344b689730861)))) (q (q (q (w 0x1d8c05480d700e6 0x5841818097033e 0x41c00f808f012a 0xc447180e50092) (w 0x101a00fc025006a 0x1262d5838108aa 0x1cc520818b010d 0x23e13b867e810f)) (q (w 0x2560b780cd0fb9 0x1cc04386a7011e 0x192400f865f022e 0x2fc012803111c6) (w 0xfd2024c67f0092 0x24d2043c113020e 0x1dc03a81e70252 0x25e06b83f4811f))) (q (q (w 0x314060811d0bbd 0x1dc0f3808f013e 0x4444b040a98062 0x41406d800f0c12) (w 0x2a40f8821f02be 0x2fc0128031012e 0x4441fa400f810e 0x6ac0b040a98b4a)) (q (w 0x302055c8e5126a 0x14a404d80ed005e 0x119410b40ad8f02 0x120424a843f0c76) (w 0x198c0f183eb015a 0xf940e080030366 0x87c0558105019a 0x1241ce80250152)))))) (q (q (q (q (q (w 0x21c05f801f002a 0xc400781e503c6 0x294017809a8153 0x6a017c0c50192) (w 0xbc05540ad8486 0x2b4062809301ce 0x33402781b3137e 0x7c01288e3020a)) (q (w 0x7940f1818b017e 0x3c05481c10062 0x1094181400f810e 0x45c01480c8805f) (w 0x1dc0af81ef001e 0x2a605f80250062 0x2734092809f012d 0xc4043800f018a))) (q (q (w 0x2ae05480bf004a 0x31402780930249 0x2ac08b80730fba 0x2fc01280310152) (w 0x2a612186048127 0x36412181b707c9 0xe74066804f0152 0x159c222404f8316)) (q (w 0x27c03981e90182 0x2ae0188113043e 0x25a056c48d08b5 0x24c00d804f010a) (w 0x9447180150092 0x34e01880bf003e 0x34c4e680ab0251 0x3c08281e914b6)))) (q (q (q (w 0x1ef40278085010e 0x6c024801f002a 0x9401888e30126 0x286c3b5404f817e) (w 0x3c03d81170052 0x13c03b815f03de 0x7c0128031005e 0x57c0f8404f817e)) (q (w 0x36c091408780ee 0x1c2c2f14093843e 0x9541f5895307e2 0x3c3ee80cd0126) (w 0x9447181f103da 0x2fc00f80150092 0x24e018804f010e 0x4dc11380a506c9))) (q (q (w 0x248404f812e8157 0x7ac08180750156 0xc403981010706 0x217c34785e88157) (w 0xf4c2ad830a81a7 0x2b4069874301cf 0x541ce802f077e 0x3443c816081db)) (q (w 0x48c1a5843d0142 0xdc17f84af065e 0x35c07680c90ace 0x232c0f583830156) (w 0x1d40398101001e 0x12402780870126 0x2fc0188025003e 0xe74069400d805e))))) (q (q (q (q (w 0x1c5408f400f8026 0x11a400786490b9a 0x10bc1fa400f8026 0xa6c07b4037801a) (w 0x238a024c8751386 0x24e0ae804f92a2 0xfac33a884f06b5 0x101c20183790b12)) (q (w 0x117c21540a1885e 0xde41f584c305be 0x12405084070806 0x34217802f11fa) (w 0x25842cd4037806e 0x28605a87aa8093 0x12408685ab0b46 0x28432240498026))) (q (q (w 0x10bc024867f0b92 0xde01b8013001a 0x1261bc87cd0b11 0xf5c024842f080d) (w 0x58a01bc00d006e 0xfb414583e10ae2 0x100c1c08389070a 0xdb43b84049880e)) (q (w 0x101c02485a70fce 0x4342d540ab885a 0x10bc055867f0b9a 0x19243f785cc8157) (w 0x166c41785a2817f 0x2ac05f839d0092 0x19f2024c42f085a 0x342e585a9021a)))) (q (q (q (w 0xdc0f9800d0092 0x3421788fc8093 0x297427d87568157 0xbc179827f0dca) (w 0x74c47140d3885e 0x7cc006842f01a6 0x5c05582070416 0x25c201bc0370092)) (q (w 0x4c2024c1890252 0x1240b086b50ea6 0x1ec07282d7133e 0xdc1068073005e) (w 0x4fc47c85c48093 0x2ec0b0863b03ee 0x45400740ab8026 0x113c00740d3820e))) (q (q (w 0x1f2401680ea801f 0x1d4c2408781069a 0x2ac098815f010e 0x1cc017807b0dca) (w 0x83400780d901b6 0x21a016c00d006e 0xd32055c1290902 0x2ac46281e3065a)) (q (w 0x1ad427d880f0a4a 0xb7c06d80d9005a 0x1240698105001e 0x1cc017807b001a) (w 0x11a2016c037041a 0x267c098404986d6 0x1ce432e876305ae 0x3e03981ed001e)))))))) (q (q (q (q (q (q (q (w 0x37406c80a91115 0x45408289cd019a 0x2a603981ed0316 0x2ae37288f90159) (w 0xa5c2fe86d5063d 0xbc4c283bd08ba 0x2b2069c48903da 0x7bc09f80ab036a)) (q (w 0xb427e80a900e6 0x1842055c00d006e 0x3fc09e86010142 0x1ce432e876300c2) (w 0xe406980ab006a 0x7b4054800f0912 0x34017802d09fa 0xdc10480730026))) (q (q (w 0x23d42728164801f 0x4c05d827f0e2a 0xaa016c00d0092 0xe6138806b0dde) (w 0x1e40358a330055 0xe7436f82cb0812 0x88c01c8715005a 0x3c05d80170092)) (q (w 0x2ea007c00d0026 0x1a9a016c0130142 0xb433f88e904ee 0x3e006800f006a) (w 0x2fc0f98145080d 0x1eac009402d91d2 0xb600980b5005a 0x17342e2817f14b9)))) (q (q (q (w 0x340168025003e 0xc7a016c00f0026 0x1174016801b0c3a 0x1652007c00d001e) (w 0x3bc32b801b90d6 0x1c5c265882e805b 0xb405a87ab04e2 0x176c14880b8805b)) (q (w 0x16f42e785c30b8a 0x7c00085c90b9a 0x3400786e50026 0x4c00786e5005a) (w 0x43c00d400f801a 0x1fac4f1401b8d1a 0xeac199842b02c2 0x165416581f3047a))) (q (q (w 0x7fc08782ef05e6 0x43c2ca8496805b 0x1dc2016c02d03fe 0xc3c1b6856b1142) (w 0x11fc203802707da 0x188c33d87e7021e 0xb414a828d0d56 0xb601783e10036)) (q (w 0x1a7413b87d30d31 0xb42f580358cfa 0x220c2b784c2805b 0xfac34c872506f2) (w 0x17ac2018277080e 0xb433e842d002a 0xe60068037001e 0x86426884e50339))))) (q (q (q (q (w 0x11d2024c39d04f2 0x43c20383790af2 0x12410783bc80d7 0xdc016806b026e) (w 0x12601c800f001a 0x45402d82f707d1 0xdf405980af0596 0x1eac17783ed0de2)) (q (w 0x186c3598403080e 0x43c377839d0d12 0x16c1d5807c80b7 0xdc016803900d6) (w 0x12413f800f001a 0x1e4107805a80f3 0xb4035804904fe 0xe40068037001e))) (q (q (w 0xa6c50782e48073 0x592024c02f053e 0x281413c8229007a 0xe4024802f1052) (w 0x3c0068037005a 0xe44027800a805b 0xbc0ae80730412 0x93a01bc00f006e)) (q (w 0x9dc1f585d7109e 0x172c3ec81e10806 0x9400f80010b92 0x340178017005a) (w 0x1822006c037001e 0x1c6c2d6858d0686 0x1742007c0cd01c6 0x7cc178810f0062)))) (q (q (q (w 0x33c2d7401f9382 0x7c4e081f3041a 0x7c1658712803f 0x9614384ac803f) (w 0x7e39e801f09b9 0x7c3ea402d8616 0xde00f85a0805f 0x21ca01cc01f0c4d)) (q (w 0x7c1a6403d803e 0x13e00f86248093 0x280a02dc01f1241 0x7c220406b803e) (w 0x1f600f876280f3 0xda2050c01f018d 0x7c2a040a9803e 0x2e00f800a8157))) (q (q (w 0x26a056c01f06b9 0x7c23d409b803e 0x2fe00f860e8173 0xd8a063c01f0361) (w 0x7c25240cf803e 0x29e00f80a681a7 0xf72075c01f0799 0x7c03d40ed803e)) (q (w 0x3de00f833280f7 0x39a003c01f000d 0x8140e8401f803e 0x33e067841481cf) (w 0x19c207ec3eb076d 0x31c4e4410985f2 0xcc418b894906ae 0x7ba08ac0f50352)))))) (q (q (q (q (q (w 0x84c0a5411f8416 0x4ae0898104824f 0x2a208fc155023d 0x13a40b840818102) (w 0xb2098c50d0a16 0x145c23388b7034e 0x2dc12c867704a6 0x4e64ce82b8805b)) (q (w 0x4e209dc1810571 0x113c01882a500e6 0x41c0eb83668273 0x6ac11d413d8062) (w 0x87c0a984e311ca 0x4cc09a81ef0f0a 0x4f42b382b88283 0x35c022814100ee))) (q (q (w 0x113c01882a50272 0x11622782a50276 0x1dc081805f0245 0x4e6317871d0352) (w 0x1cc08b814100c1 0xb8a019c1330066 0x4b40608525013e 0x4e437a81010936)) (q (w 0x5ec4ce831d007a 0xae41e881870302 0xcf421183cb0326 0xc450b8133026a) (w 0x33c1104061854a 0xae41e7814b0302 0x18415283cb0326 0x166415c40618062)))) (q (q (q (w 0x1a0401b40cf835e 0x11408e83d50776 0x5dc0c983cb135a 0xdda01bc061019e) (w 0xdc20a40cf8426 0x53a01bc3cb019e 0xeec0a682cb008a 0xa14188411d8796)) (q (w 0x4d41778a330bae 0x7ac0fe827b0266 0xb2c08e82b9069e 0xecc3db814d0902) (w 0x33c02283010776 0xdc01c80ed0636 0x4761e58061135a 0x1514329802b04e5))) (q (q (w 0x1492015c0130dde 0x5c49e84810ffa 0xae413f829f0056 0x3b408e83d5066e) (w 0x26b406780370072 0x18402283cb0326 0x101c1f88474802f 0xde38c802b8806)) (q (w 0x1a9c00681bf0d81 0x13c1d640398d12 0x1c040758415066e 0x7341cb82b90642) (w 0xfc2fe40458326 0x1040488279017a 0x1863998840809f 0x81c45a82970981))))) (q (q (q (q (w 0x4840ec861281d7 0xd2407c40ed8236 0x44c06d878300aa 0xc40d0805900ea) (w 0x25c4028823480ab 0x288c122826080b3 0x17c429680d50086 0x1ab430983f10022)) (q (w 0x16b41ce87f307d6 0x1f9c187834310ae 0x42434a86bf0d46 0x1a541a185ad0112) (w 0x1a5415b86bf0d46 0x4ac2f840438d0a 0xf8c2e980cd07e2 0xe74327882f0b5a))) (q (q (w 0xf1a044c6a30d2a 0xe74031808906de 0x29a044c6a30d2a 0x29e0ed806180c2) (w 0x1a62066c15d0819 0x4242b540d58072 0x46e084856c81f3 0x66a08ec1090a59)) (q (w 0x42412641218212 0x4e608481b88257 0x12f2008c1090021 0x1041d84109826a) (w 0x9f4048800a8277 0x56c4a2875d07ce 0x1cc2d3400b8006 0x7040e382c68123)))) (q (q (q (w 0xb7c024842a827b 0x51625181688287 0x526276828d10b9 0x386070847506e9) (w 0x2f20a6c67500b5 0x16c20a7c25d04a2 0x5f404d41538222 0x1f7a04dc1ef03e2)) (q (w 0x1cc018415781ba 0x15740ab858d12da 0x3642c6415781ba 0xea2058c0b101b6) (w 0x1afc0df83050186 0x22ec352815f082a 0xa434380310016 0x2c4001800500de))) (q (q (w 0x115c08585f302ae 0xe2f5810708b2 0x282002c0f91065 0x8fa005c20f0422) (w 0xaf2014c29b052e 0xa4034874f007e 0x64c1cb86350a4a 0x18b2014c1970642)) (q (w 0x4c201fc1a903ea 0x12b417982ef037a 0x6fc18786c5052a 0xadc33f406f8fce) (w 0x3b403740b18f56 0x6e01a800d0036 0x6c35581ff0b29 0x19240df864e8037))))))) (q (q (q (q (q (q (w 0x43c00d40358c8a 0x13e02782aa8037 0x1b2c245875f04c1 0x2c03c82f5017e) (w 0x17e41db884f13c6 0xfac1f883790b72 0x1a342018407021a 0xa54037c6ab092e)) (q (w 0x1be00d806f013a 0x8dc1cf86e1009d 0x6e00d806f03aa 0x3d406683db0781) (w 0x57407a863b0566 0x2e00584c2809f 0x1200dc10f0035 0x182c139889f0646))) (q (q (w 0x195c33683ed016a 0x6f435586bb0c46 0x1b9417982ef013a 0x4c201840706a2) (w 0x3d403040058036 0xcec2af82d280c3 0x100c09c81bd0492 0x2d426c87ef04e2)) (q (w 0x1aac35d86570d1a 0x141568013013a 0x2a2002c01b0dca 0x1200dc08105b2) (w 0x342e94005821e 0x17342e485cb037e 0x2a040c00500df 0x16ec09583b70892)))) (q (q (q (w 0xfac1f883ed0b36 0xde41bd838106fa 0x9dc20384030bae 0x404085db0b9a) (w 0x1600285c9000a 0x110c01f400b874a 0xaf41188415112a 0x1dec13c403f8146)) (q (w 0x1414d840307d6 0xd405a80b08103 0x20600680810026 0x3542cf87a30c19) (w 0x9dc2d483eb06f2 0x19f40868403080e 0xe2054c005002a 0x9dc2d8837900f2))) (q (q (w 0x6fc021810d080e 0x167c0a284c080f3 0x16ac1bc847508da 0x1403c810d080e) (w 0x167401a40798152 0x2314446807d105e 0x102c32c86870432 0x164401d824b0292)) (q (w 0x4407c85e9023a 0xfac1f683ef07e2 0x100c05780b30626 0x1a141ce87ab0fce) (w 0x2a403c86070cfe 0x76c002850307c2 0x12008c081001a 0x196050803b80ca))))) (q (q (q (q (w 0x440028017074a 0x2dc2c1802c80f3 0x10e423a402d901e 0xedc440802d08b6) (w 0x2dc201840707d6 0x4403c802d800a 0x44002801700ca 0x1960378011821e)) (q (w 0xec509800b0059 0x440008005002e 0xa24073400180ca 0x2e24d8780800b) (w 0x238a008c0490119 0x34053402d8542 0xc406980588077 0x1f7c10b40658002))) (q (q (w 0x450c876900a2 0x1bc09288c480df 0x450c80530456 0x340ed894b07ce) (w 0x902037c0010062 0xb2c13b84030efe 0x2314111818b056a 0x108c23480350072)) (q (w 0x76c000803100de 0x1e600a800d0076 0x1e4032c94900c9 0x203cc00d03b6) (w 0x1c24538407d9432 0x100c0df83eb143a 0xc403e80150002 0x102c1f940818002)))) (q (q (q (w 0x19fc35284c9062a 0x20600080150102 0x23600089470061 0xf7c18a84e50eb1) (w 0x9ec10c813f071a 0x20404682a10e1e 0x1e400080150086 0x34c018408d801a)) (q (w 0xb6c24140a78002 0x2340008031014e 0x29e0df8750811b 0x29c054c0e90719) (w 0x6ca053c40707ea 0x8340418047808e 0x29c08b80731482 0x10c01a840706f2))) (q (q (w 0x1e400680010062 0xd1a057c08d0026 0x106c26040b18416 0x81c37481c50386) (w 0x401880af0266 0x492057c08d001a 0x2904106866f12da 0x29c1bc811700e6)) (q (w 0x3940218035080e 0x4018801300f2 0x23600680af011a 0x17a404881170edd) (w 0x9dc3df83790b12 0x20401c802b080e 0x10c0008031002a 0x28fc13f85208103)))))) (q (q (q (q (q (w 0x2b400080d3033e 0xc404080d3026e 0x1e4006808d0002 0x9dc05485e88103) (w 0x23401a80390056 0x2040098079001a 0x414028899a8027 0x14c14c822b06ce)) (q (w 0x76c03783e712f2 0x28640098107001a 0x76c03280010062 0x8342584035801a) (w 0x8641e2845480a3 0x4fc224827d00a2 0x17ac01889990866 0x34021840b0002))) (q (q (w 0x22fa028c0130006 0x244119821f0246 0xc5408886db08a6 0x10c00985eb00a2) (w 0x401883e7001a 0x4fc46f810480a3 0xc54070899900c6 0x1cc10f860880cb)) (q (w 0x19436d84530466 0x41c01883e700a2 0x400980030bd6 0x14601a800d0086) (w 0x2904007806b01ad 0x1152007c19f0d22 0x3840df80630cba 0x3740024065862a)))) (q (q (q (w 0x3c03286db08a6 0x1440698137015a 0x401880431432 0xd400985eb001a) (w 0x114c0df8454800b 0x20240788242801f 0x1a1433286a30112 0x6fc04a865a806b)) (q (w 0x1400980ef0bd6 0x146000803100e6 0x1cc02880950cbd 0xec01c8035001e) (w 0x108c02c88c50316 0x340ed80010062 0x4c00280ef0bd6 0x10d43a587fe800b))) (q (q (w 0x83445f818b027e 0x46a01ac0731482 0xe641a08121089a 0x208c1bf84330742) (w 0x3b418a8813056e 0x374042403b8816 0xec36d867f00a2 0xf8400780350072)) (q (w 0x3400080310086 0x4c00280030bd6 0xa8c05b8a5c800b 0x562006c0050002) (w 0xedc16f80410232 0xf4068400f800a 0x40e686290092 0x24c40504013800a))))) (q (q (q (q (w 0x574049807d019a 0x21040234035800a 0x1cc500820d0106 0xfd41bc83eb022e) (w 0x401884070806 0x140304039826e 0x1024065840e8077 0xd0c130847d0916)) (q (w 0x1214002803b0006 0x35c0398a010316 0x401880390db6 0x1ec075814c8073) (w 0xfd41bc820900e6 0x10e0008031080e 0x10a023c6a100ad 0xd7c04240438072))) (q (q (w 0x3ac30b802f0976 0x1cc50080a1117e 0xe402180d70412 0xbe00280010062) (w 0xbc00280fd0805 0x114c23b84548073 0xe5c244848b0812 0xedc0a182df081e)) (q (w 0x401880050082 0xe4017803b0006 0x82c08480228073 0x27c03983828047) (w 0x1c214812f043e 0x11c01180a10552 0xd401781130072 0x8e0008031000a)))) (q (q (q (w 0xac24b80250be9 0xe5c29340258176 0xae00280cb0082 0x1352017c00501ea) (w 0x12143c0802b0686 0x941f586db0006 0x24c017800f099a 0x3e01180010062)) (q (w 0x1d6c025808f0135 0x57447180cd0eaa 0xd4a017c005009e 0x141e0806702aa) (w 0x17e40c7850a8073 0x12141dc81bb09ca 0x133401283eb07fe 0xc4011800f005e))) (q (q (w 0xa1c04e403b8002 0x3c01780bb092e 0x10e00080310046 0x87c27e8055025d) (w 0x824039807b0142 0x11e0008031000a 0x57c06380550245 0x4ac224844502aa)) (q (w 0xc3c03183ed043e 0xdcc2008027061a 0x1154229871f12b6 0x162400a80430006) (w 0xbc01c803b008e 0x3c00280010062 0x104c00040038046 0xed4129400f800a))))))))) (q (q (q (q (q (w 0x21044c5830707fa 0x22fa011c0050082 0x35c3b5807302ce 0x4d40008031020e) (w 0xc0114027801e 0x10416f898a8047 0xaa011c0050046 0x8e0018023082a)) (q (w 0x14c171820b01ed 0x8c00080310d42 0x1f44a380a0805f 0x35c2034039800a) (w 0x28405883790156 0xe402e8947032a 0xbc20a80010062 0xbe01180050006))) (q (q (w 0x3140bc85fb0669 0x1d4096809f0182 0x82c03f814100ee 0x144a380a100fa) (w 0xbc00081130062 0x17e2011c0030046 0x51c085818f0df6 0xc26680250de2)) (q (w 0x2e2012c00f0046 0x1cc10f83a9029e 0x56424080210e82 0xac29283fb07f2) (w 0x1402083b705be 0x294089800f026a 0x401880250002 0xda007c0230006)))) (q (q (q (w 0xee427287190216 0xc01184cd07d6 0x1ec0194025801e 0x3cc1ac402f80e6) (w 0x12744468487009a 0xce00081130346 0x1b14365837f0831 0xde34686ab0d9e)) (q (w 0x7e42b086dd0aed 0xdc285827f0dd6 0x105402a814b09ca 0x284170816b0066) (w 0x401880051432 0x8c012800f002a 0xc5400c40338006 0xbc00040199026))) (q (q (w 0x6422a402f800a 0x1624203815308a6 0x16c038826a8033 0x1cc03d821f0282) (w 0xc400280330032 0x3c0118003002a 0xe00080250226 0x241d482530d69)) (q (w 0xcd43a080731176 0xf3c28a81270876 0x2dc151806d001a 0xc400281370822) (w 0x27c2004c0030002 0x4018845d040e 0xc00b80090142 0x4c266400f800a))))) (q (q (q (q (w 0x2405081cd07d6 0x3c0028003002e 0xfac01384028013 0x1054008800b08de) (w 0xac1e8803d0572 0x5c00084110546 0x2e00280030012 0x256410382050031)) (q (w 0x28438080450542 0x401881930016 0x140018017002a 0x77c32340038012) (w 0x1418b82d70082 0x7a004c003026a 0x3240608743077e 0x290445a82fb0202))) (q (q (w 0x284003819f040e 0xd400180050552 0x29a2003c0010062 0x82c394867500ee) (w 0x24003c007023e 0x17a005c0010062 0x67c043812f01c6 0x3e05680050142)) (q (w 0x23f2008c08b0001 0x24007820901ae 0xc00080310016 0x4d400d83168013) (w 0x1c018400b800a 0x5cc49d40078002 0x45400284a905ba 0x4cc0aa80110c76)))) (q (q (q (w 0x3740058007001e 0x401880050012 0x1a406740078006 0x1400b80290326) (w 0x14006813a8013 0x1c01680090006 0x1e00080030062 0x1404c81510829)) (q (w 0x97c45b87368017 0xb0c05e8129044e 0x38c08180ff03e2 0x161c44a81a903ea) (w 0x418b80a3082a 0x38c094400d800a 0x2640ea892d06e2 0x741b0400f800a))) (q (q (w 0x40c07f80fb03e2 0xaa4010813d01c6 0x4050819f001e 0x4600680ad000a) (w 0x2b4005802f012d 0xc003800d0022 0x22005c0010062 0x2840cf80ad001e)) (q (w 0x140058017007e 0x1c00180010062 0x37452480de800f 0xc400280070226) (w 0x30002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h31 h32 h44 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2076050 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1200 32),(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z3984⟩,⟨Z401,(R u32 Z1395 32),Z2733,(R Z4106 u103 103)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1736 98),Z3015,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u82 Z1009 82),(R u48 Z2020 48),Z3794,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1247,(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨Z488,Z1430,(R u126 Z2793 126),(R Z4126 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u126 Z3223 126),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1052,Z2080,Z3900,Z1052⟩⟩,⟨⟨(R u1 Z207 1),Z1286,(R Z2643 u119 119),Z4034⟩,⟨(R Z612 u75 75),Z1490,(R (R Z2909 u119 119) u128 128),Z4154⟩,⟨Z922,Z1855,Z3428,Z922⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3922,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),Z2680,Z4057⟩,⟨Z652,(R u126 Z1546 126),(R (R Z2961 u123 123) u125 125),Z652⟩,⟨Z963,(R u98 Z1944 98),Z3613,Z963⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2294,Z3943,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2488,(R Z3994 u103 103)⟩,⟨(R u1 Z417 1),Z1403,(R (R Z2752 u119 119) u125 125),(R Z4110 u103 103)⟩,⟨(R u48 Z792 48),(R u98 Z1742 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u48 Z792 48)⟩,⟨Z1021,(R u48 Z2029 48),Z3813,Z1021⟩⟩,⟨⟨Z172,Z1262,(R u98 (R u82 Z2586 82) 98),Z4018⟩,⟨Z501,(R Z1442 u96 96),Z2802,(R Z4130 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1064,(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3907 u107 107),Z1064⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2647,(R Z4040 u109 109)⟩,⟨(R Z616 u75 75),(R (R Z1499 u95 95) u125 125),Z2920,Z4159⟩,⟨Z936,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3491,Z936⟩,⟨(R u82 Z1114 82),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R Z3928 u103 103),(R u82 Z1114 82)⟩⟩,⟨⟨Z319,Z1343,Z2691,Z4061⟩,⟨Z671,(R u32 Z1620 32),Z2969,Z671⟩,⟨Z970,Z1959,Z3637,Z970⟩,⟨Z1167,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3949 u103 103),Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1227,Z2513,(R Z3998 u109 109)⟩,⟨(R u1 Z424 1),(R u32 Z1411 32),(R Z2778 u62 62),(R Z4116 u107 107)⟩,⟨(R u48 (R u32 Z797 32) 48),Z1752,Z3112,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1032,(R (R Z2058 u103 103) u112 112),Z3848,Z1032⟩⟩,⟨⟨Z176,Z1268,Z2598,(R Z4024 u109 109)⟩,⟨Z520,Z1455,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4144⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z3319,(R u82 Z903 82)⟩,⟨Z1072,(R u34 Z2134 34),Z3912,Z1072⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),Z2656,Z4045⟩,⟨Z628,(R u32 Z1503 32),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4165⟩,⟨Z948,(R u34 Z1916 34),Z3498,Z948⟩,⟨Z1126,Z2269,Z3933,Z1126⟩⟩,⟨⟨Z332,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2697,(R Z4081 u107 107)⟩,⟨Z706,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2994,Z706⟩,⟨(R u18 Z983 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3644,(R u18 Z983 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2333 48),Z3955,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R Z2539 u97 97),Z4008⟩,⟨(R u65 Z450 65),Z1423,Z2783,(R Z4120 u107 107)⟩,⟨Z814,Z1769,(R (R Z3122 u123 123) u128 128),Z814⟩,⟨Z1043,Z2067,Z3868,Z1043⟩⟩,⟨⟨(R Z191 u66 66),Z1280,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4029⟩,⟨Z532,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2898,Z4148⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z3328,(R u82 Z912 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3916,(R u18 Z1081 18)⟩⟩,⟨⟨Z281,(R u82 Z1325 82),Z2671,Z4051⟩,⟨(R u79 Z645 79),Z1534,Z2948,(R u79 Z645 79)⟩,⟨Z952,(R u98 Z1936 98),Z3553,Z952⟩,⟨Z1135,(R (R Z2274 u107 107) u112 112),Z3937,Z1135⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4097⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u126 Z3003 126),Z721⟩,⟨(R u82 Z999 82),Z2011,Z3765,(R u82 Z999 82)⟩,⟨Z1189,(R u126 Z2374 126),Z3959,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1202 32),(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z3985⟩,⟨Z403,(R u32 Z1399 32),(R (R Z2747 u119 119) u125 125),(R Z4107 u103 103)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1737 98),Z3071,(R u111 (R u79 Z765 79) 111)⟩,⟨(R u82 Z1010 82),(R u48 Z2025 48),Z3799,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R u34 (R u18 Z2561 18) 34),Z4013⟩,⟨Z491,Z1436,(R u126 Z2794 126),(R Z4127 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1053,Z2086,Z3901,Z1053⟩⟩,⟨⟨(R u1 Z211 1),Z1287,(R Z2644 u123 123),Z4036⟩,⟨(R Z613 u75 75),(R (R Z1495 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),Z4155⟩,⟨Z924,Z1866,Z3445,Z924⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3923,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R u82 Z1334 82),Z2681,Z4058⟩,⟨(R u79 Z656 79),(R Z1547 u96 96),(R (R Z2964 u123 123) u125 125),(R u79 Z656 79)⟩,⟨Z964,(R u98 Z1948 98),Z3632,Z964⟩,⟨Z1156,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3944,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,Z2499,(R Z3995 u107 107)⟩,⟨(R u1 Z420 1),Z1404,Z2753,(R Z4111 u103 103)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R (R Z3094 u44 44) u59 59) u64 64) u188 188),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1023,(R u48 Z2031 48),Z3817,Z1023⟩⟩,⟨⟨Z173,Z1264,(R u98 (R u82 Z2587 82) 98),Z4020⟩,⟨(R Z510 u66 66),(R Z1446 u96 96),Z2859,(R Z4131 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R (R u126 Z3229 126) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1065,Z2117,(R Z3908 u109 109),Z1065⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2652,Z4042⟩,⟨Z617,Z1500,Z2922,Z4160⟩,⟨Z938,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3493,Z938⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R Z3929 u107 107),(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1344,Z2692,Z4062⟩,⟨Z701,(R u32 Z1623 32),(R Z2990 u62 62),Z701⟩,⟨(R u18 Z971 18),Z1962,Z3639,(R u18 Z971 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,(R Z3950 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1229 u96 96),Z2525,Z4005⟩,⟨(R u65 Z437 65),(R u32 Z1412 32),(R Z2779 u62 62),(R Z4117 u107 107)⟩,⟨(R u79 Z804 79),Z1754,(R (R Z3118 u123 123) u128 128),(R u79 Z804 79)⟩,⟨Z1037,(R (R Z2059 u103 103) u112 112),Z3849,Z1037⟩⟩,⟨⟨Z184,Z1273,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4026⟩,⟨Z521,Z1464,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4145⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z3321,(R u82 Z906 82)⟩,⟨Z1074,(R u98 Z2145 98),Z3913,Z1074⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),Z2664,Z4046⟩,⟨Z637,(R Z1525 u62 62),(R (R (R Z2938 u59 59) u61 61) u185 185),Z637⟩,⟨Z949,(R u34 Z1917 34),Z3506,Z949⟩,⟨Z1129,(R (R Z2270 u107 107) u112 112),Z3934,Z1129⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2699,(R Z4083 u109 109)⟩,⟨Z718,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2995,Z718⟩,⟨(R u18 Z985 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3704,(R u18 Z985 18)⟩,⟨Z1182,(R u48 Z2342 48),Z3956,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,Z2541,Z4009⟩,⟨(R u65 Z452 65),Z1424,(R u126 Z2787 126),(R Z4121 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,(R Z3123 u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1044,Z2070,Z3895,Z1044⟩⟩,⟨⟨Z194,Z1282,Z2624,Z4030⟩,⟨(R Z533 u15 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2904,Z4149⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z3422,(R u82 Z914 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3918,(R u18 Z1083 18)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),Z2673,(R Z4053 u103 103)⟩,⟨(R u79 Z646 79),(R u126 Z1535 126),Z2958,(R u79 Z646 79)⟩,⟨Z960,(R u98 Z1937 98),Z3586,Z960⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2281,Z3938,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z391,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4099⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u126 Z3004 126),Z722⟩,⟨(R u82 Z1000 82),(R u48 Z2013 48),Z3771,(R u82 Z1000 82)⟩,⟨(R u32 Z1190 32),(R u126 Z2375 126),Z3981,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3986⟩,⟨Z404,(R u32 Z1400 32),(R (R Z2748 u119 119) u125 125),(R Z4108 u103 103)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u98 Z1739 98),Z3086,(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨(R u82 Z1011 82),(R u48 Z2026 48),Z3800,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R u98 (R u82 Z2577 82) 98),Z4014⟩,⟨Z497,Z1440,Z2795,(R Z4128 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1058,Z2100,Z3902,Z1058⟩⟩,⟨⟨(R u1 Z212 1),Z1288,(R (R Z2645 u119 119) u123 123),(R Z4038 u103 103)⟩,⟨(R Z614 u75 75),(R (R Z1496 u95 95) u125 125),(R Z2911 u128 128),Z4156⟩,⟨Z934,Z1867,Z3488,Z934⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3924,(R u82 Z1109 82)⟩⟩,⟨⟨Z310,Z1337,Z2682,Z4059⟩,⟨(R u79 Z658 79),(R u32 Z1617 32),Z2965,(R u79 Z658 79)⟩,⟨Z966,(R u98 Z1949 98),Z3633,Z966⟩,⟨Z1158,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3945,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,Z2511,(R Z3996 u107 107)⟩,⟨(R u1 Z421 1),(R u32 Z1406 32),Z2756,(R Z4112 u103 103)⟩,⟨(R u48 Z795 48),Z1746,(R (R (R (R Z3096 u44 44) u59 59) u64 64) u188 188),(R u48 Z795 48)⟩,⟨Z1025,Z2053,Z3823,Z1025⟩⟩,⟨⟨Z174,Z1265,Z2594,(R Z4022 u103 103)⟩,⟨Z515,Z1447,Z2878,Z4141⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3317,(R u82 Z901 82)⟩,⟨Z1069,(R u34 Z2122 34),Z3910,Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),Z2653,Z4043⟩,⟨Z618,(R u32 Z1501 32),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4162⟩,⟨Z940,Z1905,Z3495,Z940⟩,⟨(R u82 Z1120 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3930 u109 109),(R u82 Z1120 82)⟩⟩,⟨⟨Z329,Z1355,Z2693,Z4063⟩,⟨Z703,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2991 u62 62),Z703⟩,⟨(R u18 Z972 18),Z1965,Z3641,(R u18 Z972 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2330 48),(R Z3951 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1230 u96 96),(R Z2537 u97 97),Z4006⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),(R u126 Z2781 126),(R Z4118 u107 107)⟩,⟨(R u79 Z805 79),Z1763,(R (R Z3119 u123 123) u128 128),(R u79 Z805 79)⟩,⟨Z1038,Z2064,Z3854,Z1038⟩⟩,⟨⟨Z185,Z1274,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4027⟩,⟨Z522,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4146⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z3325,(R u82 Z907 82)⟩,⟨Z1076,(R u98 Z2148 98),Z3914,Z1076⟩⟩,⟨⟨Z244,(R u82 Z1322 82),Z2665,Z4047⟩,⟨Z638,Z1532,Z2946,Z638⟩,⟨Z950,(R u34 Z1922 34),Z3517,Z950⟩,⟨Z1130,(R (R Z2271 u107 107) u112 112),Z3935,Z1130⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2700,Z4093⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R u126 Z2997 126),Z719⟩,⟨(R u82 Z997 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3745,(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),(R u48 Z2344 48),Z3957,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1239,(R u34 (R u18 Z2551 18) 34),Z4010⟩,⟨(R Z455 u75 75),Z1428,(R u126 Z2788 126),(R Z4122 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1793 u97 97) u103 103) u107 107),(R u126 Z3220 126),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1046,Z2076,Z3896,Z1046⟩⟩,⟨⟨(R u1 Z205 1),Z1283,(R (R Z2641 u119 119) u123 123),Z4031⟩,⟨(R Z534 u15 15),Z1478,(R (R Z2906 u119 119) u128 128),Z4150⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z3424,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3920,(R u18 Z1087 18)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2678,(R Z4054 u107 107)⟩,⟨(R u79 Z647 79),(R u126 Z1536 126),(R (R Z2959 u123 123) u125 125),(R u79 Z647 79)⟩,⟨Z961,(R u98 Z1942 98),Z3602,Z961⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2283,Z3941,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z398,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z4103 u103 103) u107 107)⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z3007,Z723⟩,⟨(R u82 Z1007 82),(R u48 Z2016 48),Z3773,(R u82 Z1007 82)⟩,⟨(R u32 Z1191 32),(R (R Z2377 u109 109) u112 112),Z3982,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),(R Z3993 u103 103)⟩,⟨Z406,(R u32 Z1401 32),(R (R Z2750 u119 119) u125 125),(R Z4109 u103 103)⟩,⟨Z777,(R u98 Z1740 98),(R (R (R (R Z3092 u44 44) u59 59) u64 64) u188 188),Z777⟩,⟨(R u82 Z1012 82),(R u48 Z2028 48),Z3810,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z139 u75 75),Z1259,(R u98 (R u82 Z2583 82) 98),Z4017⟩,⟨Z498,(R Z1441 u96 96),(R u126 Z2799 126),(R Z4129 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1063,(R (R (R Z2111 u97 97) u107 107) u109 109),(R Z3906 u103 103),Z1063⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),(R (R Z2646 u119 119) u123 123),(R Z4039 u107 107)⟩,⟨(R Z615 u75 75),(R (R Z1497 u95 95) u125 125),Z2912,Z4158⟩,⟨Z935,Z1888,Z3489,Z935⟩,⟨(R u82 Z1113 82),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3926,(R u82 Z1113 82)⟩⟩,⟨⟨Z316,Z1341,Z2690,Z4060⟩,⟨(R Z669 u109 109),(R u32 Z1618 32),Z2968,(R Z669 u109 109)⟩,⟨Z967,(R u98 Z1950 98),Z3635,Z967⟩,⟨Z1161,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3947,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1224,Z2512,(R Z3997 u109 109)⟩,⟨(R u1 Z423 1),(R u32 Z1407 32),Z2757,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u48 (R u32 Z796 32) 48),Z1751,Z3111,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1027,Z2056,Z3847,Z1027⟩⟩,⟨⟨Z175,Z1267,Z2597,(R Z4023 u107 107)⟩,⟨Z516,Z1452,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4143⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z3318,(R u82 Z902 82)⟩,⟨Z1070,(R u34 Z2125 34),Z3911,Z1070⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),Z2655,Z4044⟩,⟨Z624,(R u32 Z1502 32),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4163⟩,⟨Z941,(R u34 Z1911 34),Z3496,Z941⟩,⟨(R u82 Z1121 82),Z2265,Z3932,(R u82 Z1121 82)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2696,(R Z4079 u103 103)⟩,⟨Z704,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u126 Z2992 126),Z704⟩,⟨(R u18 Z981 18),Z1971,Z3642,(R u18 Z981 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2331 48),Z3953,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1234 u96 96),(R Z2538 u97 97),Z4007⟩,⟨(R u65 Z449 65),Z1418,Z2782,(R Z4119 u107 107)⟩,⟨(R u79 Z808 79),Z1764,(R (R Z3120 u123 123) u128 128),(R u79 Z808 79)⟩,⟨Z1039,Z2065,Z3866,Z1039⟩⟩,⟨⟨(R Z190 u66 66),Z1277,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4028⟩,⟨Z528,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2897,Z4147⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z3327,(R u82 Z910 82)⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3915,(R u18 Z1077 18)⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2670,Z4048⟩,⟨(R Z639 u15 15),(R u126 Z1533 126),Z2947,(R Z639 u15 15)⟩,⟨Z951,(R u98 Z1932 98),Z3524,Z951⟩,⟨Z1132,(R (R Z2272 u107 107) u112 112),Z3936,Z1132⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1389 u95 95) u123 123),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4095⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R u126 Z2998 126),Z720⟩,⟨(R u82 Z998 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3756,(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),(R Z2354 u62 62),Z3958,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1242,(R u34 (R u18 Z2557 18) 34),Z4011⟩,⟨Z486,Z1429,Z2789,(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u126 Z3221 126),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1051,Z2077,Z3899,Z1051⟩⟩,⟨⟨(R u1 Z206 1),Z1285,(R (R Z2642 u119 119) u123 123),Z4032⟩,⟨Z565,Z1481,(R (R Z2907 u119 119) u128 128),Z4153⟩,⟨Z917,Z1854,Z3427,Z917⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3921,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),Z2679,(R Z4055 u109 109)⟩,⟨Z650,(R u126 Z1545 126),(R (R Z2960 u123 123) u125 125),Z650⟩,⟨Z962,(R u98 Z1943 98),Z3604,Z962⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2285,Z3942,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z400,Z1394,Z2732,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1735 98),(R u126 Z3010 126),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z1008 82),(R u48 Z2019 48),Z3774,(R u82 Z1008 82)⟩,⟨(R u32 Z1197 32),(R u48 Z2450 48),Z3983,(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
