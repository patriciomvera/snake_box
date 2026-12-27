import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858445107246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338427527) (lf 58829979607051) (lf 8855504637150434525356)) (node (node (lf 17043571204103) (lf 16242032754) (lf 17043571204103) (lf 17043571204103)) (lf 25841342136334) (lf 102157552558725185994768402) (lf 1933532)) (node (lf 47830836371475) (lf 6863008549520194945170) (lf 1117012018828214424) (lf 3162467)) (node (lf 88521223397517) (lf 35738222026805) (lf 57181517660198) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 12214640694) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 927837190347636870) (lf 131956025983066) (lf 927837190347636870) (lf 927837190347636870)) (lf 62125695688721) (lf 6241820693) (lf 3244315)) (node (lf 963853893275631750) (lf 134152566751380) (lf 14698569883) (lf 3187075)) (node (lf 17044175241230) (lf 1581216) (lf 66527500755017) (lf 12482723870))) (node (node (node (lf 110511187435657) (lf 128655343566906) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 14027448523) (lf 133605831098546)) (node (node (lf 5570207763) (lf 16242221170) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 48384350765078) (lf 3277107)) (node (lf 972865490711117960) (lf 35737953558581) (lf 14832738461) (lf 15369109520)) (node (lf 1466531) (lf 56630687899719) (lf 9150666052579048063176) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 1687619) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 132505178595529) (lf 2039929)) (node (lf 86321931657363) (lf 63225878470707) (lf 66526426882073) (lf 3342663)) (node (lf 85232590957988797898440714) (lf 33539064487979) (lf 133606435250403) (lf 117657945423896)) (node (lf 56628540153895) (lf 7047028807) (lf 129758144315562) (lf 15435874339)))) (node (node (node (node (lf 1204363) (lf 126455514972206) (lf 1204363) (lf 1204363)) (lf 8486322021408760414342) (lf 113813212455051) (lf 62129454063665)) (node (node (lf 9961376916589078724614) (lf 14362124374) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 96218744414351) (lf 133605361361107) (lf 3195139)) (node (lf 47832447049751) (lf 8929061901273685835922) (lf 51133398212635) (lf 3309929)) (node (lf 121506572230797) (lf 35738221977629) (lf 128108608643239) (lf 119857237147676))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 32438747504683) (lf 5436448781) (lf 63779392733266)) (node (node (lf 79724190736521) (lf 1876064) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446929) (lf 14832836821) (lf 3195173)) (node (lf 396347555212083208) (lf 31339772698647) (lf 53332555817045) (lf 9663922192)) (node (lf 106113677861009) (lf 614467) (lf 108807456308923179341512744) (lf 14362001438))) (node (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 13893197967) (lf 13724904574675183108148)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 119311441748119) (lf 3309881)) (node (lf 32437673631771) (lf 66524816023607) (lf 1761487) (lf 133050571571216)) (node (lf 1417379) (lf 127007486189767) (lf 1925227) (lf 12885426211))) (node (node (node (lf 13624500363) (lf 15704342595) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 132505178546321) (lf 66528238829624)) (node (lf 117110136316053) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3293515)) (node (lf 102814874558603) (lf 270248416591036442) (lf 827491) (lf 15369175064)) (node (lf 56628540137479) (lf 5973286921) (lf 13429720636300764741676) (lf 16107044899)))) (node (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 129207314800843) (lf 62129386946608)) (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 96218677297294) (lf 1089988771796639890) (lf 3326211)) (node (lf 100615582834835) (lf 7852171315) (lf 50583642390554) (lf 3309933)) (node (lf 990879889489084564) (lf 1581121) (lf 127558852821158) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 12482797626) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 15906480331) (lf 134706483716307)) (node (node (lf 114910844690577) (lf 16241279072) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783081) (lf 14832803989) (lf 3326245)) (node (lf 119307280507017) (lf 30790016876566) (lf 53332555702301) (lf 102264245534736)) (node (lf 105563922038928) (lf 1679561) (lf 132506789404873) (lf 1875998))) (node (node (node (lf 5033287691) (lf 12885688384) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 62128917192781) (lf 136905641320629)) (node (node (lf 12013707411) (lf 133056611369066) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320592) (lf 14430134423) (lf 3350935)) (node (lf 50031738724379) (lf 66524816023605) (lf 6510313560) (lf 10200834072)) (node (lf 1876137) (lf 127007486173319) (lf 59380809154602) (lf 1687715))) (node (node (node (lf 112709673787531) (lf 14362984534) (lf 112709673787531) (lf 112709673787531)) (lf 26941189349415) (lf 1728595) (lf 16712106216)) (node (lf 17044108140563) (lf 133602945179827) (lf 119311441764505) (lf 3244369)) (node (lf 120409073868939) (lf 32438948806682) (lf 1876195) (lf 133051108442136)) (node (lf 100617059377319) (lf 14564335817) (lf 132507057873069) (lf 16643981347)))) (node (node (node (node (lf 4764852231) (lf 13825916982) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 1053955576194228362) (lf 132506990739664)) (node (node (lf 113811198697607) (lf 14630559834) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622121) (lf 6241853525) (lf 3326223)) (node (lf 118209782161559) (lf 7852236853) (lf 14832853147) (lf 3277173)) (node (lf 17044242358287) (lf 4362567728) (lf 1908841) (lf 286750))) (node (node (node (lf 84122371432583) (lf 12483035194) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 15906611405) (lf 134156727894226)) (node (node (lf 7674638256168252850316) (lf 15705350250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 48934106587159) (lf 3326247)) (node (lf 7969714099905612644488) (lf 12282380454) (lf 14832853197) (lf 117657408552976)) (node (lf 417827) (lf 1876173) (lf 136905372803273) (lf 16241279006))) (node (node (node (lf 10403029131) (lf 128655746220096) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 62128917192721) (lf 16712114357)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 32439284441139) (lf 53332287348821) (lf 3293509)) (node (lf 50029859659787) (lf 94298575369917379513745432) (lf 63229100089443) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 1035945575462789254) (lf 130307900137643) (lf 14631067738))) (node (node (node (lf 918828891648401546) (lf 1876174) (lf 918828891648401546) (lf 918828891648401546)) (lf 216198623455920142) (lf 63228026216531) (lf 16443613405)) (node (lf 47830836387863) (lf 102816619585683) (lf 136903762026649) (lf 3211609)) (node (lf 51131384569883) (lf 12550815898) (lf 1892455) (lf 10940022812)) (node (lf 127005875314855) (lf 15638012041) (lf 16175177933) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 11677728814) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 12175256454401242972170) (lf 1974385)) (node (node (lf 25840603766799) (lf 16644685944) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 102158438002440724053245970) (lf 16376496348)) (node (lf 47832446984211) (lf 8929061901273753084066) (lf 1794139) (lf 3309923)) (node (lf 121506840682651) (lf 35738222026797) (lf 57181517430822) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 15369420854) (lf 10134560903) (lf 10134560903)) (lf 15637749897) (lf 7315497035) (lf 1990771)) (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 14564368595) (lf 3277083)) (node (lf 963870385950048390) (lf 1499191) (lf 14698504347) (lf 3219847)) (node (lf 88521223381137) (lf 12953452704) (lf 66527500754985) (lf 12885426206))) (node (node (node (lf 110512261177481) (lf 131953878499386) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 14027448519) (lf 2007157)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 48384350666774) (lf 3309875)) (node (lf 1269787) (lf 66524279136309) (lf 995415378645057692) (lf 126453501706256)) (node (lf 1859747) (lf 56630687883271) (lf 8855486620552901755048) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 114912858284177) (lf 66527500640313)) (node (lf 99516339626131) (lf 63225610002451) (lf 66526963769429) (lf 3162443)) (node (lf 85232590957989897410068490) (lf 33539064487963) (lf 1053968771944571042) (lf 119856968712216)) (node (lf 30239724199943) (lf 5973352521) (lf 129207784521898) (lf 15436374118)))) (node (node (node (node (lf 1335435) (lf 128654538260526) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 129207314784459) (lf 62129655578704)) (node (node (lf 9961448974183116652550) (lf 15369683030) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 96768768688294) (lf 133605092909203) (lf 3227907)) (node (lf 47832446984199) (lf 1482805) (lf 50033349713947) (lf 3342697)) (node (lf 121506840682645) (lf 35738221912093) (lf 128108608413863) (lf 10469769244))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 58827026571307) (lf 7315628109) (lf 63779392733234)) (node (node (lf 88520417992841) (lf 15435874400) (lf 88520417992841) (lf 88520417992841)) (lf 106114751783085) (lf 16443449557) (lf 3227941)) (node (lf 88520954929301) (lf 30239992635415) (lf 53332555817037) (lf 9663963152)) (node (lf 88521156264080) (lf 680003) (lf 108807751456828358694338600) (lf 14630469662))) (node (node (node (lf 1138699) (lf 13825998912) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 13893165199) (lf 13724918087123332661300)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 14564384967) (lf 3178813)) (node (lf 50029859676187) (lf 66524279136297) (lf 14631485646) (lf 136349106503696)) (node (lf 1482915) (lf 113812943986823) (lf 59930565173323) (lf 12886237248))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 1080978823360118984) (lf 66527433523256)) (node (lf 954862087250813074) (lf 92487031319405306755432466) (lf 66526963769369) (lf 3342667)) (node (lf 120407060603019) (lf 32989308665898) (lf 860261) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 13429734148748914294828) (lf 16107462768)))) (node (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 113809185431687) (lf 133055269191766) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 5973385299) (lf 3350935)) (node (lf 118207768879251) (lf 4094107701) (lf 50033282596890) (lf 3342701)) (node (lf 990879889489084556) (lf 35738222010417) (lf 1044962122311188646) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 13825949754) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 13758980237) (lf 134706483716275)) (node (node (lf 6493974569610265067656) (lf 16643981408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 16443416725) (lf 3162407)) (node (lf 119307817394325) (lf 30239925518358) (lf 12839352759550854397980) (lf 105562780467216)) (node (lf 1335331) (lf 1745097) (lf 132506789404841) (lf 15435874334))) (node (node (node (lf 2885902347) (lf 12885729344) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 53331750395921) (lf 16443662549)) (node (node (lf 14161191059) (lf 136355146301546) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497287824) (lf 14430036119) (lf 3178821)) (node (lf 32437673615379) (lf 35737953443865) (lf 6510313552) (lf 10939990040)) (node (lf 1482925) (lf 127008023044231) (lf 58830449360938) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 14631419994) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349391) (lf 50033618231379) (lf 16712106200)) (node (lf 30238247673875) (lf 102816485367955) (lf 136903762043081) (lf 3162451)) (node (lf 981870491076804746) (lf 102816351084699) (lf 1908965) (lf 136349643374616)) (node (lf 96218610196615) (lf 15638077641) (lf 15906726093) (lf 16644333688)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 927820697673220230) (lf 15369715802) (lf 927820697673220230) (lf 927820697673220230)) (lf 62125695688745) (lf 7852466261) (lf 3162391)) (node (lf 118209782145171) (lf 12148170901) (lf 121510733439131) (lf 3309941)) (node (lf 2080587798) (lf 4362534960) (lf 66528037642343) (lf 1335326))) (node (node (node (lf 92919001325703) (lf 12483076154) (lf 92919001325703) (lf 92919001325703)) (lf 102816082665643) (lf 14832738445) (lf 134156727894194)) (node (node (lf 7674638256168252850312) (lf 16107044965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 48934106488855) (lf 3162411)) (node (lf 972865490711134356) (lf 12282380438) (lf 121510733389981) (lf 119856431841296)) (node (lf 811043) (lf 1876181) (lf 136905372803241) (lf 16643981342))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 12396716465226405969936) (lf 136905641074869)) (node (lf 12013756563) (lf 63225610018867) (lf 53332287348809) (lf 3342661)) (node (lf 50031738740763) (lf 94300641405253634983526424) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 1368103) (lf 1646665) (lf 129207851638955) (lf 786467))) (node (node (node (lf 918828892453707914) (lf 15436726374) (lf 918828892453707914) (lf 918828892453707914)) (lf 26391433527334) (lf 50033618214931) (lf 16376496348)) (node (lf 47830433718279) (lf 133603213631667) (lf 136903761928345) (lf 3244381)) (node (lf 414364153013288980) (lf 12550750362) (lf 57731273482311) (lf 95667980976156)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 16175177901) (lf 11677491246))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 12175328511995280900106) (lf 62129722695729)) (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510351) (lf 102158438020455122562727954) (lf 3162371)) (node (lf 30238650327047) (lf 8929043885775664726162) (lf 51133398278219) (lf 3342691)) (node (lf 86322065875085) (lf 35738222026781) (lf 56631426072614) (lf 13825703964))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 6241787981) (lf 64329148555315)) (node (node (lf 360314359609671692) (lf 136354072559706) (lf 360314359609671692) (lf 360314359609671692)) (lf 35737416572945) (lf 14832804051) (lf 3326235)) (node (lf 1253401) (lf 31339772796967) (lf 990912328639266970) (lf 83572547584016)) (node (lf 106113677893785) (lf 12953452704) (lf 66528037642313) (lf 548894))) (node (node (node (lf 110512261243017) (lf 133053390143546) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649227) (lf 14027448463) (lf 66528306159701)) (node (node (lf 3422740499) (lf 16644874360) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 47834259308566) (lf 3211577)) (node (lf 17044376608787) (lf 35737953558569) (lf 1794263) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 12027664485213765386246) (lf 9150634525732254580904) (lf 12482723875))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 132505178595473) (lf 66528238960728)) (node (lf 99516339658901) (lf 63225878437907) (lf 53332287332377) (lf 3244363)) (node (lf 102814874558611) (lf 33539064422427) (lf 1089997568963535010) (lf 10201333784)) (node (lf 56628540203047) (lf 7047094345) (lf 1941613) (lf 15704342563)))) (node (node (node (node (lf 1335443) (lf 131953073193006) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 120410282221707) (lf 62129655578672)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 133605361344659) (lf 3260675)) (node (lf 84023517438318590189256710) (lf 3825639475) (lf 50583642456138) (lf 3178861)) (node (lf 720662262378037388) (lf 11658617006051033448476) (lf 127008828350631) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 14027432139) (lf 63779392602162)) (node (node (lf 97317584773263) (lf 15704342624) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526737) (lf 14564368533) (lf 3260709)) (node (lf 119307280507029) (lf 30790016974886) (lf 53332555816989) (lf 95667175669776)) (node (lf 105563922071704) (lf 811075) (lf 108807751488355205353373736) (lf 786462))) (node (node (node (lf 1812062219) (lf 117660629778496) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 936862535504150670) (lf 16712114419)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320616) (lf 14564384919) (lf 3277117)) (node (lf 32437539397651) (lf 66524279136281) (lf 53332555800657) (lf 85772107743256)) (node (lf 1417385) (lf 127008023060679) (lf 59380809351242) (lf 1335363))) (node (node (node (lf 1155085) (lf 16241279043) (lf 1155085) (lf 1155085)) (lf 1062946280693907596) (lf 941365585509941392) (lf 136905641238745)) (node (lf 954862087519248530) (lf 102816619602099) (lf 103972048106303450790821912) (lf 3178833)) (node (lf 120409073885339) (lf 32989308665882) (lf 893029) (lf 128653061865496)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 16175177963) (lf 16241279011)))) (node (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 3825541129) (lf 129207314768011) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622125) (lf 6241820755) (lf 3178761)) (node (lf 100615582834823) (lf 7852204085) (lf 14832853203) (lf 3285391)) (node (lf 990878240020267148) (lf 35738154893360) (lf 127558852591782) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 117660227125306) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831861259) (lf 14832771277) (lf 134706483585203)) (node (node (lf 7674566190327676371080) (lf 15436914790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 1761367) (lf 3211559)) (node (lf 119307280490633) (lf 100617327796375) (lf 14832853205) (lf 9664225296)) (node (lf 319523) (lf 1876169) (lf 136904835915977) (lf 15704342558))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 62128917192777) (lf 16443662517)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3195205)) (node (lf 50029859659795) (lf 66524816023593) (lf 6510280784) (lf 95667712540696)) (node (lf 1876141) (lf 963883583378350214) (lf 130307900334283) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 1687648) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 63227757764691) (lf 16712007896)) (node (lf 17044108140551) (lf 133603213615283) (lf 119311441666201) (lf 3293523)) (node (lf 981886983751221386) (lf 102816283967642) (lf 1941733) (lf 10469228572)) (node (lf 127005338443943) (lf 15638143177) (lf 15906726061) (lf 100067235512366)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 1679437) (lf 132506990543024)) (node (node (lf 927837190414786698) (lf 126458467762266) (lf 927837190414786698) (lf 927837190414786698)) (lf 35737416622097) (lf 5973385237) (lf 3277079)) (node (lf 118209782145159) (lf 16443154611) (lf 121510733373595) (lf 3342709)) (node (lf 2080587790) (lf 12953452704) (lf 62129454243913) (lf 11677319198))) (node (node (node (lf 110511187370119) (lf 15369453626) (lf 110511187370119) (lf 110511187370119)) (lf 96218878664843) (lf 15906480269) (lf 134156727763122)) (node (node (lf 1543675923) (lf 16108003440) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 47834326425623) (lf 3244331)) (node (lf 972861642219094152) (lf 12282282134) (lf 14832853149) (lf 9664462864)) (node (lf 1368227) (lf 125358554317000) (lf 132506789159081) (lf 11677319203))) (node (node (node (lf 13624254603) (lf 133053792796736) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 132505178595533) (lf 16443416757)) (node (lf 14161240211) (lf 63225878454323) (lf 66526963769431) (lf 3162439)) (node (lf 50031738707987) (lf 94300641436780481642561560) (lf 106994141352965631956762658) (lf 10201096216)) (node (lf 30239724216359) (lf 5436416071) (lf 129758144512202) (lf 1335392))) (node (node (node (lf 1171471) (lf 15705161834) (lf 1171471) (lf 1171471)) (lf 26391433527310) (lf 63227757748243) (lf 1999084)) (node (lf 47832447000599) (lf 133602945163411) (lf 1117012018962530504) (lf 3293533)) (node (lf 414364153013288972) (lf 102816283967642) (lf 57731273482279) (lf 100066027552796)) (node (lf 100617059360903) (lf 1663051) (lf 132507057627309) (lf 13825851438))))) (node (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 129206509478091) (lf 62129722499121)) (node (node (lf 25840603750407) (lf 14362083414) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 133605092925651) (lf 3187075)) (node (lf 47830836371463) (lf 8929061900174174208146) (lf 51133398278171) (lf 3178857)) (node (lf 121506572230805) (lf 33539064438813) (lf 128108608643271) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 7315529805) (lf 64329148424243)) (node (node (lf 360314359609655304) (lf 827488) (lf 360314359609655304) (lf 360314359609655304)) (lf 62126769446953) (lf 16443416787) (lf 3178789)) (node (lf 396347555212083220) (lf 31339772796951) (lf 1810525) (lf 85771570872336)) (node (lf 106113677893777) (lf 581699) (lf 66528037642281) (lf 1687582))) (node (node (node (lf 900803498022609030) (lf 136351925076026) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167055019) (lf 113813078204559) (lf 66528306159669)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 14564384979) (lf 3277113)) (node (lf 17044376608779) (lf 35737953558553) (lf 1794255) (lf 131951059927056)) (node (lf 1384611) (lf 12027736542807803314182) (lf 9150666052578913616040) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 786499) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 132505178579089) (lf 66528238960696)) (node (lf 117108525703317) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3260747)) (node (lf 120407060603027) (lf 32439015923739) (lf 1089999767986790562) (lf 10201374744)) (node (lf 56628003266567) (lf 7047159881) (lf 62129722712109) (lf 15704809578)))) (node (node (node (node (lf 89070240874630) (lf 133052584837166) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 129206375243915) (lf 62129655382064)) (node (node (lf 113809185431691) (lf 128657222615126) (lf 113809185431691) (lf 113809185431691)) (lf 96768768655502) (lf 981902380739747986) (lf 3293443)) (node (lf 84023517546404981246148614) (lf 4094074931) (lf 50583642456090) (lf 3244397)) (node (lf 8117288054694580748428) (lf 11658630518499183001628) (lf 127558852821190) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 14832738507) (lf 63228495937586)) (node (node (lf 97317584773261) (lf 16107044960) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849709) (lf 16443482325) (lf 3309861)) (node (lf 119307817394327) (lf 30790016974870) (lf 53332555767837) (lf 100065222246416)) (node (lf 105563922071696) (lf 11953940565911115726914) (lf 136905372803303) (lf 827422))) (node (node (node (lf 2885804043) (lf 119859653066816) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 1712209) (lf 136905641320661)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 14430134471) (lf 3309885)) (node (lf 32437539397643) (lf 35737953542169) (lf 53332488683600) (lf 10200793112)) (node (lf 1482921) (lf 118210990497927) (lf 59380809351210) (lf 1687587))) (node (node (node (lf 86321394720907) (lf 16643981379) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 1080978823225868432) (lf 136905574121688)) (node (lf 1237015) (lf 100617462112403) (lf 136903762043093) (lf 3211601)) (node (lf 120409073868947) (lf 32989308600346) (lf 958565) (lf 131951596797976)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 132507057873101) (lf 16241680498)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 981897982156300426) (lf 132507057660081)) (node (node (lf 113811198697611) (lf 14630518874) (lf 113811198697611) (lf 113811198697611)) (lf 26941189365777) (lf 7852433491) (lf 3244303)) (node (lf 118207768879239) (lf 4094074901) (lf 14832853195) (lf 3228021)) (node (lf 990879889489035404) (lf 4362567736) (lf 127008761233574) (lf 136349911810076))) (node (node (node (lf 9740205152083657170950) (lf 119859250413626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90067113590792198824411146) (lf 15906513101) (lf 133605898215603)) (node (node (lf 7674638247921714299016) (lf 15704342629) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 48934106587207) (lf 3309863)) (node (lf 720660063086346376) (lf 100617260679318) (lf 121510733455517) (lf 13825605648)) (node (lf 352291) (lf 1745101) (lf 136904835915945) (lf 16107044894))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 53331750363153) (lf 16712114389)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 1777753) (lf 3227973)) (node (lf 32437673615371) (lf 66524816023577) (lf 1859683) (lf 100065759117336)) (node (lf 1876149) (lf 1035941177416278150) (lf 130307900334251) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 1687653) (lf 112710479126669) (lf 112710479126669)) (lf 25841409253391) (lf 63228026200147) (lf 136905574121688)) (node (lf 30238650343447) (lf 133602810945683) (lf 136903762043033) (lf 3342675)) (node (lf 1286173) (lf 12550815914) (lf 2007269) (lf 10469269532)) (node (lf 100616656707719) (lf 14564270217) (lf 130307900154029) (lf 102266258800686)))) (node (node (node (node (lf 4765048839) (lf 12214599734) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 5436448843) (lf 132506722107568)) (node (node (lf 927837190414786694) (lf 128657491050586) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446959) (lf 7852499029) (lf 3293463)) (node (lf 819738705199775878) (lf 16443154581) (lf 14698569931) (lf 3252619)) (node (lf 2080555022) (lf 1581232) (lf 62129454243881) (lf 12214255646))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 8707854109071898132620) (lf 1099011914909499570)) (node (node (lf 1812111379) (lf 16241279077) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 48384350765126) (lf 3162419)) (node (lf 972865490711134344) (lf 100617260679318) (lf 14832803997) (lf 9664503824)) (node (lf 1400995) (lf 1630279) (lf 136904835670185) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 114912858316945) (lf 9150688575524852891828)) (node (lf 14161436819) (lf 32439284424723) (lf 53332287348761) (lf 3211591)) (node (lf 50031738707979) (lf 1531963) (lf 106994141370980030466244642) (lf 13825671192)) (node (lf 56628003282983) (lf 5973286983) (lf 129758144512170) (lf 1335397))) (node (node (node (lf 17043571204107) (lf 16107815024) (lf 17043571204107) (lf 17043571204107)) (lf 26391433494542) (lf 63228026183699) (lf 1999068)) (node (lf 30238650327059) (lf 133603213598867) (lf 977398781112287384) (lf 3318163)) (node (lf 88521223397525) (lf 102816283967642) (lf 57181517660230) (lf 102265050841116)) (node (lf 127005875364007) (lf 58829979623499) (lf 15906480301) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe246dc56d0bd1 0x1cca46ec2a10552 0x237646e872d053e 0x22ca46fc3f10779) (w 0x1daa470c8ab0b36 0x1dba471c59b09d6 0x239646b88af09d6 0x211c473c15b0335)) (q (w 0xde2474c8a50f76 0x50c1bc48eb81aa 0x23be0ad883891db 0x1992478c4f50779) (w 0x11643a148f38b36 0x116439448f59192 0x1bfc35748f78f6e 0x23e61d781c50db2))) (q (q (w 0x106a47dc21d0b8d 0x118c1de48fd8762 0x56c0ce48ff88be 0x240e38f870e9203) (w 0x24160e285e90d56 0xebc2f489030dad 0x240e12382908bd3 0x50c483c22706f5)) (q (w 0x4540fe833c9213 0x243631885dc9217 0xdda487c14306f5 0xa7c1cd491185f6) (w 0x228429687929227 0x245e08488e6922b 0xcea48cc3850f25 0x3bc19d491b8222)))) (q (q (q (w 0x247e22c8554923b 0x1842490c23104f9 0x248e1cd85550cc6 0x24960e082ff001d) (w 0xba435387210d7d 0xd2419642e9838a 0xfbc2c585c48d7f 0xa6c2d3860c924f)) (q (w 0xa3403185e08b4f 0x8fc15785f11253 0x24b6476819c9257 0x19f2497c0f7033d) (w 0x17b430c493184ca 0x24d60ff85909267 0x18f249bc4f70ce9 0x17b42ee49398c9a))) (q (q (w 0x24f63ea800e9277 0x20dc0b3816b001d 0x1f64007493f8f8e 0x5b40b281690fb3) (w 0x1f2c007493f927e 0x1f763ee800e8f97 0x23c23e3c7c7001d 0x15dc33e44f189e2)) (q (w 0x15dc33d48f18aea 0x35409149418aea 0x1f0e3e1800e9287 0x22524a2c2ab0745) (w 0x251e426881b0692 0xef24a4c1ff067d 0x13743dd494b8a72 0x1374416494d8f5a))))) (q (q (q (q (w 0x19ca4a7c81f1036 0xd24459495189ee 0x1aa24a9c81f10a2 0x25560e286c50e46) (w 0x1f5644587d503b1 0x1ac24abc6d3075d 0xa42349c1c50d26 0x193433946b180be)) (q (w 0x256e0b8837a92b3 0x25761cf826106ed 0x257e1bc806506ed 0xe7a4b0c2470bc1) (w 0x193431d49638572 0x259e2b085de92cb 0x19ba4b4c4790a1d 0x11e43d5496b8c9a))) (q (q (w 0x7d42d9859492db 0x25c60ff829092df 0x232c4b9c4791139 0x25d612282909197) (w 0x230c4aac95506b5 0x914358837a92ef 0x25e63df800e8d63 0x33c258818701d9)) (q (w 0x1f463e8800e92f7 0x1ee44bec5590f69 0x26062ac88ac92ff 0x225a4c1c31b01d9) (w 0x18e24c2c78b0296 0xa324c3c5710aee 0x81a4c4c097048a 0x87430f4207837a)))) (q (q (q (w 0x186c1f985c49317 0x15dc338498d8c3a 0xbe419d498f8ae6 0xfd430f49918222) (w 0x1374408499387e2 0xedc23749958ffe 0xde441c49978766 0x266e14e839a9333)) (q (w 0x2ca4cec16d0355 0x1a124cfc05b00c2 0x435389a18e42 0x8ac11989a3838a) (w 0x8ce2cc86668457 0x3b24d2c4eb0cd1 0xfdc02449a7895a 0x26ae16b83369353))) (q (q (w 0x1a1634386850001 0x1dca343c26104a1 0x20424d6c3470692 0x1fe24d7c8470462) (w 0xef24d8c7f50692 0xd344d249b388c2 0x70c2b88564936b 0x19403385e28acb)) (q (w 0x18403185e2936f 0x26ee1a4839a9373 0x18aa4dec5ed0bbd 0x190c33d49bf8c86) (w 0x270e11382909383 0x19fa4e2c4af0a85 0x17b433d49c78c86 0x272e1a487a29393)))))) (q (q (q (q (q (w 0x252a4e6c2e10c5d 0x1c84353494b8a6a 0x19fa4e7c1c50de6 0x20c39e49d1863a) (w 0x149c4e349d38f5a 0x275e10c828c93ab 0x19f24ecc2e106d9 0x129c24849db8c86)) (q (w 0x277e30b860093bb 0x18624f0c5e50d01 0x12bc34049e38b62 0x1bce39086f293cb) (w 0x1c8437149e78da6 0x27a632b867e8dc7 0x27ae406829d0e8d 0x27aa4f6c26f053e))) (q (q (w 0xb5c19d49eb91ba 0x27c61a6885e93df 0xb524f9c4a90779 0x8842e249f583a6) (w 0xef22e2c6190c3a 0x20ba4fbc4ab07ee 0x12941de49f98462 0xb4c0e682d093f7)) (q (w 0xb4e2cc867485a3 0x18324fec2490521 0x1d4c007457d8afa 0x44d086d28ea7) (w 0xb7c4d146d3875e 0x71c00749a185b2 0x27fe2ab863a838f 0xdfa500c2fb067d)))) (q (q (q (w 0x12ac33d4a0385f6 0x281e0f2888c940b 0xef22b1c5710ac5 0xde2021c1d10086) (w 0x12bc31c4a0985f6 0x16fc279866e9417 0x1fd4041872e941b 0x10d421d80b6941f)) (q (w 0x284e07c819a9423 0xcea50ac2fb0c81 0xfac2ca4a1785de 0x18d432f4a1987e6) (w 0x16bc30f4a1b863a 0x287e0d283a0943b 0x1b4a510c15b0a21 0x187a511c47b08e6))) (q (q (w 0x19ac1498a258b32 0xdda513c3570736 0x5240cd4a29863a 0x166c275866a9457) (w 0x275e4eb8290945b 0x101434886d10dd5 0x17cc2ee4a2f8002 0x182a519c4071463)) (q (w 0x1fda51ac59d08aa 0x14b42a84a3786f2 0x28ee084819a9473 0x164251ec24b1405) (w 0x18e251fc1f90b66 0x81a520c5610ca6 0x12a433f4a438432 0xcf2522c64f0ce6))))) (q (q (q (q (w 0x149c33f4a4783ee 0x194c525c5511493 0x29362a48803132a 0x4da36dc6db075d) (w 0x29343fe4a4f8072 0x184c3374a45948a 0x294608484c2949b 0xe7a529c24b1249)) (q (w 0xf642264a55858a 0x294c1264a578a92 0xbc1034a5980c2 0xdc252dc3390676) (w 0x17cc1de4a5d82b6 0x29164038a4514bf 0xcea530c59b0afd 0x16dc33a4a6381b2))) (q (q (w 0x16dc0fc859094cb 0x1944178863a94cf 0x1b5e36b83ae94d3 0x163c2c8803307a9) (w 0x29b61e8859694d7 0x23ee2c788fb0b2d 0x18e2537c5af0cdd 0x193433d4a718c9a)) (q (w 0x29d626b855094e7 0x8742e14a778a4e 0x1944178863c94f3 0x29f6326867c94f7) (w 0x1b641d74a7f948a 0x190c2ab86388db3 0x2a062cd88f30afe 0x2702541c5270cf5)))) (q (q (q (w 0x27062a788f30a4e 0x1ff212ec25d0bd1 0x24c52c45e98a92 0x1134396863d1262) (w 0x23cc22784590c86 0x1efc54083bf1382 0x26543fe84070bc2 0x17a4408880d1012)) (q (w 0x201c1de8a7f1006 0x10d434045e9948a 0xef45228a7f0b8a 0xeba2f4c5e9100e) (w 0x42419747bf93ce 0x2024479880c9383 0x14d629a867a93cf 0x177c2ee8069082d))) (q (q (w 0x29fe293855094b3 0x19f2540c5270aa5 0x17a652285e90ca6 0x10bc3404a419482) (w 0x201c52083bd150b 0x17a452285610bba 0x29062d786188bd3 0xce2522c3470735)) (q (w 0x260a543c33b005e 0x70c2b1498381a2 0xc1e0e083068ac7 0x197a102c1bd0409) (w 0x70c2b3465f8aee 0xc160e083048acf 0x942126c1bf0499 0x6fc1274251837e))))))) (q (q (q (q (q (q (w 0x8260de8208849f 0x249a184c1c10611 0x70418149278ae6 0xc060e083008607) (w 0x1702300c5750c01 0x15cc2e145c18ae6 0x171e2b985c68b87 0x27da4f5c39113d5)) (q (w 0x6fc34349f78aee 0x286e2bb8a1a8d0f 0x16a211cc1b70471 0x15bc32445a98ad6) (w 0x10161d484048c93 0x16aa201c3a90805 0x15ac2d645ab8ad6 0x192e2b7864a8b5b))) (q (q (w 0xb9a175c1b905d5 0x6d40f542e78372 0x15b62b685ea83d7 0x1202242c3ab0909) (w 0xeac24144818756 0x8de0db82368907 0x7b20f7c1b503dd 0xe9c1e341ed836a)) (q (w 0xf161d383c4878f 0x156a2aec1bb0ab9 0x6ec2af455b8376 0x17ae2ba89de8abf) (w 0xba24efc115148d 0x1fc44bb42e98372 0x28be1d48a2e92ef 0x288a115c1b70455)))) (q (q (q (w 0x1a3c0004a238756 0x1a4634880008d1f 0x2344c6890001 0x1a34000468b8d16) (w 0x1a3635381c48003 0x712353c6a90389 0x1ab40e246a98d56 0x71635781c48d57)) (q (w 0x1c021d7c6d5075d 0x1c8436e46ad8e42 0x1a6e390869a8d5f 0x1aea359c7210d65) (w 0x1c8c34446bb8e42 0x1a9e39186a68d13 0x1c5a1d7c723075d 0x1c7c34546d58e3e))) (q (q (w 0x1aa638f86a88d17 0x1b9a36bc71f0dad 0x1c5400046dd8e2a 0x1aae38a86aa8003) (w 0x1ba234fc6ff0d3d 0x1bfc37a46e78dfe 0x1bd637f86fc8dd3 0x1b62347c6ff0d1d)) (q (w 0x1b4434c46d98dfe 0x1a9636886a48d33 0x1a4235cc6d10d71 0x6f400746918da2) (w 0x72e0e5800e837b 0x3a0e1c1c3001d 0x6fc00741b38366 0x7060e0800e837f))))) (q (q (q (q (w 0x3a0e4c1c9001d 0x1f7c00746d18f9a 0x1bfe3cd800e8dfb 0x3a380c7e3001d) (w 0x1fac00747158fde 0x1c7e3bc800e8e2f 0x3a390c7f3001d 0x1c0ec400f8fce)) (q (w 0x2e00581d8800f 0x1572006c00d03b1 0xeb42ad41d9875a 0x15761d6855e8ab7) (w 0x156a0ecc56903b1 0x15a42ae455b8ad2 0x157e2b885668abb 0x286a2b3c21d124d))) (q (q (w 0x10dc2f54723894e 0x1de601282068bd7 0x1e6e00580070381 0x23e23e6c4390c39) (w 0x93a3efc5a10b46 0x1940b947e380ca 0x1b0e34786c28fcf 0x282a3f5c14b1475)) (q (w 0x129c32047ef894a 0x40434847f38c76 0x23e2493c19f020e 0x36424745a58b4a) (w 0x286e06f848e9417 0x291e0ec86910e09 0x2a2630e82930735 0x2c006800712f1)))) (q (q (q (w 0x27fe16b89fe9517 0x2a3633885890671 0x1312547c109033d 0x18b2548c3bf01de) (w 0xac0de4a9385ae 0x2a5e16b891c952b 0x18a254cc34d0cd1 0x1b643844a9b8c86)) (q (w 0x2a7e2f68a58953b 0xf1a550c9c70cd1 0x186a551c6910dc2 0x190c3394aa58be2) (w 0x298e06f8a62954f 0x50c554c2d706f1 0x2ab621785dc9557 0x17e4557c5270d01))) (q (q (w 0x2ace2fc86809563 0x19fa545c8071515 0x2ade1de8ab58ca6 0x120a55cc5f90cf9) (w 0x15041de44838f7e 0x2aee34087bf8a7e 0xcf255ec6930e25 0x12a45024abf83f2)) (q (w 0xf342d8858e940b 0x2b0e18e83789583 0x1862562c2c90745 0x186a563c3ef07d6) (w 0x1772564c61d07e6 0xc543244acb8ac2 0x121c31c4acd8cd6 0x2b343324acf8ca6)))))) (q (q (q (q (q (w 0x2b4632a863a959b 0xd540e24ad385e2 0x1066218841895ab 0x1bee36b86fb0a65) (w 0x2b5e2f7840b0bb9 0x97256cc5ed0d01 0x97630586110856 0x10842e64adb8b36)) (q (w 0xfbc2c844218856 0x113c30c4add8b2e 0x17b448689c895bf 0x2b861e783bc921b) (w 0x2b8e1f883f51265 0x2b9632a82f50c75 0x92c573c16906f5 0x2bae302866695d3))) (q (q (w 0xce2576c24306f5 0x3340764aef85f6 0x16aa578c13f0282 0x14dc1de4af38426) (w 0x1af411c45378a76 0xcc10242398d52 0x19ca29dc5910b1e 0x2bd62a886bd89ae)) (q (w 0x2bde23e81010989 0xef257cc5ef0bb9 0x13bc1de4afb8b72 0x13e41de4afd89e6) (w 0x10d446f4aff89f6 0x17d434048df8952 0x136c169825c9603 0x20142a985550932)))) (q (q (q (w 0x162c19e425d8ff6 0x2c0e4f0860a8933 0x19c2582c5ff0d01 0x125436d4b078cb2) (w 0x28c62058a309613 0x1a02585c6590cfd 0x36c1824b0d8be6 0x2c461bb8b0f86f6)) (q (w 0x8de34686bb046d 0x135235dc2f9067d 0x19cc19e84a70b16 0x1352589c1190cea) (w 0xbb41bc4b1588e2 0x2c662dd8674962f 0xb2a58dc03f027d 0x17945574b1d84c2))) (q (q (w 0xef2590c5cd163f 0x162419e4b23960a 0x2c9e2938b00964b 0x1902594c6510ce5) (w 0x252c5394b2b891a 0x2cbe07b819a965b 0x18f2598c4350779 0x19f2599c65105ea)) (q (w 0x17b433e4b358bf6 0xef42fc8a72966f 0x1226244894b1673 0x286e31c8a1b0c75) (w 0x296a59dc0c30d1d 0x6642874b3d85f6 0x2d0611085c2967f 0x2bfa5a1c6430ce1))))) (q (q (q (q (w 0x101c1de4b458bf2 0x2d26132824c968f 0x25e25a5c6570ce5 0x10125a6c093011e) (w 0x192a371c9570dc6 0x2d3e314862f0622 0x19f25a8c6570779 0xb0430e4b538bea)) (q (w 0xef25abc5f116ab 0x19e43374b5993d2 0x2d7626f855096b7 0x249a5afc0d706f1) (w 0x4f25b0c19d028e 0x9e1ec8031004e 0x130425f801d078d 0x2be62038af896c7))) (q (q (w 0x150a5b2c3af0dbd 0xa9c3494b678766 0x7842c04b698546 0x50c0ce41e18b46) (w 0xcba5b6c79d16d7 0xe0c3fb4b6f8c4e 0x2dce18682e896e3 0x26ca5bac42f13e5)) (q (w 0x28141de49b388ba 0x13f2502c5ed15c6 0x1b8a5bbc3b1076e 0x1b041734b7982b2) (w 0x1b062d7867485cf 0x1434287841f16f1 0x154426d84d90aa6 0x11e43fd88050b92)))) (q (q (q (w 0x66400c84c496f3 0x55436d89270d22 0x143428784510802 0x154426d84d90aa6) (w 0x1ef43fd88051016 0x1ffc5bc880d08f2 0x2dee5a8867296f3 0x16bc2dc856515f2)) (q (w 0x201c2a9844f1266 0x154426b89950ffa 0x2dfe36c871a96fb 0x15642868b4f07fe) (w 0x136c26c86c11012 0x154426b84dd132a 0x11e45bc8b7d1016 0x1ffc3fd8805101e))) (q (q (w 0x151c400879d0a92 0x25644ca4b798ffa 0x1ff42a4855109ae 0x29f25bcc80316f2) (w 0x56c51b4b7d8bda 0x80c5364a378286 0x80c1e8859494db 0x1fd417c8a369703)) (q (w 0x674480892f0fee 0x1fde21886808feb 0x64251bc2190b29 0x1fd43aa80e10346) (w 0x2aba3aac07d0f3a 0x15243ff47f58bda 0xfd447d4aaf8ffa 0x1abc5b14b838b1e)))))))) (q (q (q (q (q (q (q (w 0x2db43aa4b8592ae 0x18b23aac07d169a 0x2db65248b4d8c86 0x2e125c3c33b05ae) (w 0x1a425c4c55508aa 0x144c3ce80c302b2 0x1b6c3aa844d07fa 0x1154396801d077e)) (q (w 0x247c26084bf089e 0x20143fa880d0aaa 0x149c3fe87bd0ff6 0x14b43bd85290a56) (w 0x2abc23c880316f2 0x20325c5c801101e 0x2e363fd88051712 0x2a2a5c7c44f0aa9))) (q (q (w 0xef4340865d0bf6 0x201c2d985b11492 0x19745454b918a4e 0x86413483bd1492) (w 0x187c30c85910792 0x2e3c5598b910b1e 0x1ff44038579171a 0x2de4294852b0a4e)) (q (w 0x203c55784791006 0x2e4e5c5855f1002 0x1b6c59084010d21 0x18bc00e83c1018a) (w 0x20242ac84c1097e 0x20145c5880b1726 0x14a429587bd0ff6 0x2abc23c880316f2)))) (q (q (q (w 0x2032590c801101e 0x16645bc85271606 0x2032581c6750b5e 0x200c2e487f504ba) (w 0x15645a7425d96f2 0x2c0c404825d1016 0x265426d86d90e36 0x2c8426b854d09ba)) (q (w 0x14a455784b508f2 0x1fec40288010a56 0x9764078b791006 0x972102c2190409) (w 0x2a2a12ec7fd0a8e 0x2b7418e858f043a 0x17a432086390792 0x11c45c445e98ac2))) (q (q (w 0x1fec40285790bd2 0x203459385290a56 0x200c5bc825d0fea 0x167c0f545e98ffa) (w 0x12f4083857f0b0a 0x2abe2838a3b0336 0x1a441fe81590a25 0xefc1e18101089a)) (q (w 0x157455784bf0982 0x255c3aa86b90d5a 0x113c22a872d0db6 0x1fec4028555123e) (w 0x188c29387fd0f7a 0x1dec294852b04ba 0x20244018b790a5a 0x15243ff879d0bd2))))) (q (q (q (q (w 0x20043fa880d0b92 0x17122f4c7fd16f2 0x1ae61de85f914e6 0x13c35681d90ba5) (w 0x41c22a8a2312ae 0x141c0cd819d0aaa 0x20144068b8d0a0a 0x97431187bd0ff6)) (q (w 0x200c5bc85290a56 0x1e742a487ff1016 0xf2451b45058ffa 0x194c32a83bd1516) (w 0x186430f85fb1492 0x2ada1e4cb91100e 0x149c40383c908c2 0x9742bc85051562))) (q (q (w 0x20421e4c7fd16f2 0x1416321864d13ce 0xce434982fb16e1 0x1fe44d8839906a2) (w 0xa4c54582c50432 0x1b6c30c861f0bf6 0x19a41ed85990b46 0x141440886b90cca)) (q (w 0x190c32686530caa 0x20242aa844f1492 0x1fec40288070792 0x14ac12e85270f7a) (w 0x17a44018b790a52 0x193452443c99002 0x14142a489948a0b 0x200c1e48b7904ba)))) (q (q (q (w 0xedc300425d8ffa 0x19ac304839a8793 0xc6433345058aaa 0x1ff42a3825c8bd3) (w 0x1826326867e84bb 0x12fa35cc4790981 0x24941bc472d88f2 0x1dee07c86b88eab)) (q (w 0x19ca3dec2d70671 0x19b433f47f58cb2 0x200621c867c8ff7 0x19ba402c6590cf9) (w 0x3dc197480791be 0x265632a867e9017 0x18624d8c6550cf9 0x279e2fc867b0cda))) (q (q (w 0xe7a545c2690cf9 0x89c2e74aaf8526 0x10ce21980789563 0x199a581c1510a1d) (w 0x3640de4b2192a6 0x9141bd4b27805e 0x2dc61ab882c969f 0x97c1aa83130389)) (q (w 0x2e26123837e96f3 0xa325c5c5610bc5 0xd5c1cb4b8d844e 0x54c0ab86909723) (w 0xa5414c868c9727 0x5540ac868e972b 0x2e66213856c972f 0x2e6e1c0834f072d)))))) (q (q (q (q (q (w 0x2e7614a82990389 0x208c006800b0f85 0x2e861aa8692973f 0x8125d1c16d06f5) (w 0x143a102c02b050e 0x1c5cf4ba58a5a 0x12ac2518638973f 0x2ea6048828e974f)) (q (w 0x178a5d5c24706f5 0x185c1464bad8aca 0xa3230bc24712c2 0x128c2474baf855e) (w 0x275c10482909763 0x2ed60288a2e9767 0x1a1e14786870521 0xa3a5dbc0f9033d))) (q (q (w 0x7d42c84bb98576 0x128e2518a0a9777 0x105a5dec2f506ed 0x2efe2f185df0862) (w 0x2e7a5bfcb7f1599 0xb0c1d24b9f9046 0x2f0e17f83789783 0x65a5e2c1650321)) (q (w 0x1a025e3c193019e 0x8741044bc984d2 0x24c04787c29797 0x2f360fa828a8f87) (w 0x2f3e1bd80db06ed 0x9fa5e8c14b0339 0xc741824bd383b6 0x2f5e4f0860e97ab)))) (q (q (q (w 0x2f660e682af1319 0xc025edc0d70381 0x2f763208639063a 0xcf25efc2571345) (w 0x6f41484be183fe 0x99430d4be3837e 0x2284232873a97cb 0x9ea5f3c29f053a)) (q (w 0x119439e4be98462 0x2fae14f829d115e 0x2d262f18b490bb9 0x268a400c8010cfd) (w 0x150a0f3c1e703be 0x19fc33e8bed8872 0x2fc6170862c97df 0xf125f9c98f1189))) (q (q (w 0xcb25fac3a716ca 0xc7433e4bf785c2 0x2fee14f8a4497f3 0x2ff61d685691345) (w 0xc1a5ffc2bf073d 0xb42cb4c0193a2 0x16643064c038056 0x301e22c88d4980b)) (q (w 0x1802604c9930779 0x76c3de4c0b84d2 0x30360f288aa8f7b 0x2892607c5af0b21) (w 0x162c1034c11889e 0x30561f783d89827 0x186260bc5590c55 0x17cc33e4c198b72))))) (q (q (q (q (w 0x307628a867e9837 0x18e460d8afd1436 0x29f260dcba70c9a 0x19343398c1b0aea) (w 0x177c21885e29837 0x1e9c0418736983f 0x3036606881e9843 0x1e12611c1090981)) (q (w 0x309641987a70292 0x1e4a613c5f10bbd 0xa7c4254c298296 0xadc42e4c2b8c1a) (w 0x1c38a4c2d8e92 0x1a617c8c10016 0x1e6a618c2b10556 0x1f1a619c2b10556))) (q (q (w 0x30d641e800b000e 0x1c0df81bd0515 0x1ec40054c378016 0x30ee3d880069873) (w 0x30e661d8c390dfd 0xa34145805f1529 0x30d60068c34952b 0x30da61dcbcf1529)) (q (w 0x30ec1bd4c37801a 0x30e261ec23b1877 0x197a61cc7b1001a 0x1a0461fc67d095e) (w 0x2c00687ca9883 0xcfa621c855000e 0x311e0fe8c45822a 0xf52624c3d10069)))) (q (q (q (w 0x15842cb4c4b95ba 0x313e2b08590989b 0x2c02628c0dd0c79 0x165a61fc5f5187e) (w 0x190442e4c53877e 0x12942474c5588e2 0x27964f2865e98af 0x3166148823f0d0d)) (q (w 0xeec2ba85430cf5 0x2f6262dc5770772 0x17d42ef4c5d8bf6 0xdea630c23f18bf) (w 0x116443f4c638476 0x2294275876298cb 0x20e4296877e98cf 0x31ae2f6861a98d3))) (q (q (w 0xcfa636c70503b1 0x9041bd4c6f83fa 0x31ce030837a98e3 0x209263ac64d1515) (w 0x9841bd4c778ab2 0x4fc4d3813698f3 0x31ee21c8600934f 0x31f633f867d048e)) (q (w 0x178a63fc247177d 0x31445e14c81848e 0x19f463d867e98a3 0x146e28d8c5698f7) (w 0x6f2641c1f31751 0x11aa642c091011a 0x321e21b83f30c26 0x3226014802f051d))))))) (q (q (q (q (q (q (w 0xcf419c8c8b97b6 0x2cc62578b30991b 0x29e2613c23f184d 0x323e338867307ea) (w 0xc74514806506f1 0x994134828a9923 0xa3c03082509927 0x325e2cd860c992b)) (q (w 0x18cc2b24c99853e 0x19f459886809937 0x32762d7861a9663 0x1ec459884610f4d) (w 0x12a43394c9f8bf6 0x5dc28185431943 0x252c3df87ab0eea 0x19643d8861f0b72))) (q (q (w 0x328e4028b0b0872 0x201e3d88613100d 0x149c32c8a750cdd 0x201c65186150f5a) (w 0x201e32c8b0b100a 0x1862651c44f0aa5 0x2c6446f86710cf2 0x23e2652c5bb0f62)) (q (w 0x96c2508317084a 0xe6c09385550aa2 0xf6c1a380fd072e 0x2bfc1de87a90e9e) (w 0x1e643d885f915fa 0x1e7c26b87af0f4a 0x1ec460444a18d02 0xb5c4bf862a9813)))) (q (q (q (w 0x8642c883390f66 0x17b42fc855f1812 0x190c34087b90b76 0x19fc32686570942) (w 0x1e8a250c20b194a 0x19d43d684a114aa 0x12864038c390b76 0x1eca403c2310b9d)) (q (w 0x11a41de4c0992fe 0x329e2b08c1a994b 0x1872654c5b70b21 0x19c0ba4cab993e) (w 0x137433a87ba995b 0x1efc3414caf89ae 0x32ce2ac85849963 0x1d9265ac3f30b8d))) (q (q (w 0x22ca65bc4dd09c2 0x32e665b877309be 0x32ee44384eb0ec1 0xc1a65ec4eb0e9d) (w 0x32fe18e863501be 0x32e665c8cbb1129 0x33063af84df10e1 0x2da661c31d0671)) (q (w 0x137c3b64cc587f2 0x137c4584cc7915a 0xaac1cf4cc98ee2 0x3336030828a9997) (w 0xcf419c80d7060d 0xd0c16c832e999f 0xec08b813e99a3 0x24a6124892899a7))))) (q (q (q (q (w 0x1e2666cccd051d 0x1a0402c8cd5887a 0x30e266bc191032e 0xa3a66cc2c5057e) (w 0x183a66dc221043a 0xbcc1bc4cdd8552 0x135c33a8cb899bf 0x158c0fa8c3699c3)) (q (w 0x13fc3374ce38ae2 0xed42bb83bb0ae6 0xdec1228bda876b 0x149c5eb43bb86f2) (w 0xb1415f8b9e97af 0x196e32d83bc99cb 0x1a42673c0e50281 0xef2674c6db010a))) (q (q (w 0xe141cc4ceb8cba 0x33be57f8ce699db 0x128a2f5c2690bd5 0x17421944a38992) (w 0x13262b98a788867 0x32ea53cc1a91781 0x194c29a4bc1996e 0x1e6e006879a8a6b)) (q (w 0x317265bc4611831 0x8fc5d74c5d83aa 0x31be08e8c6e9977 0x30fa0ddc1bb17f9) (w 0xeac2414bfd83a6 0x1b8e1d486e28907 0x32c261fc98f191d 0x75c6774c8f83aa)))) (q (q (q (w 0x2c4e2778b129963 0x1f7a0f3c1b503cd 0xc04f47df8ad6 0xbfc628409d813a) (w 0x2f660ea8bd8813f 0x22a628c2650c01 0x106a045c68b0d2e 0x30d234bc0670a3a)) (q (w 0xadc1d14c35907a 0x186c21b846c8747 0x97c47c4cef8c3e 0x33ce2ac858099e3) (w 0x9420f5c01f03d5 0x33d61458ccd04ca 0x105a67bc7050ab9 0x15d452c4cf9885a))) (q (q (w 0x33ee2b883b98772 0x81a67ec47d0da5 0x186a67fc307000a 0x2632680c5730aea) (w 0xcf2681c1ff03e2 0x19343384d058052 0x34263268c3e9a0f 0xcf4685c1ff187d)) (q (w 0x164456e85c69a1b 0x1a9c36283589a1f 0x1b163f78a1a86b3 0x932688c5470f55) (w 0x177c689c5dd00d2 0x1a4130824c9a2b 0x333a565c9671596 0xf045114d178432)))))) (q (q (q (q (q (w 0x26404b86fe9a33 0x347617783389a37 0x347e338831d0675 0xbc43288d0b0671) (w 0x348e0068be29a43 0xaac1588c310016 0x2c00687209863 0x165a692c8c5000e)) (q (w 0x1ae44434c4b9896 0x32aa693c8b1112e 0x3540b94cab8bf6 0x34ae0c181aa9a53) (w 0x13fa696c43d00f5 0x1f8c1bc4d2f899a 0x34c608c833a8fc7 0x186a699c5fb0c39))) (q (q (w 0x1a0269ac5990bf6 0x11e43144d378bf6 0x17ec4f28b349a73 0x34f613283769a77) (w 0x1c005800d0385 0xbb43cd4d3f8ae2 0x350e00681bc9a83 0x8da6a2c283073d)) (q (w 0x1aac366423784ae 0x3526158839e9a8f 0x2f3c1bd806702e5 0x35362cd86669a97) (w 0x1a426a7c2471875 0x1a426a8c147028a 0x7e42b24d5381ea 0x355e15d828c9aab)))) (q (q (q (w 0xa421bac2ed06e9 0xb0c6a04d598122 0xc419e4d5b857a 0x2bbc017833a9abb) (w 0x350419d4d5f85f6 0x358e01781f71ac3 0x197a6b2cb690db5 0xf2663d8c410792)) (q (w 0x359e2b183d30b29 0x328228ec51d1a95 0x30243154ca18cae 0x34160158d049813) (w 0x35a61f983f10ce9 0xa421e5c3cb0899 0x5a41ba4d6b83fa 0x35b617c837686eb))) (q (q (w 0x35be1e482691881 0x343a6b8c2a10e51 0x46c19d4d738442 0x35de0ff83389aeb) (w 0xcec19e81f91a81 0x35ee0fc8c4a9af3 0xcc26bec4cd0241 0xcba6bfc34d01fa)) (q (w 0x151c1ea4d8185c2 0x343a94d838a8a 0x1da400387690016 0x2c003800e8ea7) (w 0xcf23b4c8b9001a 0x8ec5e748b983e2 0x3400381be9b0b 0x15142a488729b0f))))) (q (q (q (q (w 0x2c00387d09b13 0x20626c5c879001a 0x18726c6c87b03ca 0xef42fc8d8f9662) (w 0x32841de4d918cae 0x36560a487889b27 0x19c26cbc19d1202 0x36661cf867d0c2a)) (q (w 0x14ea672c33919c9 0x305c3804d9b8b5e 0x339419182e11b36 0x1f1c15f81bd1a7e) (w 0x6fc4de876906ee 0x340058007185e 0x193432c8d3f0f36 0x258c6cc86430aee))) (q (q (w 0x1da61cf82bf14aa 0x19da5a1c5991685 0x2a742d64ce595fe 0x2a760ad8d948b5b) (w 0x1d826cac559100d 0x15426ccc10901ee 0x22c43b88d9d89d6 0x1f7429687d89b3f)) (q (w 0x340038da18e3e 0x1c3ee4da38016 0x1e26d2c00b001a 0x369e0cb819100b2) (w 0xc01582510519 0x5440ad87749b53 0x36b60a5877e9b57 0x1d643d080f91069)))) (q (q (q (w 0x1d5c07c881a9b5f 0x22a46d24d999b32 0x3400387009b4b 0x30ba380c8b50016) (w 0x79446648b5801a 0x20c4904c2f905a 0x20dc39d87ab1b63 0x36c43dc4db3913e)) (q (w 0x187a6dac8d10e92 0x4241984db788ca 0x9ec0278bde9b73 0x5245974dbb84fe) (w 0x36fe10c82909b7b 0x1afc2c0864313fd 0x90c62f49ff8cce 0x3706113827a98bf))) (q (q (w 0xe5a6e1c29f0731 0x358c19e4dc5868e 0x30c16f83329b8f 0x83418a81c49b93) (w 0x45c0df4dcb8ade 0x23ac0de4dcd8226 0xce419d802f1922 0x152443a4dcf863a)) (q (w 0x1eb447388969ba3 0xc7419d80ef0a8e 0x373c41c8dd390ea 0x50c0ad89989bab) (w 0x26662a388970f5a 0x66c0848dd1110d 0x375c4cc88749baf 0x1eb46ea881f063a))))))))) (q (q (q (q (q (q (q (q (w 0x3756041819e9333 0x19fa5f8c47917e1 0x375e44287870a7a 0x19ba6ecc6430d79) (w 0x216a6edc5770ae6 0x231a46ec9ed11ba 0x9fc490882703ca 0x2d410f82cc93db)) (q (w 0xbec31e4ddd8172 0x37862938aa09bbf 0x2e26f1c1ff1925 0x1e1a6f2c26b04d2) (w 0x379e4458ced0f7e 0x6726f4c1f3051d 0x37b60ad8deb8106 0x21c26f7c0830f51))) (q (q (w 0x114467844118822 0x154a678c6110c1a 0x139c36d845115b6 0x139c36c4adb89c6) (w 0x2444924df189c6 0x1c726f9cccd051e 0x138c18c864916d2 0x37d61cb866b0cce)) (q (w 0x37de15682b30fa9 0xcf26fcc4150bc5 0x37f61018dfb822a 0x35ca6ffc623199d) (w 0x7ba6b9c93503fe 0x7be13d827d002e 0x1834228825911b5 0x19143324e018c22)))) (q (q (q (w 0x2e82701ccf109c6 0xe6448983830702 0xd0c3494ba1853e 0x105449e4e058696) (w 0x38260f887d49c0f 0x632705c1651279 0x2b741de4e0d80de 0x1a3435981ee9c1f)) (q (w 0x7bc24f88f29c23 0x1a3427186b30aa2 0x8c45d083830db6 0x244c1aa83510732) (w 0x38562a388709c27 0x120270bc24b12b5 0x7ac2c04e1982b6 0xa320f5c59b14c2))) (q (q (w 0x386e4dc8a618492 0x312a70ec0970519 0x273c2404c039806 0x387e70286da939f) (w 0x16a2710c0990d0d 0x55c34245a983ca 0x38962d786709c47 0x1584654c1f51951)) (q (w 0x1f52714c7d51c4f 0x1782715c2b5055e 0x38be2f78e2d880e 0x66a718ce151109) (w 0xdb2719c36d064e 0x1ea471ac88502b6 0x19043f9848e9c6f 0x38ee10c82089c73))))) (q (q (q (q (w 0x2e3271ec1db0665 0x38fe0ce836f00fa 0x2f32720c07d051d 0x32e42aa4e43992a) (w 0x32e43344e45910e 0x392608286849c8f 0x143a725c3e30da5 0x16cc6354e4d8906)) (q (w 0x1a0456487be9c9f 0x112c2cb4e518bf6 0x10e457f4e53851e 0x19343398a7d0cfe) (w 0xa4c72ac39b128e 0x8ca72bc84d1116 0x26cc43842338c86 0x1f5472cc5bd0c3e))) (q (q (w 0x194c32a85f9077a 0x396e445867f0d02 0x11431f8a0b0279 0x33d419087d519c6) (w 0x264c56486790bda 0x14f429f87bf0316 0x395c4458e511cb6 0x22441548e548c7f)) (q (w 0x222c0d187390c7e 0x1164443463f909a 0x251c1cd4e558c1e 0x39764a383969cb7) (w 0x2bfc10e85f319e9 0x48a72fc6731a0e 0x36a409f814101c2 0x1f5467a8993008a)))) (q (q (q (w 0x19542fc85ed077a 0x394433f86810ca6 0x26cc30f4e619116 0x398e44585b10a96) (w 0x398c5e58ca30c3d 0x221c2f68cf51b52 0x14f429f87bf1592 0x222c7288e610a4e)) (q (w 0x64c5e38a949cc3 0x2b72731c26504d6 0x399644681f50ac2 0x222c2f983bd1a9a) (w 0x64c4a1813e9ccf 0x10f45bb8da90436 0x194c733860119ea 0x193444a8e630faa))) (q (q (w 0x195444886810c86 0x19fc32689470cfe 0x398e2288d649b53 0xe5c2a984e30702) (w 0x251c32186691376 0x218c53e867d112a 0x213440d87d31112 0x39a607283209ccf)) (q (w 0x39ae146807d1201 0x37d2736c7d51262 0x251c73289bb0b36 0x73472f8601112a) (w 0x399c33c8e691cda 0x150444283db110e 0x36a4293853d0f7e 0x18fc72b8e611122)))))) (q (q (q (q (q (w 0x20d43e9888b1112 0x188c3d4884d1036 0x21341498cec8c7f 0x36a641a863f0f0e) (w 0x395e0a483851c7d 0x1f5272fcac91295 0xac5e54e618bea 0x399628a863c9797)) (q (w 0x20d43c38e571099 0x18fe6d487a90c7e 0x190c3268e471129 0x14f447388849b53) (w 0x20d46d4867f1c8f 0x21343b083471b32 0xd8c1974da99036 0x1ea272bc19b06c7))) (q (q (w 0x1e1a6d4c63f1b52 0x1d846d48dbd9b7a 0x1ea440d88350c7e 0x36a602080ba8c7f) (w 0x399e57f85f30ac5 0x3712736c9950fa9 0x1d841a38d991cae 0x14b45814dc59036)) (q (w 0xa4c1cc884c9cdf 0x39ce24b864a9ce3 0x247a359c6b30d19 0x19d473ac73909ae) (w 0xad411082b31122 0x13c3424e77910e 0x24041b880ff020a 0x337273cc15b11ce)))) (q (q (q (w 0x224439c8e7b88b2 0x9a43ea82b50566 0x375c32c86810bca 0xe6c1a2868d1cf2) (w 0x218c44389bb112a 0x224c17087d31112 0xe0c14981771036 0x39c43d4884d0702)) (q (w 0x39f632c87d49ce3 0x1a140f481050665 0x9545e6868d111a 0x54c0ab836b044e) (w 0xe641cb836d0682 0xb843e9888910c6 0x38f273fc20b1126 0x1f540dd8c93020a))) (q (q (w 0x18ac32c868104aa 0xd040a9815706d6 0xdb473f8947068a 0x1ea44268399072e) (w 0x190c40d889305c2 0x39fe41a8e710cfe 0x56c1b882271cd5 0x16ec57f86749cd7)) (q (w 0x39ac7184e818bf2 0x20d440d889305c2 0x18fc3d488351ce2 0x39c60a4836c9cd7) (w 0x206c44982e10f52 0x39ac3c3884d070a 0x2132735c8350c7e 0x39fc3048e5d9cba))))) (q (q (q (q (w 0x3a0e73887869cff 0x39ac16b87a91cfe 0x68c66a4e7f906a 0xc740c881950d06) (w 0x2406d80d103a6 0x3352181c3090606 0x6440ca81a304d6 0x2f7400480db01a2)) (q (w 0x19fc3408633197e 0xe143c383038606 0x213441a8e6b1cfe 0xb8431f88928613) (w 0x18fe40d883505ae 0x20d41848dc50f51 0x14f471a4309909a 0x1a0e3d48e830f52))) (q (q (w 0x218c1a28e790d19 0x213440d87d31112 0x68c2348da89b8b 0xa9415387391122) (w 0x67473c807d0d1a 0x56c3e9888910c6 0x22146e2839b0526 0xe043c3853d0f7e)) (q (w 0x222c3418383070a 0x1a0e3d4884d1036 0x1d846cc8e471b79 0x20d431f83090d06) (w 0x39b2184c7a91036 0x64231fc2ad0566 0x190c4e4468381c2 0x36f60af83709b53)))) (q (q (q (w 0x224450f8cb9123d 0x221c15b87390572 0x38d61cf83089b8b 0x363a723ccb90aa1) (w 0x14b42a94e6b9592 0x21c42a388851cdb 0x221c22c8dc50f0e 0xae444882b70e72)) (q (w 0x1f526e2c3091c6a 0x38d615882ab1616 0xe7a73cc4590aa5 0x38d61848dc51c6a) (w 0xadc73fce790e71 0x221c3b488910a4e 0x38d41848dc5073e 0x21c082819e8613))) (q (q (w 0x2e540a981570d0a 0x37161cb83991c66 0x37166e28341072d 0xa042c282310ab9) (w 0x1a6c0868015003a 0xb6416f8b950d5a 0x794196833117ee 0xb7c6e4836c9c67)) (q (w 0x264c21c83bc9b93 0xca40cf4e358c3a 0x3a161648db69d07 0xd2e1a581dd0659) (w 0x3a1e14081990665 0x3922711c1531c45 0x15742c04e4981fe 0x78c0ee89a09d13))))))) (q (q (q (q (q (q (w 0xdaa745c229045e 0x33dc0f04e8d8462 0x78616f89a10d22 0x37145c88e330729) (w 0x22244318895128e 0x33de40d884d0fa6 0x371644782d71d19 0x155c747cc1b12ca)) (q (w 0x193433885990b02 0x2242748c81b03ca 0xa7c2cc8e9398d6 0x7413f85830526) (w 0x8a40e2868f002a 0xdac199888f045e 0x3a4444982e11d1a 0x37241cb83450682))) (q (q (w 0x7943e9888910c6 0x1ffc41a8cf71036 0xe5267bc84d0612 0x3274448439584e2) (w 0x9ec2f28293053e 0x158444782310b9e 0x3a3e4468e8f0aae 0x2bfc44785f312cd)) (q (w 0x25643b08e8d044e 0xe5c1a3832506d6 0x2234747881b1116 0x3a3e41a83090ffe) (w 0x18ba74ac6571365 0x156c739c62b1ce6 0x1a4c3568e978e3a 0xd141a08e998d1a)))) (q (q (q (w 0x3a6c1ca832c9d37 0xb84746836b0452 0x1f4c4448e8f1126 0xc243ff881b106a) (w 0x213467b8e5d0cc2 0x154424f8648872b 0x1c7471984eb136a 0xa644d08693010a)) (q (w 0xd84140827b002a 0x79435f833117ee 0x289a67bc3810706 0x43443884eb08ca) (w 0x224439c869b010a 0xa7414c8b951342 0xa0413d8015053e 0x1afc19882df06c2))) (q (q (w 0xe0c3e9888910c6 0x8cc2c8469b8702 0x2482119c5610c76 0x108c028856d053e) (w 0x8cc44785d30b9e 0x218c16b83611342 0xe0c44486930e26 0x32e2719c3810fa6)) (q (w 0x16643df866b0606 0x1584119859115ba 0xe541c287871116 0x251c44a884d106a) (w 0xdc402a8b3a8607 0xc0c44782310ba6 0x1ab40ec8e33065e 0x78c0ee81c50d1a))))) (q (q (q (q (w 0xe0c311869b03b6 0x251c67b888d0702 0x221c4268395112a 0x20d440d83090ffe) (w 0xc0e43188890fa6 0x1204347822f1b79 0x18ac3178645018e 0x2e642e8469b8dd2)) (q (w 0x49402a8e4517f6 0x388c061810d0d1e 0x1a6c2ad823106e2 0x1a4c34f86ad0e26) (w 0xd2c0f181c50d1a 0x224c170832f17ee 0x22244318cf70606 0xc243ff881b0fa6))) (q (q (w 0xe541c08383110e 0x251c44a884d106a 0x2cee52287608607 0x2244337829f15fe) (w 0x158c2c085ed0b32 0x150429e8a1b0aae 0x193453e86090a7e 0x2e660f285791116)) (q (w 0x192c6eb849f0a1d 0x1a3c063862d0c86 0x1c741178365002a 0x714349827b04fe) (w 0x2fdc19983450726 0x7945cc889305c2 0xe0c3e9888910c6 0x19841c287870702)))) (q (q (q (w 0x1584403888e9733 0x14fc29e8a1b0aae 0x193453e86090bca 0x2fa474d4cf7911a) (w 0xb841c1832d0726 0x174429e89e097d3 0x27860af8055110a 0x5740658b4d1bad)) (q (w 0x8c41b889e10d1e 0x1ab438e8e730ab6 0x7740e2868d0d26 0x224c1708be903c6) (w 0x22244318b9919ee 0x1e1c1c083830fa6 0xe541818661070a 0x1ffc40d8835109a))) (q (q (w 0x6643d443038612 0x1e1c0a487a8872b 0x2fa6557827a9733 0x166c7494dbd83ca) (w 0x9fc2c182930b32 0x31aa6ebc015003a 0x64448827f0526 0x16042c285990b36)) (q (w 0xcc470287050aba 0x8bc11481e11bae 0x2224431888f1b7a 0x2fa20f0c1e50fa6) (w 0x375c4d1455d8462 0xccc11782290686 0x218c1b5834b065a 0x16160f287d31112)))))) (q (q (q (q (q (w 0x223c2c282e103c1 0x7860f28dc90aba 0x22140fd848d1c0d 0xef43ea851315ba) (w 0x2e2c60f85f507fa 0x2fa4113836712ce 0x2b4432087f308e2 0x223c2b0888b05ae)) (q (w 0x7ee0f0888d0aba 0xccc1ca8aaf04fd 0x7ee0fd836d06cf 0x22443df8a1913c5) (w 0x201c2f285e70d02 0x1a3c4d0870303b2 0xdbc4478b9913c2 0xb7c1928e8b0466))) (q (q (w 0x222c444886305ae 0x76c44686230fa6 0x2242246c1dd03c6 0x26f42f285990c1a) (w 0x15762b089670b22 0xdac447822704e2 0x7ec0ed848d1d1a 0xd9a0fdc1e1111a)) (q (w 0x191c315448d85c2 0x161638181c50ab6 0x161434781530f51 0x8bc114848d03c6) (w 0x2764746836b0696 0x7840fd889305c2 0x20d43e9888910c6 0xc0c18487ff1036)))) (q (q (q (w 0xb1463541e1912a 0x7ee2cc859b1122 0x22443ea85ed1361 0x31aa0fdc59b03f6) (w 0x166c0fd8891057e 0xd9c4ec41fb8b32 0x794748889305c2 0x179453e43679036)) (q (w 0x2d62246c557100e 0x179e1d983b70fde 0x37124ecc94b0cfd 0xc243ff8835194e) (w 0x286424689649433 0xd9c4468ca7111e 0x20d418487ff0606 0x125c4e74a1983c2))) (q (q (w 0x155c315862f062a 0x38dc28184110bc6 0xccc1ca827f0536 0x1f4c4448bf71b92) (w 0x89c746888f06da 0xa6e170836b0452 0x1c4470085990ce1 0x18bc32180cb0d1e)) (q (w 0x1f4c43185570c56 0x3012208c7691122 0x10442ef85910bca 0xa6c0ed81e304e2) (w 0x223c1b58227045e 0x224c1708e8d06da 0x20d41b3888d1432 0x224418487ff1036))))) (q (q (q (q (w 0x221c18181e10ed2 0x21c042868e83c3 0x96c114827a8537 0x10461b08be886cf) (w 0x7ec744471183ca 0xa020fdc6230b92 0x8c44e7c371072a 0x381438281fb111e)) (q (w 0xd9c388832d0666 0x7943e98889112a 0x16042cc8d0683f7 0xc02388cc1b0aae) (w 0x18e40e9830181be 0x158c50cc60112ca 0x29f430484390e22 0x20d40fd87690c9a))) (q (q (w 0x7942bc81e10606 0x7ee18487ff1036 0x273c1178e490f51 0xccc1a583430d1a) (w 0x22541b38bf70697 0xb843e9888910c6 0x1c3435783c48e23 0x160c3088e0108aa)) (q (w 0x1b1c079835c878b 0xf142cf86ab1b76 0xc4c0f2827f002a 0xccc4e78231155e) (w 0x1da4448836717ee 0x224c17087110cc2 0x222443181e503f6 0x1ffc40d88350fa6)))) (q (q (q (w 0xc0c1c888870612 0x161c22640f383c2 0x7820fdc24d00c2 0xc243ff83030822) (w 0xd2c196435d906a 0x2224431836706ba 0xc243ff881b0fa6 0xd2e41a889503c2)) (q (w 0x17444038051148d 0xd7612d825f1242 0x15b4490864315d5 0x179421180510cfa) (w 0x1c4c0ec88070ba6 0x268434686930d5a 0xc94119888f06ba 0xb5c16c82df06c2))) (q (q (w 0x22343e9888910c6 0x188c0ee81e303b6 0x28c44a58ab683b3 0x2b743d4815b110a) (w 0x15b2119c88b0ac2 0x190c38986670c0a 0x108c02a867d0d22 0xf1640385d30bca)) (q (w 0x53e0a789e10f0d 0xd743488c6d0789 0xcbc1ca80c31242 0xd760a787d310c6) (w 0xe1e1c38a1f0f0d 0xf16366814d071d 0xe1c34686ab0d0a 0x10461a683430ec2)))))))) (q (q (q (q (q (q (q (w 0x8cc447814f06ba 0x1f4c444886306e2 0x8ce311888d0722 0x8c4138855d111d) (w 0x22340ec8233044e 0x7660ee81e303b6 0x43434983191369 0x1a3c2ad81570e0a)) (q (w 0x96c2c2869f0d36 0x218c1ca80c304fa 0xb841b887d31112 0x53432284808467) (w 0xe3c315862f02a2 0x1ba438286cd0ab6 0xe1c2c28e050d56 0xd8c668834d0ec2))) (q (q (w 0x1f4c44485c90466 0x53617083710722 0x26d42718e190219 0x1a3418c86690c5a) (w 0x1a1412d86f70d3a 0x30c49086910002 0x22244318d81072a 0x53c20882e10fa6)) (q (w 0x218c1b8814d111e 0xb841c887d31112 0x191c349410d9126 0x31c2ad862d0e0a) (w 0x1ea20a6c5850d36 0x1614347814d0342 0x8bc114836504ee 0x224c170810d0462)))) (q (q (q (w 0xd2c0f181dd03b2 0x1f4c4448863112a 0xc243ff881b106a 0x3cc0f08303110e) (w 0x2594246888e821b 0xb5c1708893194e 0x123450c414d9036 0x29f4304888f0872)) (q (w 0x1ffc41a8ca70c9a 0x43418187690612 0x3a5a0ecc0f3111a 0x392404442338e0a) (w 0x380422c870d002a 0x83c10b827f0c22 0x8bc11986990d26 0xccc18989cf0462))) (q (q (w 0x22244318367065a 0x6a41ce40898fa6 0xa8439c87a91b32 0x9c61ca827d0526) (w 0x1f4c4318b930f51 0x18341f285aa84ef 0xd2e12d825f0c1e 0xd2c35583c50375)) (q (w 0x1c741198e73029e 0xd8c18982770e16 0x1f4c444837104e2 0x224433083911036) (w 0x53e446814d0ed2 0x1a4418980c71b01 0x18ac316855b0e0a 0x8bc1148e990632))))) (q (q (q (q (w 0x78c0ee814f0462 0x5340ec88930112 0x20d43e9888910c6 0x198444681e11036) (w 0x224418487ff01e6 0x221c181810d0ed2 0x3ce2f6861c8113 0x4362b086531c1d)) (q (w 0x38d20a6cd990f51 0x155c4df414f8952 0x223c2f689bd0cfa 0x6ee1b882270462) (w 0x1f520ecc5611895 0x1be427641e18b76 0x9a42f041e3875e 0x17f457d422984c2))) (q (q (w 0x3292117c61d0c3e 0xb043ea423388ce 0x3245b94271858e 0x239a13bc36f06d6) (w 0x2e2181c88501de 0x333464540b980ea 0xc260ff8be10672 0xd7668189291919)) (q (w 0xabc11f8d030515 0x32e45c78a2686c7 0xd9e44388950ec2 0xcec28a84a51415) (w 0xdae17886550c7a 0xe0c36c8ad50735 0xe64229845709c6 0x2b6429385530aa2)))) (q (q (q (w 0xaec3ea87390616 0xd741b18293056a 0x222c44488630bda 0x22444388350fa6) (w 0x35dc2b1435d912a 0x32321b1c2f115a2 0xe3e0f88387999a 0x38ac1848c5d0faa)) (q (w 0xc0c19d436386c6 0x19f4340831d0a7a 0x43a181c089106a 0x66c0ce80c70102) (w 0x173c1b083650c5e 0x185449a888d0ab2 0x20d404483230bca 0x18ba087c2bb0e72))) (q (q (w 0x43c18143958ab2 0xe0c1aa81c50d3e 0xe641cd830b0f0e 0x22241498e2b19da) (w 0x388a087c8350fa6 0x1a340cf819d003a 0x160414685a300fa 0x76c113822d1966)) (q (w 0x26342f28cf50b9e 0xc0e2ac81cf0616 0x31741818e09199d 0x4940878309111a) (w 0xd8c449855f06ce 0x2224431835d111e 0x22441a87d31116 0x43e44887a9112a)))))) (q (q (q (q (q (w 0x2132181cac91661 0x29dc339410f821e 0xd76715865915b2 0xd741b1c30301e5) (w 0x20121aec88b0bda 0x22447158b070c2a 0x16040ed8cf4878b 0x15642a885270cf6)) (q (w 0x1664339889309ae 0x158c583865914d2 0x223c0448309111a 0x264c244848e8823) (w 0x256431c8ba705fa 0x1206445864d0c76 0x7c43ea8d350b01 0x224c667855903b6))) (q (q (w 0x22342b184110902 0xf1444780890612 0x221c087889106ba 0xd766fa839a821f) (w 0xa8c1c0869315b5 0xf161cb866b054e 0x7aa208c1111279 0xa9c15183810d66)) (q (w 0xd741cd83970ab2 0x1f4c444888d0b36 0x20d444a80890646 0x11441aa890486bb) (w 0xe0c1c0839b192e 0x2224244c3991246 0x12362e488350fa6 0x38c21e2c59b0789)))) (q (q (q (w 0xf141c98e3f02b6 0x17243e9888910c6 0x223444a87a90526 0x1ffc41a888d091a) (w 0x239c3d443c5912a 0x2f840778e15110a 0x1ffc4438835078a 0x29fc31f43c58112)) (q (w 0x33c439c889309c6 0x248c22a84591c06 0x222443182930732 0x190c479448d8fa6) (w 0x1794678867d09c6 0xe644918c9708aa 0x2e3413b44ed8b36 0x7ac4388559012a))) (q (q (w 0xe4c35387390d6a 0x1f4c44482a30552 0xd5404487ff0646 0x1234276883506a2) (w 0xd742cd835506a2 0x1f4c4448863111a 0x7ae44a87ff110e 0x19fc33e85411815)) (q (w 0x18cc1498ced0f0e 0xc2419c8d730abe 0x2240ff8603106a 0x21341e2888f03d6) (w 0x29f20f5c7ff021e 0x3bc686435d8bea 0x37dc3d4865911ce 0x385422c88850e72))))) (q (q (q (q (w 0xf163018089106a 0xf14246cbd70aa5 0xfd45a043c58526 0x1efa276c9591a0e) (w 0x2564683860907ea 0x30fc11f8e7c8abb 0x1616147828d03e2 0xa2432c8e610bbd)) (q (w 0x26e464681f1187e 0x30fc1c345858b0a 0x16142b285a38c9a 0xf160448603078a) (w 0xd76690835d1c51 0x19f433f85f31b25 0x333c58386590b6a 0x222c1e281ff06ba))) (q (q (w 0xd760448603110e 0x19ca1e2ca810d01 0x2c1c32c85c307ea 0x160426b82d28b0b) (w 0x333c39c81db123e 0x156473b85851bee 0x180c44384ed1126 0x2c222d5c88d0112)) (q (w 0x1a4c2aa855108a2 0x18a433a82dd09ae 0x16742cf82530c56 0x16043ea86430b32) (w 0x333c0ed81f1187e 0x180c3e9888910c6 0x20d444688930112 0x17f60e785848b3b)))) (q (q (q (w 0x168c44985590b3a 0x221c044888d0b56 0x37dc73a459d8c06 0x168e3018d2112b2) (w 0x16ae0e9865918f5 0x7fc18485a3199e 0x7ac1ae888f0b3a 0x2243ff810f0c06)) (q (w 0x34ec3ea410f910e 0x2224244888c83d7 0xbc452d435d8fa6 0x26f22cec1cf0112) (w 0x74c2ce85651a26 0x167608785ed04de 0x24cc1e2c44f0789 0x221c3ea82210b47))) (q (q (w 0x18cc52d46058bda 0x73413089bd166a 0x224087826f0c0a 0x16742f6888b06c6) (w 0x1a469d824c8c0b 0x18142b289bd0bba 0x17b4087826f0b3a 0x18162b08ad28b3b)) (q (w 0xb2c6f3846913c5 0x18fe2f6884d0526 0x149c31f8ca301e5 0x20d40e781d315b2) (w 0x18fe087826f110e 0x17b44458acb06c5 0x1a6468b80888d33 0x9bc34c81eb04de))))))) (q (q (q (q (q (q (w 0x17b42ce863f06c6 0x160a0f5c10f1116 0xd7441a459d83b6 0xa7c2e48895110e) (w 0x43c42681eb1122 0x19fc2f9810c86bb 0xe143c387bf0d02 0x1f540fc8add0732)) (q (w 0x158414f88351116 0x3702086c0890c0a 0x17d4687896703b6 0xa7c2b0810d039a) (w 0x12542a8410d9122 0x156c32284e30c52 0x114422a87050db6 0x43444989231742))) (q (q (w 0x224414f835d0af2 0x222443185c903d6 0x213444388350fa6 0xfea086c895021e) (w 0x16f4022844f09ae 0x1f542a98551158e 0x1a0432a85270f7e 0x2ea022c88b0cfa)) (q (w 0x68c01f82250c26 0x1146f78739058e 0x9ec3c3807d03b6 0x20d41188ced1242) (w 0x7ae13b8396808b 0x199c335849b0c91 0x16646db887084ef 0xe4c349871d04ee)))) (q (q (q (w 0xa5439c81eb0702 0x82c0228293053a 0xc8c3e988890faa 0x188c41a82310112) (w 0x7ae6f78738808b 0x263414982c11242 0x20d444581cd0bf6 0x224569804484ef)) (q (w 0xd7655e856c808b 0xe6c1c1838106aa 0x119443846058732 0xa4c14e861d0e72) (w 0x174c2f284230c0a 0x1144498559100e 0x2224301836704ee 0x223411888950fa6))) (q (q (w 0x384a022c887106a 0xa7c491845108aa 0x11431fc89104ef 0x1f4c44488630ac6) (w 0x225444380890646 0x15b2022c88f106a 0x191640385d30846 0xe041cd83551c21)) (q (w 0x1f4c44483990706 0x8c444a80890646 0x201a34cc579106a 0x186c2c885e50aae) (w 0x187a34dc5b303f2 0x27ea34ec5b108d2 0x18f433e867f0bf2 0x1a6c3ea82f10caa))))) (q (q (q (q (w 0x1a7404488351116 0x1a7c2fd8d8e8d3f 0x20d234fc69d1116 0x3940c846a79732) (w 0x1a9c3df81a30d5b 0x1a6c1b787d50286 0x20d411880891116 0x197419046b38d3a)) (q (w 0x1dc0dd83bd05ae 0x3940c881970286 0x68c44587bf106a 0x1efc0d181928377) (w 0x1acc0a186a700ea 0x20d4118888b06de 0x12cc32f46a78d3a 0x17ec03a8c8f032e))) (q (q (w 0x1efc0d181bb0faa 0x28fc35383850f0e 0x1a7c449855f06ce 0xa4c14e87390d3a) (w 0x223c044888b0d32 0x223c31f8045106a 0x22244318895021a 0x22419188350fa6)) (q (w 0x1160878887109a 0x9343c382611ca1 0x17741cc8069070a 0x222c5be8565137a) (w 0xd8a086c5ed106a 0x222c2f6810d0526 0x222c2ae410d84de 0x108c0ef835c8377)))) (q (q (q (w 0x156440385d304f6 0xe043c381bb1126 0x22241cc8383070a 0x20d411886030fa6) (w 0x936240808883bf 0x1a4c21187130ad9 0x3a3416e88070ba6 0x222412688930ab2)) (q (w 0x20d411886030fa6 0x77c14a82990526 0x224c2ac8644849b 0x1e1c34981bb0e26) (w 0xa5412683850702 0x158c11881df0532 0x2224446810d111e 0x43630188350fa6))) (q (q (w 0x4342d785ed0b45 0x17ec34d87d48377 0x20d41cc8293193a 0x223c04485af160e) (w 0x29ac74a8c8e83bf 0x1f542fd8a41158e 0x33dc2af8a670b1e 0x6ec0ef83850f0e)) (q (w 0x4342bc85af160e 0x22444388351116 0x15442948e30821b 0x19d434984d70db6) (w 0x183c2cc859f08a2 0x34542f2860d146a 0xe043c3855d0aca 0x218c1cc8383070a)))))) (q (q (q (q (q (w 0x20d43e9888b1112 0x19d20ddc88d110e 0x9f439c807d198a 0x98c227845909ae) (w 0x154c2a8822704c2 0x15942938de70bbe 0x6ec2fa8a7d0d02 0xa7c1378887106a)) (q (w 0x16520ddc10d1122 0x7e453281df87da 0x19646f387d50b6a 0x20d4044867d0d02) (w 0x7e40ef84fe849b 0x19d43ea865715fe 0x77e4458b070ce2 0xef416ec7bf13d1))) (q (q (w 0x9342f981df0b6a 0x222c1cc83850f0e 0x19d20efc089106a 0x149c6f385b514ea) (w 0x6ec0ef85f50d02 0x224414f8887106a 0x43c4268045021a 0xb9438e8e728377)) (q (w 0x83402881e70d26 0xe6c2e9892104f6 0x222443188930ab2 0x286a0efc2310fa6) (w 0x19342f386090a7a 0xe141c0878703be 0x22342b183990706 0x224414f86611116)))) (q (q (q (w 0x76c13d41df911e 0x224414f859103cf 0x16d455d424d821a 0x1642126c88b049a) (w 0x179413d81db180a 0x1e1c67b855f049a 0x77c2bc8dc3070a 0xa7c0dd888f0462)) (q (w 0x43c022810d1122 0x19d2022c84d106a 0x174a086c5b509f6 0xb4c308410f8ab2) (w 0x77e14d8b9c8377 0x286a126c2fd1655 0x7c466742e58bce 0xd8e0ed8cce86bb))) (q (q (w 0x76c1b3c0ef0679 0x2d409a819687db 0xbae36182ea826b 0x220a240c5071845) (w 0x167e452856d8a8e 0x26ea2d1ccd50329 0x20c54745e7853a 0x191623c862c8c7f)) (q (w 0xcf411381db04f1 0x67c0a180ef06f6 0x7f41c34279833a 0x1a661228ae6870f) (w 0x36da34dc4dd1105 0x151c40c469d8b66 0x1a2c35081608d3f 0x167e3f5859e8d43))))) (q (q (q (q (w 0x20a2353c26506f5 0x1312359cb9f0b76 0x97235ac3a70756 0x1f40ed8275051e) (w 0x32417546c38526 0x151c39d42eb8372 0x3a1a363c0831842 0x4240cd819f0d86)) (q (w 0x1ba61df844c8d9b 0xd14152c2a50735 0x1be66a3838c8def 0x275a382cb65078d) (w 0x17dc2f0470b812e 0x1c361a08b9c8bef 0x1a32388c65115e9 0x91c6ac47138682))) (q (q (w 0x24162df8674900f 0xfb41404923877a 0x14c14043ed833e 0x52c4b4492983b6) (w 0x259e04c8290926b 0x13044dfcdd90c59 0x278614e8398939f 0x9e24f1c2d71c79)) (q (w 0x2a3a4fdc29d0106 0x20c3934a0b8d8e 0x12250cc7eb151e 0x319439b404987f2) (w 0x1e4c49a88d4946b 0x29ae63c839e948f 0x66a540cc910015 0x137446b4ab78296)))) (w 0x2af62a9855108b2 0x89c041829d04f9 0x2b2e2db8594958f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(19,69521204585161304847884436),(33,954875282531164297),(34,117660630597718),(36,1049431081818857606),(68,117660227911766),(69,163421989087055435124835434502),(78,113261375783055),(79,134156727574675),(92,62870636653085369849487502),(121,132506923434160),(134,136904701452441),(135,517972787932512298),(154,4462667441650463633521269512716428),(166,963870386016665623),(167,8892357585753643548848),(217,80273610948643),(221,1121515062055010352),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,73450914551752541345202310),(239,16616688747293212372292601788047179791),(240,75264524651110567131840598),(241,2434136767347830231678982132613144),(243,91812442529834),(245,963849490866233359),(246,10847144907794660253702),(247,88859811120687052400967720),(253,38718451175941767950235793873742168235),(258,100067437764751),(259,1035923583082487942),(260,1035927981128999046),(276,129206173704365),(277,2170465435547780508135207559380998),(279,75264524628591471362441389),(281,1085492868750647441),(283,2028392006581302911773276692037642),(284,2150183021712667094620374800023562),(294,1094498968963309715),(295,1053937981860438154),(296,1053944578930204810),(302,1425454),(312,8892294512816187121750),(315,164715443105640123170450276327940130463778),(316,6899906468690614542350),(333,122406174417886809864421391),(338,35737886334993),(360,1080969475564880016),(361,16711876713),(366,1121521665836646557),(370,75264635376618705331634390),(371,14757656497436332810258),(372,282280554095039643588122443794),(373,282270278373146871828672757766),(384,950361788171845811),(385,1085497267870900400),(386,1089971177462849682),(387,1089973376486105234),(388,127005875372207),(421,108807751492857153095835688),(428,2028399433919380983149711151349784),(430,8929061901823508865193),(433,1089973376687439911),(435,12282282007),(437,1094496219848695989),(442,6899906541816393212043),(451,100617126535303),(455,100617126535337),(458,517972787932577842),(465,106114617442449),(471,14499591248083033849922),(474,136904567341208),(476,1058471821681836238),(477,842269347921715334),(482,15839404129),(483,1468229558448218118),(484,9150675063626861543596),(485,7674777890850203615367),(502,824184573150879758),(513,1486237360156401674),(514,1486246156249423882),(520,64684283546847403920375894),(524,1067481768373346442),(528,58830449516621),(537,111611974123661),(576,28110883009826143105966107),(577,282280555275775397087943393298),(578,12470512453668838203410),(580,20106865611006487074569382449851531298),(582,62128917184560),(588,1049465720126496918),(592,136905372303390),(593,119861331779735),(612,1080992019110232231),(630,1121529913986039985),(632,1026940026482163865),(642,4464621025927824416824),(653,995413179554291858),(654,8154375214119725007003),(666,133606502260949),(667,1026942225773822109),(669,8560329705972183711912),(685,194620672491619),(686,136905506979997),(687,16242262243),(689,15705358563),(690,16242229475),(691,136355079839911),(694,16644792440),(702,4169450606049607680039),(706,1121528264047108264),(718,91816201084998),(719,9150125540347669110813),(721,586850075887736166076705276042),(722,164715443065075300034506961113725666656290),(723,544997684566941737),(724,891350682082563552436161937447),(725,136905305702581),(726,2434166482744992868098160277864488),(736,1117024664621465800),(737,1080992019110232232),(738,74962293209726508034818248),(739,1117024664621220008),(755,544971292731105297),(756,544992733610573877),(757,130307833077937),(763,1058458625931321514),(766,136905305669813),(768,1080994218401956012),(770,2454448893557570322101891498377250),(772,16712098012),(779,72846451542859436610936974),(799,391843407305367569),(802,522480784801194034),(804,1675403390463148084),(805,1675405039931916340),(813,9187582055974079889589),(815,1117027414004367540),(833,8117288054694580789395),(834,14351864145614343323654),(835,8633913992245169733770),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(843,1053963822531436699),(844,102816082534539),(845,1117005963795832919),(846,8892371088853192482961),(847,14698332214),(848,1825580289944514897476308764278790),(850,3350811),(851,130304678666394),(852,14647165183078376472610),(853,14794739135668052885538),(854,8117382631936224346265),(855,3187015),(856,102816082608267),(857,75264229273503114548084790),(858,5839020054),(860,517963990832963606),(861,842273746773524627),(862,16712106073),(863,544971292731129894),(864,136905372786904),(865,3288653839),(866,9003105606939359002838),(867,648567827518971919),(870,26296165943673215158403103),(872,80273610948675),(873,2028448957264014187361744988487686),(874,3252597),(875,14647165200672710262850),(876,14942313105852063088706),(877,15052993570294320398402),(878,3285323),(881,32040223946946570214768650),(883,3318091),(884,936862535503691847),(889,3187027),(890,3318109),(891,35737819226129),(892,247606446115881701997610811420),(893,247616118703174372530829410332),(894,80273610948709),(895,80273610948638),(896,1035926881885814886),(898,252569994259103259350857695238),(901,932341341543014539),(902,1000285777286411092848720338978),(904,1121529910025527388),(905,960671696029278924051612762146),(906,1089951383434608754),(907,1080944184179867760),(911,702641815480746012),(912,1116972981198831736),(913,136355885244595),(918,517963990832963654),(937,810742502202212376),(938,1094477524124123270),(948,16712081601),(956,1035923583082487945),(957,4243161012903637934105),(973,1026919683100868776),(990,12281339943),(991,125359158263965),(993,7637771781922016583734),(995,837749804301860922),(997,864771402066083904),(998,1085489020191482032),(1000,113259496685702),(1002,963869287847886934),(1004,981864992377716826),(1006,80273610948704),(1007,2454431560583041301546289728946210),(1009,8633918497494601662635),(1011,981878737481195666),(1013,409875398537764893),(1015,133605831188693),(1017,133605831123122),(1018,16711876789),(1019,14765629643),(1021,136904835825881),(1024,1999053),(1026,16712040629),(1027,8670811983992216232071),(1029,252231819058208793),(1114,8929251051358054056050),(1116,100617059377302),(1125,8929260079443331440723),(1133,1639370194860736556),(1134,8855301942176215605295),(1135,125359158403281),(1136,1117019159009239136),(1137,69518842983037269615321177),(1138,1117024659184681049),(1139,50031738740758),(1140,1117012566838542358),(1141,102816283811987),(1142,12550815771),(1143,837722313356206107),(1144,229),(1145,544999334170386520),(1146,8855473062466563088465),(1147,1080943081916342302),(1148,2028448957264014187371642338213922),(1149,74962256293719262832951494),(1150,1053962173196869770),(1151,1026937277300465809),(1152,50031738740750),(1153,1058448728514674830),(1154,136903694819497),(1155,12550619179),(1156,12549709851),(1157,100617059246215),(1158,8966203116540420317386),(1159,12550750235),(1160,133603213631658),(1161,62126769504303),(1162,8855419025868775497821),(1163,409875398806396959),(1164,8855139778499468304443),(1165,100617260572819),(1166,12282380311),(1167,62128917250065),(1168,481917598943272974),(1169,9187505488183881728169),(1170,1094477525801844870),(1171,123615875086320927760302090),(1172,752126978106179595),(1173,1085496714558021771),(1174,102816282828814),(1175,30238650343438),(1176,16375980203),(1177,132506923630800),(1178,4243165518152532746269),(1179,136904768675993),(1180,136905506832562),(1181,132506923581642),(1182,963850593868234838),(1183,707150362641645626),(1184,1876188),(1185,963870386218524806),(1186,106114617548960),(1187,9150548936445525671993),(1188,1040432131183337622),(1189,125359158419656),(1190,136345415245854),(1191,1117010367546597430),(1192,136905573982361),(1193,1116998272918749241),(1194,2434136757675242939008448914014232),(1195,14315123807345938333762),(1196,16712098008),(1197,120409073991819),(1198,106115422896301),(1199,12550815883),(1200,1062978718233223343),(1201,16174817455),(1202,136905506963634),(1203,932341341542989959),(1204,517964540790104090),(1205,136905507012824),(1206,981847946524516382),(1207,1085494517078286505),(1208,1040432130981970062),(1209,8486484121853924925523),(1210,842269348726947979),(1211,614054529363309102598229131288),(1212,783706608773414958),(1213,121508115734677),(1214,1053905541636317214),(1215,1089999759597133854),(1216,1053905541636317280),(1217,116560246309013),(1218,981870487116439579),(1219,16309330130),(1220,932347939015483531),(1221,1085481871218122919),(1222,74962293209726508034556072),(1223,2040037),(1224,102816619372691),(1225,132505715417264),(1226,16309256373),(1227,131955691233424),(1228,16443154528),(1229,35737886384145),(1230,8080516165936191045776),(1231,6494024117452704669832),(1232,16616688732438838669006218255830958086),(1233,2028404384168011861222355525255174),(1234,544999333096259609),(1235,54407565543407564495143048),(1236,977373487780929670),(1237,100616455241779),(1238,1116976274834137143),(1239,9150422825756194070571),(1240,16309387445),(1241,1085492868750647503),(1242,544999333096251417),(1243,129207784136843),(1244,129207784038539),(1245,66524816007216),(1246,132506923581610),(1247,1121459535107211314),(1248,391843957598208031),(1249,96218408665131),(1250,1103503419372044444),(1251,1802357),(1252,134156593750236),(1253,864757652734271518),(1254,517967838720778295),(1255,9186996510498763456534),(1256,14765433011),(1257,79171280035855),(1258,958557),(1259,96218677321870),(1260,134155721203912),(1261,1933429),(1262,1103514963975757970),(1263,100616656593031),(1264,35738154819601),(1265,98417498316822),(1266,1117027414004564148),(1267,9187564037178396377293),(1268,16711909589),(1269,1080959577744744497),(1270,70730646769417284110114830),(1271,12282150963),(1272,9150449786876590481433),(1273,1026942225639637192),(1274,8855301946026721869968),(1275,134704738697353),(1276,7084387452663326171179),(1277,6899906478036463378449),(1278,1058442130840731787),(1279,601675432936124829964601581606),(1280,1094477526070509718),(1281,1094477526070542490),(1282,1085496718115152076),(1283,8486466091509342396455),(1284,133603213631642),(1285,5313067665027261390879),(1286,1121530462063894697),(1287,6715398548333900587023),(1288,8154384215269987958920),(1289,47830836396057),(1290,1094498968359362743),(1291,100617461874835),(1292,47153420037139164702302239),(1293,9003105606939157643476),(1294,1121528813870252208),(1295,12953297049),(1296,414381198463688735),(1297,2028466291749516060052333485178886),(1298,132505111232617),(1299,8892267458776856535065),(1300,134702725243050),(1301,32437673631766),(1302,4464621029226963206169),(1303,32039338462675541940060166),(1304,129207784661197),(1305,129207784562893),(1306,1080977169931051089),(1307,1044962120431968425),(1308,53332421574685),(1309,47832447049754),(1310,8966176068551893532811),(1311,1085494518957400233),(1312,1121528814205984976),(1313,1035925232752582790),(1314,35737819283481),(1315,599235520319189535540946591775),(1316,1998941),(1317,16375357528),(1318,9187577559523492823249),(1319,5903647236803349586055),(1320,396364600662482975),(1321,8966176068551625236614),(1322,16174817449),(1323,69520909405732027682111622),(1324,8707921672962785788108),(1325,1035928531555958952),(1326,409860005039521823),(1327,1067482319605629128),(1328,1058442681200525451),(1329,14161469587),(1330,136904701575337),(1331,1121523315976364201),(1332,1121529913046130869),(1333,106115422855322),(1334,1040455772629557383),(1335,1121530463808970968),(1336,136905506963666),(1337,136905507045596),(1338,14563418204),(1339,14832836705),(1340,106114214731921),(1341,1121529911972389045),(1342,16712098028),(1343,14831853656),(1344,9039931519648602062987),(1345,16376496221),(1346,15839371467),(1347,12282380423),(1348,1085497266527543352),(1349,16376012973),(1350,9187577554025263325362),(1351,47832447049742),(1352,109411541114962),(1353,98414076256338),(1354,792729753094414482),(1355,12281339927),(1356,544999332492271641),(1357,134697892724818),(1358,981870484633411611),(1359,8892389113699881304268),(1360,120954399948856),(1361,252561531298705554139634548742),(1362,1085496718383251629),(1363,16711876725),(1364,12550619187),(1365,12549775387),(1366,1062978719844114637),(1367,1581105),(1368,94015492808802),(1369,16175038669),(1370,16309256405),(1371,50029859676182),(1372,16376537293),(1373,129757674537117),(1374,9150665977802995195921),(1375,127005875314838),(1376,1085494518957662409),(1377,134702725243034),(1378,132504104468625),(1379,770151273562628113),(1380,132506990485680),(1381,1121523314097201318),(1382,13724922589073961058388),(1383,133605831139541),(1386,1000292125438272184708288053282),(1387,1085496717980950733),(1388,16175161564),(1390,127008761258150),(1391,132506990739537),(1392,8412683688093364576391),(1393,132506923507913),(1394,133605830910133),(1396,129205166907531),(1398,129205167038618),(1399,133603213631654),(1400,65289816489413132611166344),(1401,13282196222757367775281),(1402,136905573015644),(1403,517961790601289747),(1404,1085496717980852429),(1406,1121521666105204940),(1407,1121521666105114777),(1408,15772385453),(1409,414381199000559645),(1410,14765629613),(1411,16712007861),(1413,16711909557),(1414,15772385485),(1415,8929066404873380454570),(1416,1089973926376145066),(1417,9187518998433074962585),(1418,972895730300797011),(1419,102816619602074),(1420,136905372663977),(1421,7969754636150751019153),(1422,7084346957107501006992),(1423,893021),(1424,74960485185552973719994464),(1425,1026941675548246189),(1426,1049465722005545110),(1427,116009685147786),(1428,136905506881717),(1430,9187573053174482428104),(1431,30238650351641),(1432,129757674610888),(1433,1121529911972421813),(1434,16376537261),(1435,16376537323),(1436,75264598474123358255087816),(1437,7895891057974410928176),(1438,8966153550553756844200),(1439,3394610782210705514511),(1441,16711065705),(1442,9187564046524983484569),(1443,8670996651920655474888),(1444,8670987639222433071242),(1445,16711876821),(1446,134697892593714),(1447,102816082509963),(1448,1121531012692148424),(1449,16376488109),(1450,1085497266528428177),(1451,1085496716772614289),(1452,1121521666306441416),(1453,1121526614914212056),(1454,53332488675353),(1455,102814673199251),(1456,123615875086320927760424974),(1457,12027736551604970209352),(1459,995415378108162204),(1460,123616834470152191827386402),(1461,10402127886),(1462,63228160393266),(1463,4317056072838673784854),(1464,9150404751430072582169),(1466,1026942225639629000),(1467,136354006221005),(1468,1000292125770471208420668547106),(1469,1121521666038005960),(1471,2454453843806570243158346656448578),(1472,1044962121035997319),(1473,74962256293719262833090758),(1474,2069053394179905602635720538259522),(1475,824241202899165266),(1476,1058448728716075162),(1477,1094503917571096746),(1479,14026547288),(1480,66524816048153),(1482,117269494144196338226946082),(1483,122407096840658888262115334),(1485,35738087759897),(1486,122105197422654854925770786),(1487,819754099772031030),(1488,1012671526310898963759201902626),(1489,120409073991837),(1490,436899197137166362),(1491,133605831155925),(1492,792729752825897095),(1493,129205167055002),(1494,1090000317876617386),(1495,1085463729074946190),(1496,981904030141407378),(1497,8486322025257252274310),(1498,32039338462675541940101126),(1499,47830836387854),(1500,1085463728604979342),(1501,1044962122311000233),(1502,133603213615274),(1503,8670987648019868237962),(1504,117657945710681),(1505,133603213394067),(1506,8117409653533988520083),(1507,990879889489027212),(1508,14765400237),(1509,1049465169229701263),(1510,1040428282691272873),(1511,12550750355),(1512,50029859676174),(1513,91812442529806),(1514,1103514961828012178),(1515,62128648749104),(1516,9150670557827942441133),(1517,98416425255046),(1518,8966135548799832473746),(1519,16616688737389691836617105506075492358),(1520,127005875363990),(1521,788210208669253766),(1522,1085495065357689003),(1523,65894168840314705865482287),(1525,7711671320714378879023),(1526,1067474622353146012),(1527,134155050057884),(1528,4280162589091381600311),(1529,1876088),(1530,30226318708690562383929350),(1531,517946396499173414),(1532,15839174835),(1533,508942495712141337),(1534,136355684114605),(1535,16174817453),(1536,1089992068586430610),(1537,8523413693231168536719),(1538,128100688822320),(1539,8929305058264664907793),(1540,73148646198803254827434014),(1542,1035927976296177703),(1543,1121528813870399654),(1544,132502963167313),(1545,8597079050343285055622),(1546,1049465171377447046),(1547,522480785875066930),(1548,1121528814205796553),(1549,136905507037410),(1550,16376357075),(1551,129207784546474),(1552,113259361722383),(1553,396364601467789343),(1554,113262181187611),(1555,1085496717980590253),(1556,8855139778501212889115),(1557,7600923311626445979695),(1558,8929021365024385925136),(1559,9150620988537844391975),(1560,8412584591307564245134),(1561,68915892971992665942253714),(1562,837768498281513018),(1563,8412526042313250930856),(1564,98967590600734),(1565,102816149790890),(1566,102816149790893),(1567,1121530463741853863),(1568,136355684122804),(1569,864790096045736000),(1570,824256599484997767),(1571,824256600088977543),(1572,69823103782471361639809159),(1573,8523413693231168536710),(1574,1094503917571063974),(1575,1094503917638443174),(1576,1080994218401956011),(1577,127008760971335),(1578,8338793110309358428224),(1579,995415378779332754),(1580,6862977020473640075402),(1581,15369715868),(1582,1117025214175502509),(1583,129207784399021),(1584,129207784300717),(1585,102816082665626),(1587,9150566928848098377817),(1588,837755298839748666),(1589,132506923630768),(1591,968374537145409671),(1592,102815948292235),(1593,102814673133707),(1594,136905506562221),(1595,8486321992267675230262),(1596,102816216883354),(1597,134156526633132),(1598,9003092074696912765099),(1599,71032730812578761746538634),(1600,1058470170803527855),(1601,792729753027223687),(1602,788221753809838223),(1603,130307765969102),(1604,96768768532615),(1609,130303873360038),(1610,70729023428980979902275750),(1611,544997684567400496),(1612,4464621031976145002543),(1613,134705611301043),(1614,1121528814205984944),(1615,132505178316830),(1616,16711917781),(1617,14026547292),(1619,136905507037415),(1620,1121523315976298665),(1621,132502963724318),(1622,981896331680506002),(1623,1044888445837303838),(1624,75263159357832243644145800),(1625,517972787932479526),(1626,1117024664621293736),(1627,1121528814205788361),(1628,136353804386393),(1629,1085496714558021774),(1630,684613670324084766),(1631,134704335896755),(1632,963883580156289113),(1633,134702456807590),(1635,1053925882802675799),(1636,1089954680358510679),(1637,12953444525),(1638,96768768655499),(1639,1089973376687440038),(1641,7969961806681882173575),(1643,8117342099539577962640),(1644,1085473625149415454),(1645,128104850071694),(1646,508966136890007569),(1647,102816485163155),(1648,127557711364185),(1649,70730536080009972552138919),(1650,9187577554575086420121),(1651,7969808679346547925128),(1652,136126905203972540194209550650157849239558),(1653,1103507266723184821),(1654,35738087718941),(1655,8892375591904674709648),(1656,1260133677798936866936261169511950583194779682),(1657,517972787999858726),(1658,8744810635517526139046),(1660,981899631557959818),(1661,129207985979598),(1662,156546505898356639173873874174679359504390),(1663,599232499111751435999570624679),(1664,16175112368),(1666,12282093703),(1667,16712098024),(1668,1121529913986039975),(1669,9187577558970112794791),(1670,9187577558970112794774),(1671,9150666051479267508390),(1672,13892272158),(1674,8707921672960638042284),(1676,17115838912022541379696567684838801414),(1677,932341339932188702),(1678,100617462005907),(1679,1121523862846480534),(1681,564555066033151200969620537478),(1682,1116991675178483832),(1683,8929206034048377094166),(1684,981870491076845706),(1685,995384038738034832),(1686,1067447680156934282),(1687,977397680794960023),(1688,118209782366361),(1689,132505111232685),(1691,16175038637),(1692,522480785270988887),(1693,1117025764669554861),(1694,130304678707373),(1695,124806650757288),(1696,8412557571359201657000),(1697,68915413320611904489603206),(1698,106114617532583),(1700,12953444521),(1701,981896331747737756),(1702,544999334170386488),(1703,129205167063215),(1704,123615100178952994481725446),(1705,1012654900665982928595003260938),(1706,1089995916675719335),(1707,1085463728873414798),(1709,68915893003520062491336849),(1710,109413689245831),(1711,133603213631623),(1712,8412557571358731862166),(1713,8412557571358731853959),(1714,18777373889419200718953653516160606242),(1715,8634121186418619629703),(1716,16711819465),(1717,824254950485901447),(1718,102816619511955),(1719,9150675063626861543601),(1720,648580472037040158),(1722,118209782366355),(1723,127005875388591),(1724,8523422685585472848022),(1725,69823804974949733793865862),(1726,977364692157743238),(1727,544983387358937113),(1728,517946396499173398),(1729,120409946644614),(1730,102816082665619),(1731,8412526040113959207050),(1732,1761370),(1733,113261778665640),(1734,1035941176207073319),(1736,9187582063122516082864),(1738,4243237584543737667631),(1739,981870484633411598),(1740,963870386016215063),(1741,75264524642109965081100456),(1742,66526963793945),(1743,1089954680828477532),(1744,8043483057952845250653),(1745,68916815309192502525001821),(1746,98967590600800),(1747,66498447125093785481150608),(1748,132506923532405),(1749,85768014356507),(1750,6862891406993494630427),(1751,963872585039691799),(1752,3947868970543292342289),(1753,70730204065620645653119023),(1754,73148645811492583603830831),(1755,1085495067438088337),(1756,391843957598109727),(1757,136123914136696357036982884273683326713862),(1759,797233352721899662),(1760,94011465785382),(1761,62126769537071),(1763,8412557571358731714695),(1765,14905496164052754554914),(1766,968367938397724810),(1767,134702725259445),(1768,1761376),(1769,1103482526167203899),(1770,25840603807761),(1772,16711065689),(1773,16711983320),(1774,4868293345967603203088656224075916),(1775,1099011913835569335),(1776,66526695325752),(1777,1067480117562171565),(1778,8744693534779314937998),(1780,792729753027199111),(1781,25840603840529),(1782,409860004838105105),(1784,122408203798460336674799682),(1785,73449143430113391803678865),(1787,7896017208799139078230),(1788,1058470171944239243),(1789,100616455266439),(1790,127005875183751),(1791,837770148085809267),(1794,123617129618052973334986786),(1797,64684431138816591129526358),(1798,5903665253400882323595),(1802,14698594390),(1803,129207314636939),(1805,1058470169058599051),(1806,932341891634380939),(1807,20106601885204116591857456178595725346),(1808,70729798237268071574225031),(1809,117570471193471488694116358),(1810,136905574195431),(1811,9187573052624927580329),(1813,8892294512816187367510),(1814,1062978718568915114),(1815,1085496716705767594),(1816,14362034262),(1820,8966135553199758000274),(1821,1035927981732978822),(1824,96768768655375),(1825,579425760714622238660811366566),(1827,1117010365533397084),(1828,117570471175457090184601610),(1829,16617155289764583561958757454873444358),(1830,18943527408703889820046173562302840850),(1831,1085496718316142761),(1832,1085492866334433437),(1833,8523413689380864647334),(1834,7895715429684980613137),(1835,2250768520160596975638),(1836,596756015603432663545757900886),(1837,74961296887361746305032240),(1839,8892393618399221735600),(1841,153824247165813226898073070772647151149090),(1842,1099011914574028978),(1843,75264377063654878309195929),(1844,1098977826827378841),(1845,132506990706864),(1846,53332421509149),(1847,436899197137412125),(1848,270248416590946333),(1849,13724918086023686553650),(1852,62128917282833),(1853,508966138030858257),(1855,7895855044022946725974),(1856,9187564046524983091353),(1857,256735417947381774),(1858,1085495067438227601),(1859,16624574905800796888358939),(1862,481918149437308975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde2568c6c3151d 0xfd427f4ad38306 0x2b6e33986710952 0x11942dd82c70c3d) (w 0x8ec156828c95cf 0x26b45b8875695d7 0x26b44f8875a95f7 0x366407e874e935b)) (q (w 0x12e431649f1896a 0x2cae06586a09613 0x2d0615981f1051d 0x2d9612e8dc31141) (w 0xc125b8c00b1b0d 0x5940c18b0b0c12 0x282e505881c96e7 0x1d225bec25d0f56))) (q (q (w 0x11e44e74b8d8c8a 0x2b1c4ac87491727 0x2da5ccc2d704ba 0x25641824be99946) (w 0x9f2605c7f501b6 0x2b1c3974c65844e 0x2b1e12e8b990212 0x93c0ca85f300f1)) (q (w 0xc14132800901c2 0x1ee25ccc6090d02 0x2e4e498864d1726 0x1eda636c5bf195d) (w 0x1e6c1308cab1cf2 0x2b1c39487bf18da 0xdec5be8b990a4e 0x135c3fa81a311e2)))) (q (q (q (w 0x1b6c0438d5096fb 0x150c20e819b033e 0x24c413286570d02 0x21943eb889904ba) (w 0x4f2636c5470f12 0x195c182898301ae 0x1fd401f867312b2 0x20740848c6c9917)) (q (w 0x288c3164c6d8a8e 0x1e343bb8795191b 0x67c0a58159010e 0x18b44154c8f8336) (w 0x31b464781090972 0x1074326864304ba 0x151c13286810a86 0x1ee2648c9310cae))) (q (q (w 0x32443d58b931612 0x1e6c49886430c9a 0xb5c2a388f106f6 0x2e4e31f87329613) (w 0x2df43d18c91902a 0x9742a381a316e6 0x322c6058b0896fb 0x136426d8b7d035e)) (q (w 0x1df2584c4d70fea 0x329640e8b7d9472 0x1ee4662c64d17dd 0x329451d87ab0e5a) (w 0x2bfc22f844d077e 0x6bc6a584f9011e 0x2dcc605817311e2 0x151c0a1837301b6))))) (q (q (q (q (w 0x2b1e563837a9817 0x2e62652c64d1435 0x1efc5854cd18f7e 0x2b1c668c4fb19a2) (w 0x68c478837b1416 0x1a0266ac25d0a8e 0x340e1328cf794fe 0x322e3fa8c8b0f35)) (q (w 0x344e5858bed1009 0x345e4788d031915 0x348612785f319ed 0x344c182800915fe) (w 0x345c27c8cc51a06 0x344e2a388f106f6 0x38b2645cddb1915 0x16dc2b18aff0be6))) (q (q (w 0x15243268d071436 0x345e4c784f90a8e 0x302c66a8d13035d 0x29fc5cc4cd59612) (w 0xdec668837b0fea 0x1dd2668c7b10346 0x34d63d58d139472 0x151c6058cd519a2)) (q (w 0x68c5c94b099612 0x2e4c3f587809727 0x2c243d18815109e 0x1cf2584c25d0a8e) (w 0x2e4e40f81a30c7e 0x2e4c605c7eb0f15 0x1eb444b8b93903e 0x2c2612e85471612)))) (q (q (q (w 0x248a668c5bf0779 0x93c5b885f315fe 0x1a0433f82650cae 0xddc4af88f11616) (w 0xfc09e492395a6 0x351e25c850e99ab 0x994340819b0a4e 0x33c66a8b7118da)) (q (w 0x257c0a1817301aa 0x1fd42a3837906ee 0x136426d84d71bb6 0x34005817298db) (w 0x2d1e5a385dc9aa3 0x24c432689690f71 0x3540678cd516e2 0xddc4af814302e6))) (q (q (w 0x1eac6ed87f506f2 0x31b43d587750a5a 0x207a636c4d70a8e 0x1eb444b8c0b9816) (w 0x207a636c54718da 0x2dc46818d599476 0x23c41bb87f519aa 0x5cc06780d50286)) (q (w 0x35ce1bc854712be 0x2bfc6ac8d031a41 0x50c47883771ae6 0x1eb2690c37912be) (w 0x31b42a38d211a6a 0x2c265848923035e 0x1b1c636c29d04f1 0x151c4278d218e76)))))) (q (q (q (q (q (w 0x18326b9c25d1a6b 0x6041368d878bca 0x1cfc37c418186f6 0x20c18981b5041a) (w 0xe6413c891304f6 0x5dc1af8181044e 0x191446a418184a6 0x97416888dd0302)) (q (w 0x19cc32182fb05ae 0x2aea136c6750b32 0x18426c7c5fb196e 0x9b4399885b08b2) (w 0x263c12e8d8f11ba 0x9b66b986750b32 0x1cac39f831319e1 0xe6404186b51226))) (q (q (w 0x20c3a38733033e 0x237419e80ef033e 0x350410585bb043a 0x68c4c7825d04da) (w 0x1ee2678c6750b32 0x33c26c9c7ab0c8a 0x190c6c984db09b2 0xb5c17d84d70ce6)) (q (w 0x27ec39e4dbd8a8e 0x36f46e4c8511b8b 0x68c12e85471b26 0x19cc32182fb05ae) (w 0x33c26decb0909ae 0x23d429484c30782 0xcf42aa855101de 0x350453285bb043a)))) (q (q (q (w 0x263c33a8d7304da 0x11645c6426d8346 0x6045a188f58aaa 0x9e404187468303) (w 0x20c13f41818302 0x23740c087331687 0x263c6c7825d05a2 0x23d45a187468303)) (q (w 0x187a5a1c25d11ba 0x190c5a18b8d971e 0x350410e82190ce2 0xcf40ed8d350302) (w 0x263c12e826d025e 0x372417d82d70346 0x2c246de81a304ba 0x19cc3218d928303))) (q (q (w 0x190c47a87b684db 0x1efc340867f0bf2 0x1eac13684fb15fe 0xbec6de81810f5a) (w 0x2c244c7854705ae 0x257c0df41818346 0x60447aca8706ee 0x33f20c0cb091322)) (q (w 0x214308862d08a2 0x2d0e14f8279010e 0x90c2fa8d4b0bc1 0xb046994b8f8a8e) (w 0x2d0c4508cf188ca 0x1664339864304ba 0x21943eb88990cea 0x2d0c4504cfd8a8e))))) (q (q (q (q (w 0x228c67e8d4115ce 0x22643eb8865109e 0xb5c4c7825d0a8e 0x1664339864305f6) (w 0x12e459f4b438cea 0x1844213854d191e 0xb5c14f82790c1a 0x24d259fc4db05f6)) (q (w 0x24d63c0885d0a5a 0x2cfc3c9852d148d 0x1664339864304ba 0x33c417d84d70cea) (w 0x30a2523c2fb126a 0xbec49a819b167e 0x19d42cc86730c86 0x297c5a3493589ae))) (q (q (w 0x33540778934967f 0x2d0c5238d4115ce 0x195c4c1898f04ba 0x136426d84d70ce6) (w 0x225c32288b0926b 0x135c3398643126a 0x291e17d82d70a8e 0x113407784991829)) (q (w 0x113c0cd8003011e 0x352c2aa814302e6 0x151c2a48d0306f6 0x15440bc819a8933) (w 0x2b9c66a8b6501de 0x26444c784991a82 0x260c33a85470f12 0x151c42786730cae)))) (q (q (q (w 0x15442938b228933 0xe2429788f89687 0x154422a84510716 0x2b9c4508b650aaa) (w 0x22645a18d410416 0x151c3c488650fae 0x126427d84f9131e 0x6bc2a38897109e)) (q (w 0x14b432287948933 0xbec16b8b438aa2 0x2d0a5b2c6730c86 0x17fc2a14c158c86) (w 0x2d0c321867d0cfe 0x17cc57f4b438a8e 0x2b9c60a8c3e9853 0xb5c4c78d411af2))) (q (q (w 0x13e45a1833d05f6 0xbec16b8b65025e 0x2d965a686729687 0x305617d88b105ae) (w 0x2d362ff8b4d0cf9 0x358c3ee840914ad 0x117c5a6833d1af2 0x3bc60a84fb15fe)) (q (w 0x11e45e8807d0336 0x2d0c3c588b1130a 0x263c2a38a470932 0xb5c0c081af1322) (w 0x9b224ccb0905f6 0x1eac3ba852d14ea 0xb5c17d84990f5a 0x23d40c08b090a8e))))))) (q (q (q (q (q (q (w 0xef20c0cb091322 0x291e3df84999566 0x11c423c893910b9 0x2c260f2827e9273) (w 0x2dcc5a1cc6506f5 0x20c13c8083053a 0x9740d18739053a 0x2147248956969b)) (q (w 0x14445e88493083e 0x154c2a883e30a1e 0x2dce0a5852d0336 0x30563e9888910c6) (w 0x1ea42a38885110e 0x323e2a4881b0f0e 0x124c20f808719d1 0x143c2888bd108fe))) (q (q (w 0x14b42a9855107c6 0x33c64498ce98296 0x2d343c38c8f05f6 0x1f4c444886304ba) (w 0x21343d48547110a 0x2d362a48181110e 0x206c12e8c150f51 0x1e1c2a38549110a)) (q (w 0x15244438923191f 0x33f64af893c9247 0x2d344918991150e 0x27020c0c5490302) (w 0x229440e884f0692 0x20c3a549238f56 0x424197819f0692 0xd4412b81c49383)))) (q (q (q (w 0x266c13e86d906aa 0xe64295852908ae 0x20b414e85510aaa 0x205c3978a0f129e) (w 0x15244e088210f82 0x97464882d704ba 0x1eec2f387289383 0x1e8c648c79f169b)) (q (w 0xb5c49181a31382 0x27062a3825d0302 0xcbc0a583490f2d 0xb5c681c1090336) (w 0xd441c581c49a67 0xa7c489839906aa 0xb04163879a9a6b 0x34cc4a78b7c9ae7))) (q (q (w 0x1fac40a4d338a92 0x34ce6998dbd8f02 0x375e3ba84dd1471 0x27046998de78f76) (w 0xb5c0c085471246 0x2706690825c9247 0x348646b85ed11a5 0x1d22699c9fb0e95)) (q (w 0x21c042872b191a 0x2e5c5ce4c8d8106 0x67439a872b020e 0x3234636819f04f2) (w 0x19941a8856b07ca 0x14ac33f86430cd2 0x13742a885550a4e 0x9744e08d33191b))))) (q (q (q (q (w 0x11e45b685509bdf 0x217c42e8df589ba 0x37d43dc4e01909e 0x38046f787bb0f56) (w 0x1bbc22d4def8346 0xf9436c83af1a6a 0x14c433f86430cca 0x15442aa85270a5e)) (q (w 0x21943eb8899075f 0x28c2a388a509ba 0x104c2f046ef84ba 0x151c37787889a6b) (w 0x1e5c67488d88ddf 0x37d643788c30fe2 0x22dc43487e519d1 0x1cb2434c8d10f22))) (q (q (w 0x104c22688b7877e 0x3684227807d0f2a 0x15442aa82790a5a 0xa7c3c948d18a8e) (w 0x277c2a888d10a5a 0xbe45fe85ed1a82 0x15d417d8df509ba 0xf742ac8b8491a3)) (q (w 0x1e5423c872d0c5e 0x14ac29487830f1a 0x21a42a885550a5a 0x21a44688c4090d3) (w 0x9743778df509ba 0x1bbe17d82ed05ae 0x213c3c08ce910b9 0x1bbc42987c91092)))) (q (q (q (w 0xbec6f781af04ba 0x151c0c082d71246 0x1eec6eb87aa8ddf 0xbec6f786ef170b) (w 0x6042a382d71246 0x248e26e891e8ddf 0x17943a58e7b1a41 0x1d2448f88d49b43)) (q (w 0x1cbc22c88289baf 0x368426e89bb0aaa 0x1ccc491885a9b43 0x23746d08def90be) (w 0x99412785c90bda 0x2b4c340837712be 0x67a46ec25d0346 0xe6a6d0c9bb0d86))) (q (q (w 0xd246dc8ad195a2 0x229440e884f1c03 0x2dcc3cb4e038f56 0x230c3f8882d0f76) (w 0x1be2703c25d10de 0x340c14c82950622 0xd244dd8669072e 0x13743f587770f1a)) (q (w 0x137468984dd16fa 0x2df612e835f1c0e 0x380c5be8dbd0f45 0x1bbc0c0854711ba) (w 0x1eac0d189c091bb 0x22641d7825c9383 0x1e24681c8650fae 0x34d26dec0a30a8e)))))) (q (q (q (q (q (w 0x36f40d74d358496 0x229442784dd1382 0x270646e81810a8e 0x1ae2699cd330f75) (w 0x13746eb8dbd923a 0x175c71c8def1a66 0x594132824f0bda 0xde41bb895f0d02)) (q (w 0x2b4e12e81a315a6 0x34ce2a88d470335 0x375e0a58d478a5a 0x19f26f7c7bb0f2e) (w 0x52c6994e079b9e 0x383e28384c09c13 0x1374708c5510336 0x3bc689c4dd1a26))) (q (q (w 0x27045698def0676 0x151c2a486ef11ba 0x68c6e246ef8302 0x2db428748dd84ba) (w 0x22c4569c4791383 0x261444b82d705f6 0x66a5b6c5470f5a 0x24740cd4dc581de)) (q (w 0x2db64c28b6d1bdf 0x214444b8b9311ba 0x9742a386ef0f5a 0x23762f387388ddf) (w 0x11443694b93909a 0x38665b987869c27 0x218c40d8b930346 0x1ea444a87d31112)))) (q (q (q (w 0x1bbc4438547110a 0x6062a4825d0302 0x1ea442689fb0e71 0x6042a4825d0dde) (w 0x4540888cfc9727 0x224c17d833b0a92 0x2e4c0d1878719d2 0x221c44287a90302)) (q (w 0x1bbc43188890fa6 0x6062a4854704ba 0x5b45858b9906f1 0x1bbe0d78ba30a7a) (w 0x256427d894b0c11 0x9945874b938aea 0x93c5e74b0f83a6 0x19641828b998012))) (q (q (w 0x322a67ecb0f18f6 0x17e42fd8e2995fe 0x15d40d18b9319fa 0x17d42f98e289c5b) (w 0x152c0d185751c5a 0x1045f44e29896a 0x149c4a5826104c6 0x2fa60ea868106f6)) (q (w 0x252c292840b1731 0x322c27d898f15fe 0x5bc06f80a117d2 0x29f418280050012) (w 0x1bbc0d18e29100a 0x2860c084b50a96 0x34f406fc7e306ed 0x321c11080b68fc7))))) (q (q (q (q (w 0x335433a89430052 0x195c0768aff007e 0x34b4585867f16e2 0xde44af851902de) (w 0x15d425a854b06ee 0x68c3f185f31a7a 0x60425a854b0dde 0x14641bc46ef8142)) (q (w 0x399453947e38d02 0xb1c30d4b998c9a 0x230445a4be98b76 0x34fc5b885de916b) (w 0x28437787e2990f 0x21d40c084b50a96 0x399c50d40a18302 0x19cc68384f90b6e))) (q (q (w 0x15d432682f50f36 0x2bfc3fa83048ddf 0x33f412785f90012 0x322e353857506f6) (w 0x8ba66aca350aa5 0x2cd413086570606 0x322a181c6a706f6 0x322e18186ef0bda)) (q (w 0x33f625a81810a95 0x34da5f4ce8117d1 0x252a181c3030a32 0x38a658587f509f6) (w 0x38b63a583490e5d 0x149403485d9049d 0xde434087230d4e 0x2e8c29e816d0cfe)))) (q (q (q (w 0x36866d083309c67 0x38044414e358692 0x38f63d38e379032 0x20b43dd859f0f2d) (w 0x38fe1a483968b3f 0xfc16385b30449 0xccc69281db185e 0x30be41682d705ea)) (q (w 0x19a4722c9d50aa1 0x39862de861e9cbb 0x1c8e33f87230a49 0x6040508e3d1095) (w 0x1a42ec84188143 0x182434089dd0a4a 0x2e8c29e816d0cfe 0x179460286748833))) (q (q (w 0x6f40b885249747 0x10c4176879b03ee 0xcf44a584910bfe 0x13ec27c8aff0676) (w 0xa7c5c98ba3025e 0x12464c8898f096a 0xc0c2f68d4101bd 0x263c248887f17d2)) (q (w 0x2774292430384ba 0x27762df8b508923 0x350408a824117b5 0x19d402085bf027a) (w 0x3b44c78aff077a 0x146429c84af06f6 0x1064340867d0fc6 0x14e640284b51322)))))))) (q (q (q (q (q (q (q (w 0x2c5d1c1bd0671 0xc0c29c4c05800e 0x263c08a8dc68607 0x6bc181884a8a73) (w 0x152c05089910832 0x3102181c181096a 0xde43cd82fb0d4e 0x341405b4dc791e2)) (q (w 0xecc23581c10072 0x17fc13489110cbe 0x99469b8d3d04d6 0x1a0433f899103a6) (w 0x1e1426e83ae8cbf 0x220c43087cf10ee 0x252c23480b6875f 0x38cc1d7825c9ccb))) (q (q (w 0x60442583af8146 0x33f41818e33035e 0x14640b8865e9ccf 0x197e0e981cd1b8e) (w 0xf2439182c71cc9 0x92c034805b00c2 0x257c0b882fb06f6 0x369401f89df0fba)) (q (w 0x4ac19047239152 0x1c8c17689990676 0x60473389910cbe 0xc0c71981af0142) (w 0x137472e40a199fa 0x197e0e68dc68607 0x1c8e1bd824b0791 0x1f3c43b8b730f09)))) (q (q (q (w 0x36243d3881910c2 0x33c25980ec99fb 0x399631985e2819f 0x5ca733c4b31305) (w 0x52c4504e7580be 0x3a0c13f4e778f26 0x39f614e899b1cf7 0x1e9c40c884b0e6e)) (q (w 0x1be2741c25d1842 0x6047414e8984ae 0x1bee44c86fa9d07 0x9f41aa83511d11) (w 0x3692745c99b0732 0x3a064548e810bf6 0x150a67ec1a319f9 0x195c747c61d08ce))) (q (q (w 0x34dc59a85fb0582 0x22ec67488d49d23 0x21ac3db88a10fd2 0x35441bf4e938f26) (w 0x33f44384d5196e2 0x397c69b4cfd90ea 0xdea72fc5fb0582 0x14bc36d4e95849e)) (q (w 0x12bc747452f8a62 0xb0459a85fb1a6e 0x97467e8e828a63 0x21c267ec0a10302) (w 0xcf2050c0a10302 0x76c1404bd397a6 0x31b43d34e83844e 0x3a3e12e8c210e6e))))) (q (q (q (q (w 0x33f2745c29d1d15 0x60442581811d1e 0x220417d8d309d1f 0x36243d3878519d2) (w 0x21d443087cf10ee 0xcf274bc1a304ba 0x3a5a4c5c2c71316 0x3a3c67e80a10302)) (q (w 0x6060ad8d328143 0x1cc2505c5471415 0x283c041810911ce 0x2a3c4094a0f84ba) (w 0x9745058a0f1202 0x33f60508a0f808a 0x42c747c3291b75 0x11e417089cf0206))) (q (q (w 0x266c37b855d0f72 0x1e8414e83990702 0x1ebc3d887ab0e52 0x33f43cf87990f4a) (w 0x284022825d035e 0x2dcc3bf46f78a8e 0x1f14418883b106e 0x4245154cfd9026)) (q (w 0x3a6640e87891d2f 0x56c2968a3b0ef9 0x97467e8e990302 0x245c41c4cfd8a8e) (w 0x11467e881f112e 0x19343dc4cfd8a8e 0x14b41b68af505c2 0x1dd43d08dab070a)))) (q (q (q (w 0x33f43d6879f0f56 0x2842a386f70346 0x20646108a8e8def 0x1e9c74cc04515eb) (w 0x3a6e050825d0dee 0x42474ecc250335 0x1edc65584a09d3f 0xe64750c293053e)) (q (w 0x206474f8775070a 0x68c12e8e9f9066 0x28402286f71d36 0x1e8431f87308def) (w 0x375439d4e9b9026 0x151c08489171d47 0x37b43974b4d969a 0x151c5a6881d0f3e))) (q (q (w 0x11437b825d1d36 0x3a646484b4d8142 0x1bdc050825d169a 0x239c3f5877e969b) (w 0x324608485471c06 0x351a74cc917112d 0x1df440e8d4782b6 0x114648881f1026)) (q (w 0xe1471f4c918a8e 0x1dd43dd879f0f42 0x395c1cb4c919922 0x324471e80449caf) (w 0x28437b8b4d0346 0x205431f87a28def 0x1bdc022873304ba 0x214c5b94b4d8142)))))) (q (q (q (q (q (w 0x212a648c8490f92 0x324474dc84f0a8e 0x68c3c087a3102a 0x97437b8851169a) (w 0x67c0778bd28def 0x1e84648c083169b 0x97437b8731053a 0x31a47044ea58142)) (q (w 0x1142a388371d4f 0x68c3d088330efe 0x2c2a752c0a11d4a 0xd843164ea98a4e) (w 0x11e466781db04f6 0x1d241b0c6430cb2 0x3aae1cc86090cfe 0x19d433985b91b21))) (q (q (w 0xb5c1b84d91931e 0x9cc6c8812f0676 0x149c755829313d6 0x20c363815b0302) (w 0x263c2ae4eab84ba 0xa74480873a9d5b 0x11412e8eab169a 0x151c75286f70142)) (q (w 0x3abe16b836c9d57 0x228450e8ae714b6 0x974149829f17ce 0xe140a48ced0a8e) (w 0x1e52758c5470f12 0xe64304867f06c2 0xb5c118837086c3 0x3cc50e8a5b0f22)))) (q (q (q (w 0xa7c3c9846515ce 0x149c29683610526 0xd86758815b0302 0x11412e8eab0346) (w 0x3aae75286f70142 0x33ba758cc211699 0x27ac6c884fb0ff6 0x6bc29e8eb10526)) (q (w 0x1bdc755825d0a96 0x33be67687848ff7 0x1e14612838506dd 0x30940ce4d9184e6) (w 0x36466778d911d67 0x97475587fb0346 0x154a3fdcea50142 0x2c7e22c8cdd163e))) (q (q (w 0x2c7c3db8d8f0941 0x33764c781af0e52 0x68c6c7cced0ee9 0x1e1266ecea119ba) (w 0x1e9a755c87302a2 0x97475287fb19ba 0x337614e8c908ff7 0x2bfc3fa4ea58e7a)) (q (w 0x22bc30e8e810bf2 0xe641498beb053e 0x3a940d1878b070a 0x20e437b898f04ba) (w 0x1fec43a80a10ff6 0x3a2a3fdc7fb0f5a 0x1cc40d7808302ee 0x3ad641d87c504ba))))) (q (q (q (q (w 0x68c753cea70efd 0x11442388371d6a 0x3ad62a387fb0142 0x1d2a75bc6c71699) (w 0x1cfc47c4eb99bda 0x11541aa87350e56 0x13742aa8669123e 0xe0c33f86431d72)) (q (w 0x14a429585270702 0x36c469048f98302 0x1cfc6dd4db18e96 0x37b40ed87350e56) (w 0x3bc0838101067a 0x1374334819b06aa 0x19fc34086431b62 0x149c1cc838111f2))) (q (q (w 0x23e675b815b0302 0xa6c1b783811739 0x66c080890104e6 0x1cac39f873b02b6) (w 0x23e647c829d0e6a 0x2b526d8cced0f11 0xe0c480839b0536 0x66c1cc81010702)) (q (w 0x1e0c3c687770f2e 0x36c40ad81810a5a 0x227c118836e95ab 0xe140a4861d0bda) (w 0x151c3c48be71142 0xdba5f3c29f0526 0x1664118866b0726 0x11940798db70f22)))) (q (q (q (w 0x14b43cb879309ba 0xa7c5f3815b0302 0x23e40d18ad50526 0x284022825d1d6a) (w 0x36c62a387fb0dee 0xe1475aceaf1bdd 0x68c75cc78b1d6f 0x225c0ad8ded0e7a)) (q (w 0x9742a38db11072 0x39726d8c6f70142 0xa7439b4ebb8726 0x1bdc6d88ebd9d62) (w 0xd9413e46f784ba 0xc0c3cb4365833a 0xdba75fc3850726 0x21f2760c273184a))) (q (q (w 0x1992761c87f01e6 0x3aca762c56f0ad6 0x68c6778ebf1d82 0x11412e88330dee) (w 0x21d46d887fb0142 0xe0c0e246f79b62 0x1b641a8835519df 0xa7422b899b0732)) (q (w 0x14a43ba81a30e52 0x15542a884250a5a 0x1e643d287af09ba 0x151c3d587bb0f42) (w 0x1fec050804504ba 0x1eb437b87a70dee 0x2d546d244578dee 0x2ae457f46f79d02))))))) (q (q (q (q (q (q (w 0x119437b86590fea 0x86430d46f797d2 0x213c6f687328ff7 0x351c3c04ab98a8e) (w 0x151c4278ab90346 0x2144022825d1096 0x1e8c0508457105e 0x3554667445788ae)) (q (w 0x2d562a488329573 0x152461089011b11 0x115c050825d16aa 0x2f42148e4a9aab) (w 0x239c2a98551093a 0xe14296817b02fa 0x21dc6c48eab0f0a 0x21c04288610f9e))) (q (q (w 0x20cc6cb85450a92 0x15142a480a104ba 0x21d46aa81a308ae 0x1e9a050c4570a92) (w 0x115c05080bd8a92 0x5ee7578d308143 0x115c2a480a11095 0x38e44af81c28143)) (q (w 0x25520bec2fb1abe 0x42440e44299042 0x50c5a14457910a 0x50c14e8b42893b) (w 0x18624aac083033a 0x16bc64584fb1662 0x1d0c1a58747158e 0xd040f283990d1a)))) (q (q (q (w 0xcbc19986cd068a 0x1a1438482d7044e 0x5545cb837906f6 0x1cec330819b0286) (w 0x1cfc39587350e82 0x255439c872f0212 0x67c12e8085010e 0x255439c872f0212)) (q (w 0x3bc5c346cd84ba 0x1d0623c819b1a66 0xde435c82d7137d 0x11e43a081430332) (w 0x3a0c1bd49558e76 0x6740778143067a 0x5f43a48955033e 0x1b3466e87391322))) (q (q (w 0x39f2366c54704ba 0x3a2c41649bf8106 0xd7c4df88210f82 0x39724dfc08302ee) (w 0x1d2c563c4dd0692 0x26fe4df87390e5e 0x974041829d169a 0x1d045558c8c9687)) (q (w 0x1d2c4c8817d0e92 0x26fc5a187390e76 0x1b3612e85470d9a 0x10624dfca8f1031) (w 0x21c457a8e331322 0x1b3612e86cd0a96 0x2d0e0418a8f1039 0x18fc5c3cbd10ef9))))) (q (q (q (q (w 0x1b3412e80831686 0x2dcc393463f8a8e 0x1cd4395873f0e5e 0x97431f872b8e76) (w 0x1b3464785470d9a 0x18fc57a88708c7f 0x337412e463f84ba 0x25645d88dde8e6b)) (q (w 0x375c393473f8c9a 0x151c39a87390e76 0x308463687368e6b 0x974366863f0e6a) (w 0xddc69e8b708c7f 0x1b34587879a8d9b 0x242413d46cd91e2 0x2cac61147358336))) (q (q (w 0x79414f8734961f 0x3241398e869657 0xd7c0cd87350d42 0x115c0f28085010e) (w 0x1f5c432881d04ba 0x2c425a1c1770a8e 0x329c3668c870486 0x114438284c498db)) (q (w 0x66c2a986a10196 0x21943eb889902ee 0x29046f28d3e8d43 0x1a8445084651b36) (w 0x1fd45a1889d14ca 0x154426d84d909ae 0x97403e8087010a 0x2a3c2a3845706be)))) (q (q (q (w 0x36ea350c547103a 0xe6451d83330192 0x244c1a28341053e 0x135c2a681ba8e0b) (w 0x1f5c44c87048377 0x1b32382c1e510ca 0x2c2c366c6810c12 0x1c144508ae71687)) (q (w 0x151c40e8527010e 0x29943664705833e 0x151c44e84d70fea 0x2c3e587819a8d9b) (w 0xd7c04380850d9a 0x207443287d702ee 0x2074547825d0a8e 0x97438285270a8e))) (q (q (w 0x1a862a384570d42 0x384a366c1e50e69 0x136c699855302aa 0x1f04410870589b2) (w 0x21c5958551102e 0x15f43144c8b810a 0x179432184790e6a 0x1824340867f1056)) (q (w 0xa7c64585271656 0x11542aa457d833e 0x14a436d8b2b89b6 0x6643488d330a56) (w 0x20840838101010a 0x322e08488170f82 0x15f4645849d0339 0xb0405c457d853e)))))) (q (q (q (q (q (w 0x50c55483328173 0x32360f28aa98336 0x50c647cac30ce5 0x20ac35c8d3309ae) (w 0x2e7c388cea90e22 0x20a42328ae70172 0x67c2be807d191a 0x11345ba8b0a991b)) (q (w 0x4dc27d803907b2 0x2e45cf80e50276 0x1aca1ecc4651046 0x18746db830b0d4e) (w 0x12745cb8293173a 0x205c3e08821020e 0x674084882908ca 0xf6403e87c302ca))) (q (q (w 0x3bc084882915ce 0xf662bc857d191a 0x1b2c383834b0719 0x77435a86850682) (w 0xe640aa81b515a2 0x21c1af819b0e6a 0x31b224ec29f010a 0x15f64788a650fea)) (q (w 0xf640bb86610939 0x8341ad46cb84ba 0x2e5c48986c90626 0xa7c0cd87350732) (w 0x1b2c3e0881706b7 0x9740438661024a 0x10744ee879a8d93 0x116c3fa86750ce6)))) (q (q (q (w 0x15442a984d709b6 0x384182441d931e 0x10742938b0b0322 0xe341bc82531d5a) (w 0xe641a086cf0dda 0x1b0c5688b970d0a 0x55435a8aa9036a 0x28c1af819b0286)) (q (w 0x974042808702ee 0x2e43888d3e871b 0x20942328ae71b36 0x1f4364838d1052) (w 0x67c12e86a107b2 0x28a42eb855e871b 0x2e469f8e250ca2 0x11945738d9b1482))) (q (q (w 0x209403e8c8b1052 0x107612e83d90212 0xc4c10682570851 0xe641cd827f04fa) (w 0x119450e44298f82 0x10a4149829f1052 0xe340848825083a 0x198412e812507b2)) (q (w 0xd040e2438d8d42 0x77448987090696 0x66c39a8b9703ca 0x3a3a1ecc29f0732) (w 0x3fc4898341068a 0xf6614f83d90732 0x634339843b15fd 0x10760728ac30322))))) (q (q (q (q (w 0x66c0e580ef149d 0x10740a1816902ca 0x2b9c05c87d501ca 0x19841ec889108ca) (w 0x1f4c445888910c6 0x21c03e8547110a 0x18720e5c81b04ba 0x2b9c13887d50d4e)) (q (w 0x50c448841d08ca 0x67c082819d07b2 0x222c44488630cc2 0x72c2a388850fa6) (w 0x72e12e838d1036 0x42439a870d1b71 0xd041c5868c84e3 0x1b0c56881dd0732))) (q (q (w 0x51414d868504e2 0x42404280870336 0x256427c8cc4828b 0x21940a287888717) (w 0x9742a388990fae 0x42439a825c871b 0x28ec0a5849c87b3 0x97414f83d903ca)) (q (w 0x9c21ecc1090cc2 0x1e0c3c687770536 0x97451d814b02aa 0x10ee32c8e248853) (w 0x366c5208de51a7e 0x39dc3c7846515ce 0x10a40f28a3b0296 0x974050838d07b2)))) (q (q (q (w 0x1df21c6c07d0a8e 0x151c1c6881d1bae 0x2840e58a8f071b 0x2e1c40e43d98c7e) (w 0x72c2a3838d07b2 0x1e1a1c6c0a10c7e 0x206c2a38885182a 0x97405081cb071a)) (q (w 0x137458741cb8c7e 0xd7c3eb8865114a 0xe3608481770a8e 0x4244dd86cd0939) (w 0x30bc46c43d9853e 0xf1c262847906f2 0x1a4413886e103ca 0x66c0a18155172e))) (q (q (w 0x21bc04280870212 0x119405c87f11186 0x1f426e84db11ae 0x1542138c17707b2) (w 0xf66084819b0902 0x21c042838d04e2 0x9c6084819f04ba 0x288c34881010981)) (q (w 0x190c33283e50db6 0x149c29585290cfe 0x2141c6c5510aaa 0x208412e80870853) (w 0x151c40e88170f82 0x6740ac838c8903 0x12041c6c19f020e 0x205c40e894f105a))))))))) (q (q (q (q (q (q (q (q (w 0x28413888210f82 0x9c60e585470c7e 0x14ac2a9841f0a21 0x12765cb819c8903) (w 0x16641cb85e90df1 0xa5414c88911b6e 0x251c1cd8293053e 0x9c444487d3112a)) (q (w 0x18fc1af825d02ee 0x2df470142718396 0x386440d45e98a8e 0x218c44487d3110a) (w 0x151c0e582710bd2 0x1a0c20c41cb84ba 0x512138c16d0a7a 0x1e1443b87cf10c2))) (q (q (w 0x28412e881904e2 0x5160e5854b10e2 0x38a472f8be91b15 0x5140cf427190f2) (w 0x72c40c88710212 0x5160e588711c7a 0xbec6af81c31c71 0x2bfc22f80b48397)) (q (w 0x45429c813f00ea 0x1c5229cc98f0072 0x50c1af893f0e82 0x24c29c45e982d2) (w 0x5a42f4893c8a73 0x6643a046a19322 0x1c543ec871706b6 0x21c19186d10366)))) (q (q (q (w 0x377423187be86b7 0x1bc12081930d93 0xdec2a3825d06b6 0x2e43cd435b80fa) (w 0xd6c365c46515ce 0xbb44c7866100fa 0x97409283ed06f2 0x264429c837b044e)) (q (w 0x64c36586c886b7 0x24f4037808f0482 0xde41bd82ed06b6 0x264475685390d42) (w 0x38243ca435b931e 0x24d448e43ed9146 0x3772350c5510336 0x1a042aa844f1bca))) (q (q (w 0x97414f86030376 0x50c35081bb8a4e 0x151c0b98059011e 0x2b9c00546c99322) (w 0x149c58589151d22 0x50c0b986a10d92 0x263c4c885470142 0x154449a83788d43)) (q (w 0x1a9c02d8d2c8d93 0x1f41bd86810376 0x149c12e829f169a 0x2b9c6d141bb8d92) (w 0x149c48a8b0b1d22 0x151c05081bb0d92 0x1e1a0ddc6a1131e 0x22243e9888519d2))))) (q (q (q (q (w 0x6ec350c89310c6 0x2844c8835b0e7e 0x151c0a2863f04ba 0x24c1018c488377) (w 0x382a1adc039022a 0x151c0e546c982d2 0x2d2366c16502d2 0x135c0c28555089e)) (q (w 0x454049813f026e 0x5942f486cf8072 0x17a436786c88bd3 0x1d40c945e98d9a) (w 0xe340cc86b88d9b 0x6cc37e84dd0e82 0x1c843ec87150da2 0x1c8c23280b48d9f))) (q (q (w 0x24f2376c06f011e 0xbec17c86ed0d9e 0x197c1bc803f13be 0x151c2f48b171b8e) (w 0xc00281728bd3 0x1b3e6a0895e8cbf 0x23ec10383670335 0x31046f2844308c6)) (q (w 0x74c5c7855f0a62 0x316c32f81430d9e 0x35ba1b3c08f0a8e 0x8842ca85650bc6) (w 0x2cc23284430432 0xd9c0e7803f016a 0x19402c806702fa 0x151c4c88173011e)))) (q (q (q (w 0x18fc0a281bb0bd2 0x12b44c140598142 0x2a1c1b3c13f026e 0x33a2367c039022a) (w 0x1c5436881b30dfa 0x6ce0e5871f0fb2 0x340a368cd4106f1 0x28c3c488a509ba)) (q (w 0x3bc4f788688ddb 0x1bb46fa8d1309ba 0x234437646fd84ba 0x1bf469a824b06fe) (w 0x1b3c0d98a090d42 0x151c2f4825d1322 0x1a863cd8d508bd3 0x2840dd80590bd1))) (q (q (w 0x2ca02cc1450c7e 0x6ee1bd807504c2 0x2c5c1bd82411b15 0x34140dd80068bd3) (w 0x6ee58b803913be 0x38cc1bc82f90831 0x5bc3e846ed82da 0xb3405946fd82e2)) (q (w 0x358452d8e250262 0x16c03081cf0ce6 0x74c1768dcf06fe 0xbec5c98b98859b) (w 0x19c420684908e0f 0x35a4110894b08d6 0x2d32206c0b50166 0x2d2c578446b80fa)))))) (q (q (q (q (q (w 0x11ac206807115fe 0x362c14f803f0e0e 0xb341388c7110fe 0x26443e886fd10f2) (w 0x5142a586ed0d9e 0x164050825d0c7e 0x152c31f8871075e 0x98c0c6405980b2)) (q (w 0xc743cd407186f6 0xcf40128366828b 0x5d2138c115150e 0x2e2166c003000a) (w 0x2c0ba40b988ca 0x29fc09a4367801a 0x1d426b8aff08be 0x117c6f2843e826b))) (q (q (w 0x3844bd83bd195a 0x4fc09d804101ce 0xb344a18075026a 0x1f40ce40e7931e) (w 0x3772073c14301ce 0x2bfc0ba845f011e 0x4dc09f80e1030a 0x39c1b38ae7007e)) (q (w 0x39e4c782cd1286 0x2bfc020865b0ce5 0x56c40941359962 0x39e2a380e6830b) (w 0x196409a85410cfd 0x283c47880e7026b 0x2d4014812281cf 0x1efc57f8041027e)))) (q (q (q (w 0x3843df84630a82 0x75403a818d0326 0x4fc0038122875f 0x195c1de80410b7e) (w 0x103657f86750ce6 0x377403e8a8f0f85 0x11ae022840d00ee 0x2bfc3df8077031d)) (q (w 0x3401f814109f6 0x2d2a235c46b01c2 0x118c22f83bd15fe 0x42447387d888bf) (w 0x2e7c006800b000e 0x117c2358ae7186a 0xebc0228547026a 0x602073ca0f01ce))) (q (q (w 0x250441e889b0a4e 0x39e022854701ce 0x10321d7c1430335 0x6440c980e100ee) (w 0x4d408483af0d9a 0x21e440c853d15ea 0x97405080e70a96 0x502073c059008a)) (q (w 0x63c01f807715fe 0x295a03bc0e1001a 0x5d4656840d80be 0x246a231c547059a) (w 0x1e6c52d446b81b6 0x12464c7810d0b7e 0x4fa31fc0e5026d 0x4341fc8a5b066a))))) (q (q (q (q (w 0x19d43398657077a 0x2c1232dc98f15fe 0x196c66746cd8a82 0x74c0e686cd1d5a) (w 0x19cc2488b508d9f 0x263c57f87f50cea 0x256410e8cce8923 0xc1c6f746ed8cea)) (q (w 0x263c1b386ed1a2e 0x11ac0ba80650286 0x39466b41758a8e 0x2c00381bc86cf) (w 0x263c4ac86ed199e 0x1c1e3cd8c0488d7 0xcf4183821d1a0d 0x1cc0c7812d0676))) (q (q (w 0x11ac38389df038e 0x4da039c541131e 0x444006833d0436 0x5d4096c07301c2) (w 0x1b3c248854106ce 0x1dc039446b931e 0x12442a0817500e7 0x11ac367898f026a)) (q (w 0x5ac0b387d080ef 0x4d46c589df00e6 0x14f436784911d7a 0x97405080770a96) (w 0x1ce073898f00b2 0xcf400380250c7d 0x2e8a03bc11513be 0x5ac0b380e78382)))) (q (q (q (w 0x4b64c7812c82eb 0x5d4096813506cd 0x263c367849100ee 0x1cc67e40778a7a) (w 0x11412e8e9f00b2 0x2f4209ac07300b2 0x20dc3bf81758106 0x337439343678e62)) (q (w 0x351c393446b870a 0xd9c23589e10e76 0x20da235c54704ba 0x151c23583611d4e) (w 0x3644419436184ba 0x974039813506c2 0x2682039c059008a 0x3a1c35a88990fae))) (q (q (w 0x21413a827302b6 0x4240cf819b010e 0x211a09ac299052a 0x2292139c8131c02) (w 0x4d40cd89bb02b6 0x10a40ce41358212 0x20740ad819b020e 0x1f0440b894f105a)) (q (w 0x151c13981351042 0x220a09ac04504ba 0x4d471b42739c6a 0x1bc422d4135808a) (w 0x51433f43618dae 0xcf40ed8dba8853 0x1f141cd835106aa 0x9741cc883b1062))))))) (q (q (q (q (q (q (w 0x3844080810701de 0x116e2a3883709ba 0xc2c5ce829b0719 0x262c30e85fb186a) (w 0xa74421873108ca 0x40422d8293053e 0x211c26e8e1101de 0x1f14418883b106e)) (q (w 0x34821c6c25d0a8e 0x834306827b135e 0x1a044bb85e5042e 0xe641c183810736) (w 0x149c191812504ba 0x116e2a388a50302 0x4041c081df1201 0x26bc0ad819b06de))) (q (q (w 0x235c232861d1a42 0x229422d8293053e 0x23e443788c30fe2 0x2d8a0efc25d0a8e) (w 0x2e8437d86e1092a 0x1554244842508aa 0x1f5c44c84dd0aa2 0x2264191827710ca)) (q (w 0x174213bc8650fae 0x21437282310806 0x17b45a686a9113e 0xe6c302868106aa) (w 0x149c21283830702 0x22642a885550732 0x5dc13b88a10fae 0x151c26e825d15aa)))) (q (q (q (w 0x2e7437a853284ef 0x19943358315093e 0x16642a88555084a 0x2f9c45081771b6e) (w 0x1f5c13b8293053e 0x9742a388f91132 0x86405d427789ba 0x379418e879b007e)) (q (w 0x19fc340833b067a 0x240403e83159282 0x155429380ef089e 0x137413b81811c22) (w 0x151c1c688f903be 0x4d4022825d0142 0x1a3a0efc05900e6 0x41c080833d1252))) (q (q (w 0x9de0ce819f01de 0x388c1c6c1010335 0x1f3c43080870536 0xd5434681c5169a) (w 0x1f3c1c183810736 0x116e12e839910ee 0x9dc1b780c90535 0x3b0c5ce82311d1a)) (q (w 0x15541cb844f06a2 0x218414f829309ba 0x137475d88770f9e 0x77c419888308b6) (w 0x1640228073026a 0x16ec43f405984ba 0x94c12f8d8b1856 0xd0449b86f90b32))))) (q (q (q (q (w 0x36245b9839b068a 0x152443b87cf10c2 0x13dc1af825d0fea 0xe6402c85491032) (w 0x2fa47288d8a80e7 0x1cdc5b987850fea 0xa4c14f829d10fe 0x376c12e881900e6)) (q (w 0x362443b87cf10c2 0x1ce02c854909ee 0x399c3e881690bd1 0x24dc339821d004a) (w 0xcec09f813b1322 0x2840398119067a 0x1ce02c84f70a92 0x4d613981050939))) (q (q (w 0x1640efc5491105 0xc3c35f407380e6 0xd241cb82750df2 0x26ec14c829516e6) (w 0xcb427385a884e7 0xc641878e5d0cce 0x9cc09a8709173a 0x26ec1cb829f0532)) (q (w 0x21dc3e788610cc2 0x3a22139c35f0692 0x76c440827b19d2 0xd54698833d05f6) (w 0x36241af839b06a2 0x152443b87cf10c2 0x14c213ac3990232 0x2c6c6b0445b9ca2)))) (q (q (q (w 0x21e472e84d708b6 0x21fc14982731032 0xe4c14e8737053e 0x66c06389c088b7) (w 0xbec5cb868f1102 0xd446988b9d05ae 0x1f3c4308d89072e 0x21c042854910ee)) (q (w 0x674484828088d7 0x116c19e81db08d6 0x9cc40c811904ea 0x9742a285491b12) (w 0x1ce02c80730142 0x8740128c1309a9 0x19cc19e813f197e 0xe6a139c9371a62))) (q (q (w 0x39245ca868d068a 0x218404282758336 0xe0448088770f9e 0x56c40c825d0706) (w 0x11ae386839688b7 0x239c07f829b0732 0x21dc40c845b1202 0x97441988610f9e)) (q (w 0x1640398d890a92 0x46427b827288b7 0x28422d888304e7 0x116e03980590a92) (w 0x9d45ce80850269 0x56c1c183811376 0x21843e788771032 0x362433085491066)))))) (q (q (q (q (q (w 0x4d471f8818826b 0x144a09ac25d0a92 0xdc40638231080a 0x71416b86e70536) (w 0x2141cd83551a62 0x56c1b2819b0902 0x1f3c43083810706 0x397213ac54910ee)) (q (w 0xe4c5ce84811be2 0x21843e7887704ea 0x9746c4815b0a92 0x116c09a8b550702) (w 0x5ea13ac05900e6 0x362413a8b5502b6 0x164039845b026a 0x1ce2a3887480b3))) (q (q (w 0xd2c0e2413580b2 0x22bc1a2831303ca 0xb5c365832f1d0e 0xdec1bc8709044e) (w 0x26145cb873d083a 0x1f404180870286 0x229c12e819f0336 0x22cc45488670fb6)) (q (w 0x207c084881f112e 0x221c09a854b0142 0x1bc6ee417b80b2 0x14e43ee816918e2) (w 0x149c18a42759322 0x26140cd850f01de 0xa7c13c807d04ea 0x1cf437b845f115e)))) (q (q (q (w 0x225c45480a113f6 0x22c423c825d00b2 0x152c0bd899102fa 0x221c4598135112e) (w 0x2e5c235413580b2 0x67c0cd8399010e 0x219c3ed88a704ba 0x207c09a88970212)) (q (w 0x1640398059110e 0x1bdc6e188ae82f7 0x4d4454825d1b92 0x152c0bd80591166) (w 0x1a7209ac05900e6 0x4246d0417b858e 0x198402c881f12a6 0x9d4752825c84eb))) (q (q (w 0x9e602c8887026a 0x21c14d8b970719 0x95c64c81ee862b 0xc5435b81c504be) (w 0x244c1a88355169a 0x36da0f7c323053e 0x36943df82c70b7a 0x18b43218d3b0cfe)) (q (w 0x22c423c88f505ae 0x1984454899102fa 0xd2e2a58897110e 0xd2c17689991cd1) (w 0x1f6c45381ef115e 0x221c12e889710ce 0x71418a82768697 0xe5c14a829906a2))))) (q (q (q (q (w 0x229c12e834b0732 0x225c44388670fb6 0x152c13a827916da 0x1cc02c8887026a) (w 0x5943ee413580b2 0x151c74c427582d2 0x221c40f81351072 0x7e4231427780b2)) (q (w 0x36940968279978e 0x266421b843d199e 0xec42a0867f0d02 0x22a4367855d0922) (w 0xa7c0f783988697 0x4dc1fb87be83df 0x2664072867f0276 0x119405c898b1b4a))) (q (q (w 0x1cf403e81ef115e 0x66c0778ded1202 0x974050834b1166 0x22a443387db114e) (w 0x151c44b815b110e 0x9dc02c81351072 0xcec0888e388173 0x9ec3de837083df)) (q (w 0x225c3f5888684ef 0x16405c878b0a8e 0xd2c75a881e8697 0x56c05c878b070a) (w 0x4d441c8547112e 0x374402c887500b2 0x34443d3405980b2 0xd04081822a8173)))) (q (q (q (w 0xfc09b4103868a 0xcb40858102826b 0x89c1bb82d70666 0x26ec3dd410384f6) (w 0x8ae02c80b88217 0x17d42eb86ef06ed 0x1fd21a5ca7d1836 0x14321b2c8051852)) (q (w 0x149c306862f0b96 0x13145a187b70656 0xefc2cc85b70b5e 0x157c23c85970b22) (w 0xe360ed87b50f72 0x29bc2cc860d0f6d 0x179421c8aff0cde 0xe343268a7d0c12))) (q (q (w 0x1ed408181e50f66 0x40e3d787a511e2 0x16dc26b88b70b29 0x76c0f287b30afa) (w 0x89c121827b16e2 0xd2c1b287b91622 0x1ea428188f10206 0x175c36241038216)) (q (w 0x3102085c67d0cfe 0x40c3ce434b97f2 0x1643cf822b00b2 0x2002081c0590f42) (w 0x11e457f862d0c86 0xb5c47887ab04da 0x264447a82fb0f72 0x9b628180b88457)))))))) (q (q (q (q (q (w 0x33da1b2c7a90456 0xe3617d80df1a7a 0xcf2202c9ef15a5 0x50c1bd822703ce) (w 0x2e435c80ef080a 0x13741c681e78f72 0xd963d483650f76 0x10641388e170dfd)) (q (w 0x1ea44c8822b0a8e 0x45408886fe8457 0x244417d824b0676 0xe367038c4084e3) (w 0x1eec26e827103cd 0x1e743d483650456 0x40c3d080a100b2 0x40e02c80bd00b2))) (q (q (w 0x1ea47508ac70f75 0x1643ce81030f3e 0x17b41f98b3083cf 0x25b2115cc6b01e6) (w 0x25fc1bd862f02e2 0x28fc37f87b3133e 0x1ee42af89df007e 0xb5c17d82f91a82)) (q (w 0xe321b2c7b101be 0x32ac1b282710bda 0x1e843db87291d42 0xa7414f82930f52) (w 0x28402c879d03ce 0x40e02c80bd0206 0x220a0f3cb191871 0x364a138c8190692)))) (q (q (q (w 0x1ee432182e104da 0x1ec457f855d0ce6 0x190c5f880b886cb 0xd943dc85410cfe) (w 0x363c3cf87b10aba 0x2b1c02243659d42 0xd943dd879f06be 0xd7c02280590f3a)) (q (w 0x11e431743658206 0x9e4667438d85c2 0x10f421b8c39025a 0x150433f86810cb2) (w 0x1574248854b0762 0x363c3d886cf00ee 0x154203bc35f1d42 0x169c2d2412d89ba))) (q (q (w 0x1a0432185e50cca 0x149c29585290cfe 0x9da13cc4dd025a 0x1ed411885d10a12) (w 0x149c34085e50bda 0x344413c87b70aa2 0x13743d787a50f32 0x1eec3d383810706)) (q (w 0x199213bc39900ee 0x1554321844f144a 0x1edc2a885270cfe 0x137413b8293053e) (w 0x1643ce80770f76 0x40c1af80450142 0x86c3bc407786ca 0x18e4180863a8207))))) (q (q (q (q (w 0x16405e807684ef 0x57e0af868e80ef 0x341a13cca850bb9 0x1dc3d643018b76) (w 0x5740af405980b2 0x576653885c80ef 0x15640afca9b0ce5 0x2594611885d09ae)) (q (w 0x1ae462a43659272 0xd9442f84dd1846 0xb5c4258547109e 0x7943d181090666) (w 0x21342a4884a86cb 0x21643fc8365080b 0x2d1a1b2c8570ac6 0x16fc59f44198be6))) (q (q (w 0x19cc32b8c5f1886 0x137442f87f50cea 0xb8435c882f09ae 0x10762a3884f10aa) (w 0x11c422dc4dd0981 0x217460d864110be 0x107616b8815083a 0x341c42f84dd07b1)) (q (w 0x155c2b285810b32 0x4241998851083a 0x213c3d1881510ae 0x20540f2884b0a8e) (w 0x21441b2840510ae 0xd9602c88150ff2 0x2a8a1ecc0591095 0x273c26284db05c6)))) (q (w 0xb92171c4790d72 0xb8c42e82e58c9a 0x1f2442a8087010a 0x4243fc85791092) (w 0x213c40a8549109a 0xd94428819f0a8e 0x20543d1884d0212 0x101602c83d90a92))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(19,69521204585161304847884436),(33,954875282531164297),(34,117660630597718),(36,1049431081818857606),(44,105564794462273),(56,6899861494274374975636),(57,1794144),(59,122407096840672632358789126),(68,117660227911766),(69,163421989087055435124835434502),(78,113261375783055),(79,134156727574675),(80,105564794527897),(92,737310),(94,1761310),(103,1103480875222524053),(111,1053945129088696492),(115,100615112966278),(121,132506923434160),(129,126455515504777),(133,9003105611886959968427),(134,136904701452441),(135,517972787932512298),(150,66526963794007),(154,6235720156976914792593),(162,1103507265045233832),(166,963870386016665623),(167,8892357585753643548848),(174,9187537021626267615296),(175,1121515062189375570),(186,409853406694580241),(189,1085494517682217105),(190,8966099522201903882386),(192,3579082731498989117471),(194,6863008500583537827867),(217,296761784597209315730397688788596818305055),(221,4624852434521533501505471526346887),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,73450287285877996604506250),(236,73450914551752541345202310),(239,16644759672),(240,75264524651110567131840598),(241,2434136767347830231678982132613144),(243,9187564034976889798686),(245,963849490866233359),(246,10847144907794660253702),(247,73450582451812417874051225),(253,38718451175941767950235793873742168235),(258,100067437764751),(259,1035923583082487942),(260,1035927981128999046),(276,129206173704365),(277,132506923598000),(279,75264524628591471362441389),(281,1085492868750647441),(283,2028392006581302911773276692037642),(284,2150183021712667094620374800023562),(294,1094498968963309715),(295,1053937981860438154),(296,1053944578930204810),(302,1425454),(310,1794078),(312,1117005969499889721),(313,75263565208732508915761305),(314,842259452384034912),(315,9003105606937009897652),(316,129758144512205),(333,122406174417886809864421391),(338,35737886334993),(358,119859250946183),(360,1080969475564880016),(361,16711876713),(366,1121521665836646557),(369,2776599324055470778135005390552565141351776262),(370,9187573048776301691094),(371,14757656497436332810258),(372,282280554095039643588122443794),(373,282270278373146871828672757766),(384,136905507086505),(385,66526963753016),(386,1089971177462849682),(387,1089973376486105234),(388,127005875372207),(394,1002758938093584987723688828943),(421,136355684122803),(428,2028399433919380983149711151349784),(429,8523328107792261324935),(430,8929061901823508865193),(432,277328795044833385046067396624),(433,1089973376687439911),(434,1035933479626719385),(435,65893320060433420574384159),(437,1094496219848695989),(442,6899906541816393212043),(451,100617126535303),(453,1121529912509038745),(454,4243192539750297198647),(455,100617126535337),(458,517972787932577842),(465,106114617442449),(471,10402127894),(474,136904567341208),(476,1058471821681836238),(477,842269347921715334),(482,15839404129),(483,1468229558448218118),(484,9150675063626861543596),(485,7674777890850203615367),(492,113262583988377),(502,599228871227190665028586627103),(513,1486237360156401674),(514,9187496467788473942169),(518,569515289851756770772730863750),(520,64684283546847403920375894),(524,71032804635587153481015496),(528,58830449516621),(532,1026941673333424296),(537,111611974123661),(541,136905372786869),(555,8043744286519219970071),(557,544988887064920086),(576,53332421484570),(577,282280555275775397087943393298),(578,12470512453668838203410),(582,62128917184560),(584,9187397383648332578969),(588,1085492869287542984),(592,136905372303390),(593,119861331779735),(612,1080992019110232231),(630,1121529913986039985),(632,1026940026482163865),(642,4464621025927824416824),(653,995413179554291858),(654,8154375214119725007003),(663,123314123386407213708361757),(666,133606502260949),(667,1026942225773822109),(669,8560329705972183711912),(685,194620672491619),(687,16242262243),(689,15705358563),(690,16242229475),(691,136355079839911),(694,16644792440),(706,1121528264047108264),(718,91816201084998),(719,1116992773615976535),(721,586850075887736166076705276042),(725,136905305702581),(726,2434166482744992868098160277864488),(736,1117024664621465800),(737,1080992019110232232),(738,74962293209726508034818248),(739,1117024664621220008),(755,544971292731105297),(757,130307833077937),(763,1058458625931321514),(766,136905305669813),(768,1080994218401956012),(772,16712098012),(779,72846451542859436610936974),(802,522480784801194034),(804,1675403390463148084),(805,1675405039931916340),(813,616555801533211772670717460633),(815,119857237680263),(833,8117288054694580789395),(834,14351864145614343323654),(835,8633913992245169733770),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(843,1053963822531436699),(844,102816082534539),(845,1117005963795832919),(847,14698332214),(848,68916815340722098231640220),(850,3350811),(851,130304678666394),(852,14647165183078376472610),(853,14794739135668052885538),(854,8117382631936224346265),(855,3187015),(856,102816082608267),(857,75264229273503114548084790),(860,517963990832963606),(861,842273746773524627),(862,16712106073),(863,544971292731129894),(864,136905372786904),(865,3288653839),(867,648567827518971919),(868,7896048723000072126550),(870,13758734493),(872,8412557571358731862170),(873,2028448957264014187361744988487686),(874,3252597),(875,14647165200672710262850),(876,14942313105852063088706),(877,15052993570294320398402),(878,3285323),(881,32040223946946570214768650),(884,936862535503691847),(886,9187451428493732511913),(889,3187027),(892,247606446115881701997610811420),(893,539769967974524117407022727196),(894,986401580642427014),(896,1035926881885814886),(898,1260128232782504238789783304341629510814351366),(899,8412539555310954938514),(901,932341341543014539),(905,960671696029278924051612762146),(906,1089951383434608754),(907,1080944184179867760),(912,1116972981198831736),(913,614091408352914728893528883339),(917,539796869009250988156657066000),(918,517963990832963654),(937,810742502202212376),(938,1094477524124123270),(948,16712081601),(957,4243161012903637934105),(973,1026919683100868776),(991,125359158263965),(995,837749804301860922),(997,864771402066083904),(998,1085489020191482032),(1000,113259496685702),(1002,963869287847886934),(1004,981864992377716826),(1006,80273610948704),(1007,2454431560583041301546289728946210),(1009,129757070450866),(1011,981878737481195666),(1013,409875398537764893),(1015,133605831188693),(1017,133605831123122),(1018,16711876789),(1019,14765629643),(1021,1085497268139008167),(1026,16712040629),(1027,8670811983992216232071),(1029,252231819058208793),(1114,1089970077414260850),(1115,896279553872953431),(1116,100617059377302),(1125,8929260079443331440723),(1133,1639370194860736556),(1134,64682844556658727471996975),(1135,125359158403281),(1136,1117019159009239136),(1137,69518842983037269615321177),(1138,1117024659184681049),(1139,50031738740758),(1140,1117012566838542358),(1141,102816283811987),(1142,12550815771),(1143,837722313356206107),(1144,229),(1145,544999334170386520),(1146,102816619577490),(1147,1080943081916342302),(1149,74962256293719262832951494),(1150,1053962173196869770),(1151,1026937277300465809),(1152,50031738740750),(1153,1058448728514674830),(1154,136903694819497),(1155,12550619179),(1157,100617059246215),(1158,8966203116540420317386),(1159,12550750235),(1160,133603213631658),(1161,62126769504303),(1162,8855419025868775497821),(1163,409875398806396959),(1164,8855139778499468304443),(1167,62128917250065),(1168,481917598943272974),(1169,544997683829071889),(1170,1094477525801844870),(1171,123615875086320927760302090),(1173,1085496714558021771),(1174,102816282828814),(1175,30238650343438),(1176,16375980203),(1177,132506923630800),(1179,136904768675993),(1181,132506923581642),(1182,963850593868234838),(1184,1876188),(1186,106114617548960),(1187,9150548936445525671993),(1188,1040432131183337622),(1189,125359158419656),(1190,136345415245854),(1191,1117010367546597430),(1192,136905573982361),(1193,1116998272918749241),(1194,338957462709403574029871250363781025497103),(1195,14315123807345938333762),(1196,16712098008),(1197,120409073991819),(1198,106115422896301),(1199,12550815883),(1200,1062978718233223343),(1201,16174817455),(1202,136905506963634),(1203,932341341542989959),(1204,517964540790104090),(1205,136905507012824),(1207,1085494517078286505),(1208,1040432130981970062),(1209,8486484121853924925523),(1210,842269348726947979),(1212,783706608773414958),(1214,1053905541636317214),(1215,1089999759597133854),(1216,1053905541636317280),(1218,981870487116439579),(1219,16309330130),(1220,932347939015483531),(1222,74962293209726508034556072),(1223,2040037),(1224,102816619372691),(1225,132505715417264),(1226,16309256373),(1227,131955691233424),(1229,35737886384145),(1230,8080516165936191045776),(1231,6494024117452704669832),(1232,16616688732438838669006218255830958086),(1233,2028404384168011861222355525255174),(1234,544999333096259609),(1235,54407565543407564495143048),(1236,977373487780929670),(1237,100616455241779),(1238,1116998270905163831),(1240,16309387445),(1241,1085492868750647503),(1242,544999333096251417),(1243,129207784136843),(1244,129207784038539),(1245,66524816007216),(1246,132506923581610),(1247,927841584635174926),(1249,96218408665131),(1250,1103503419372044444),(1251,1802357),(1252,134156593750236),(1253,864757652734271518),(1254,517967838720778295),(1256,14765433011),(1257,79171280035855),(1258,958557),(1259,96218677321870),(1260,134155721203912),(1261,1933429),(1263,100616656593031),(1265,98417498316822),(1266,1117027414004564148),(1267,9187564037178396377293),(1268,16711909589),(1269,1080959577744744497),(1270,70730646769417284110114830),(1271,12282150963),(1272,819738700904062999),(1273,1026942225639637192),(1274,8855301946026721869968),(1275,134704738697353),(1276,7084387452663326171179),(1278,1058442130840731787),(1279,601675432936124829964601581606),(1280,1094477526070509718),(1281,1094477526070542490),(1282,1085496718115152076),(1283,8486466091509342396455),(1284,133603213631642),(1285,62568626428467720271290399),(1286,1121530462063894697),(1288,8154384215269987958920),(1289,47830836396057),(1290,1094498968359362743),(1291,100617461874835),(1292,47153420037139164702302239),(1293,9003105606939157643476),(1294,1121528813870252208),(1295,12953297049),(1296,414381198463688735),(1297,2028466291749516060052333485178886),(1299,8892267458776856535065),(1300,134702725243050),(1301,32437673631766),(1302,4464621029226963206169),(1303,32039338462675541940060166),(1304,129207784661197),(1305,129207784562893),(1306,1080977169931051089),(1307,1044962120431968425),(1308,53332421574685),(1309,47832447049754),(1310,8966176068551893532811),(1312,1121528814205984976),(1313,1035925232752582790),(1314,35737819283481),(1315,1085492868750573725),(1316,1998941),(1317,16375357528),(1318,9187577559523492823249),(1319,5903647236803349586055),(1320,396364600662482975),(1321,8966176068551625236614),(1322,16174817449),(1323,69520909405732027682111622),(1324,8707921672962785788108),(1325,1035928531555958952),(1326,409860005039521823),(1327,1067482319605629128),(1328,1058442681200525451),(1329,14161469587),(1330,136904701575337),(1331,1121523315976364201),(1332,1121529913046130869),(1333,106115422855322),(1334,1040455772629557383),(1335,1121530463808970968),(1336,136905506963666),(1337,136905507045596),(1338,14563418204),(1339,14832836705),(1340,106114214731921),(1341,1121529911972389045),(1342,16712098028),(1343,14831853656),(1344,9039931519648602062987),(1345,16376496221),(1347,12282380423),(1348,1085497266527543352),(1349,16376012973),(1350,9187577554025263325362),(1351,47832447049742),(1352,109411541114962),(1353,98414076256338),(1354,792729753094414482),(1355,12281339927),(1356,544999332492271641),(1357,134697892724818),(1358,981870484633411611),(1359,8892389113699881304268),(1360,120954399948856),(1361,252561531298705554139634548742),(1362,1085496718383251629),(1363,16711876725),(1364,842203369438437398),(1365,12549775387),(1366,1062978719844114637),(1367,1581105),(1368,94015492808802),(1369,16175038669),(1370,16309256405),(1371,50029859676182),(1372,8929246551057699864745),(1373,129757674537117),(1374,9150665977802995195921),(1375,127005875314838),(1376,1085494518957662409),(1377,134702725243034),(1378,132504104468625),(1380,132506990485680),(1381,1121523314097201318),(1382,13724922589073961058388),(1383,133605831139541),(1387,1085496717980950733),(1388,16175161564),(1389,1121530462466654360),(1390,127008761258150),(1391,132506990739537),(1392,8412683688093364576391),(1393,132506923507913),(1394,133605830910133),(1395,1121528812259319953),(1396,129205166907531),(1397,842269349196734606),(1398,129205167038618),(1399,133603213631654),(1401,13282196222757367775281),(1403,517961790601289747),(1404,1085496717980852429),(1405,1116992773347090489),(1406,1121521666105204940),(1407,1121521666105114777),(1408,15772385453),(1409,414381199000559645),(1410,14765629613),(1411,16712007861),(1412,463901001410535438),(1413,16711909557),(1414,15772385485),(1416,1089973926376145066),(1417,9187518998433074962585),(1418,972895730300797011),(1419,102816619602074),(1420,136905372663977),(1422,7084346957107501006992),(1423,62128917061649),(1424,74960485185552973719994464),(1425,1026941675548246189),(1426,1049465722005545110),(1427,116009685147786),(1428,136905506881717),(1429,62128917241929),(1430,9187573053174482428104),(1431,30238650351641),(1432,129757674610888),(1433,1121529911972421813),(1434,16376537261),(1435,16376537323),(1436,75264598474123358255087816),(1437,7895891057974410928176),(1438,8966153550553756844200),(1439,8670996659617572446408),(1440,824254950418817166),(1442,9187564046524983484569),(1444,8670987639222433071242),(1445,16711876821),(1446,824185123242237966),(1447,102816082509963),(1449,16376488109),(1450,14429929530),(1451,1085496716772614289),(1452,1121521666306441416),(1453,1121526614914212056),(1454,53332488675353),(1455,102814673199251),(1456,123615875086320927760424974),(1457,12027736551604970209352),(1458,1121515062189244466),(1459,995415378108162204),(1460,123616834470152191827386402),(1461,10402127886),(1463,4317056072838673784854),(1464,1026919682631098536),(1465,2028481148238286020342419254665245),(1466,1026942225639629000),(1467,136354006221005),(1468,1000292125770471208420668547106),(1469,1121521666038005960),(1471,2454453843806570243158346656448578),(1472,1044962121035997319),(1473,74962256293719262833090758),(1474,9150566931047121608734),(1476,1058448728716075162),(1477,1094503917571096746),(1478,1085495065357066328),(1479,1058459724436316316),(1480,66524816048153),(1483,122407096840658888262115334),(1485,35738087759897),(1487,819754099772031030),(1490,436899197137166362),(1491,133605831155925),(1492,792729752825897095),(1493,129205167055002),(1494,1090000317876617386),(1495,1085463729074946190),(1496,981904030141407378),(1497,8486322025257252274310),(1498,32039338462675541940101126),(1499,47830836387854),(1500,1085463728604979342),(1501,1044962122311000233),(1502,133603213615274),(1503,8670987648019868237962),(1504,117657945710681),(1505,133603213394067),(1506,8117409653533988520083),(1508,14765400237),(1509,1049465169229701263),(1510,1040428282691272873),(1511,12550750355),(1512,50029859676174),(1513,824241198402494478),(1514,1103514961828012178),(1515,62128648749104),(1516,9150670557827942441133),(1517,98416425255046),(1518,8966135548799832473746),(1519,16616688737389691836617105506075492358),(1520,127005875363990),(1521,788210208669253766),(1522,1085495065357689003),(1525,7711671320714378879023),(1526,1067474622353146012),(1527,134155050057884),(1528,4280162589091381600311),(1529,1876088),(1530,30226318708690562383929350),(1531,517946396499173414),(1533,508942495712141337),(1534,136355684114605),(1535,16174817453),(1536,1089992068586430610),(1537,8523413693231168536719),(1539,8929305058264664907793),(1540,73148646198803254827434014),(1541,6715317457154812338207),(1542,1035927976296177703),(1543,1121528813870399654),(1544,132502963167313),(1547,522480785875066930),(1548,1121528814205796553),(1549,136905507037410),(1550,16376357075),(1551,129207784546474),(1552,113259361722383),(1553,396364601467789343),(1554,113262181187611),(1555,1085496717980590253),(1558,8929021365024385925136),(1560,8412584591307564245134),(1561,68915892971992665942253714),(1563,8412526042313250930856),(1564,98967590600734),(1565,102816149790890),(1566,102816149790893),(1567,1121530463741853863),(1568,136355684122804),(1569,864790096045736000),(1570,824256599484997767),(1571,824256600088977543),(1573,8523413693231168536710),(1574,1094503917571063974),(1575,1094503917638443174),(1576,1080994218401956011),(1577,127008760971335),(1579,995415378779332754),(1580,6862977020473640075402),(1581,15369715868),(1582,1117025214175502509),(1583,129207784399021),(1584,129207784300717),(1585,102816082665626),(1586,94011465785358),(1587,9150566928848098377817),(1588,837755298839748666),(1589,132506923630768),(1591,968374537145409671),(1592,102815948292235),(1593,102814673133707),(1594,136905506562221),(1595,8486321992267675230262),(1596,102816216883354),(1597,134156526633132),(1598,9003092074696912765099),(1599,71032730812578761746538634),(1600,1058470170803527855),(1601,792729753027223687),(1602,788221753809838223),(1603,8707921674059747000488),(1604,96768768532615),(1607,1121515067021893786),(1608,824185123242237969),(1609,130303873360038),(1610,70729023428980979902275750),(1611,544997684567400496),(1612,4464621031976145002543),(1613,134705611301043),(1614,1121528814205984944),(1615,132505178316830),(1616,16711917781),(1617,14026547292),(1618,9187573047676253159636),(1619,136905507037415),(1620,1121523315976298665),(1623,1044888445837303838),(1625,517972787932479526),(1626,1117024664621293736),(1627,1121528814205788361),(1628,136353804386393),(1629,1085496714558021774),(1630,684613670324084766),(1631,134704335896755),(1632,963883580156289113),(1633,134702456807590),(1635,1053925882802675799),(1636,1089954680358510679),(1637,12953444525),(1638,96768768655499),(1639,1089973376687440038),(1640,9187528012779088347305),(1641,7969961806681882173575),(1642,1080977169931051100),(1643,8117342099539577962640),(1644,1085473625149415454),(1645,128104850071694),(1647,102816485163155),(1648,127557711364185),(1649,70730536080009972552138919),(1650,9187577554575086420121),(1651,7969808679346547925128),(1652,2332724721747607905148502559416349),(1653,1103507266723184821),(1654,35738087718941),(1655,1000285777286429109446454345762),(1656,329428890056836827371170736477777665712157),(1657,517972787999858726),(1658,8744810635517526139046),(1660,981899631557959818),(1661,129207985979598),(1663,599232499111751435999570624679),(1664,16175112368),(1666,12282093703),(1667,16712098024),(1668,1121529913986039975),(1669,9187577558970112794791),(1670,9187577558970112794774),(1671,9150666051479267508390),(1672,13892272158),(1674,8707921672960638042284),(1676,17115838912022541379696567684838801414),(1677,932341339932188702),(1678,100617462005907),(1679,1121523862846480534),(1681,564555066033151200969620537478),(1682,1116991675178483832),(1683,8929206034048377094166),(1684,981870491076845706),(1685,995384038738034832),(1687,977397680794960023),(1688,118209782366361),(1689,3579082731498988888090),(1691,16175038637),(1692,522480785270988887),(1694,130304678707373),(1695,124806650757288),(1696,8412557571359201657000),(1697,68915413320611904489603206),(1698,106114617532583),(1699,3579078225698459213853),(1700,12953444521),(1701,981896331747737756),(1702,544999334170386488),(1703,129205167063215),(1705,1012654900665982928595003260938),(1707,1085463728873414798),(1708,819707914578288666),(1709,68915893003520062491336849),(1710,109413689245831),(1711,133603213631623),(1712,8412557571358731862166),(1713,8412557571358731853959),(1714,18777373889419200718953653516160606242),(1715,8634121186418619629703),(1716,16711819465),(1717,824254950485901447),(1718,102816619511955),(1720,648580472037040158),(1721,8892357563211104788625),(1722,118209782366355),(1723,127005875388591),(1724,8523422685585472848022),(1725,69823804974949733793865862),(1726,977364692157743238),(1727,544983387358937113),(1728,517946396499173398),(1729,120409946644614),(1730,102816082665619),(1731,130299712045104),(1732,1761370),(1733,113261778665640),(1734,1035941176207073319),(1738,4243237584543737667631),(1739,981870484633411598),(1740,963870386016215063),(1742,66526963793945),(1743,1089954680828477532),(1745,68916815309192502525001821),(1746,98967590600800),(1747,66498447125093785481150608),(1748,132506923532405),(1749,85768014356507),(1750,6862891406993494630427),(1751,963872585039691799),(1753,70730204065620645653119023),(1754,73148645811492583603830831),(1756,391843957598109727),(1757,136123914136696357036982884273683326713862),(1758,6752310034939394064471),(1759,797233352721899662),(1760,94011465785382),(1761,62126769537071),(1762,10133692442),(1765,14905496164052754554914),(1766,968367938397724810),(1769,1103482526167203899),(1770,25840603807761),(1771,436899197472727069),(1772,16711065689),(1773,16711983320),(1775,1099011913835569335),(1776,66526695325752),(1777,1067480117562171565),(1779,9150287675434228965406),(1780,792729753027199111),(1781,25840603840529),(1782,409860004838105105),(1785,73449143430113391803678865),(1787,7896017208799139078230),(1788,1058470171944239243),(1789,100616455266439),(1790,127005875183751),(1791,837770148085809267),(1794,123617129618052973334986786),(1798,5903665253400882323595),(1799,3431504273660417630230),(1800,3579078226250094075926),(1802,14698594390),(1805,1058470169058599051),(1806,932341891634380939),(1807,20106601885204116591857456178595725346),(1808,70729798237268071574225031),(1809,117570471193471488694116358),(1810,136905574195431),(1811,9187573052624927580329),(1813,8892294512816187367510),(1814,9150404794861318774800),(1815,1085496716705767594),(1816,14362034262),(1817,1117013116661907613),(1820,8966135553199758000274),(1821,1035927981732978822),(1823,66524816048183),(1824,96768768655375),(1825,579425760714622238660811366566),(1826,7852531800),(1827,1117010365533397084),(1828,117570471175457090184601610),(1830,18943527408703889820046173562302840850),(1831,1085496718316142761),(1832,1085492866334433437),(1833,8523413689380864647334),(1834,7895715429684980613137),(1835,2398342472750273388566),(1836,596756015603432663545757900886),(1837,74961296887361746305032240),(1838,66526963761208),(1840,1085481872895901865),(1841,153824247165813226898073070772647151149090),(1842,9039999100033305043114),(1843,134702188167317),(1845,132506990706864),(1846,53332421509149),(1847,436899197137412125),(1848,270248416590946333),(1849,13724918086023686553650),(1850,981870491076804751),(1851,8855419025868774957083),(1852,62128917282833),(1853,2103176548773827698702),(1855,7895855044022946725974),(1858,1085495067438227601),(1865,73148867505710933845221423),(1866,8633918495295444041866),(1867,391845606865494045),(1868,8043212809534307754015),(1869,12885639232),(1870,927843788288942102),(1873,8043428983964883476502),(1876,16711589981),(1878,16712097949),(1880,7600882796268202876959),(1881,927843788288942094),(1882,824191721117311002),(1883,6751801097391148605466),(1884,55314112063901584438059034),(1890,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190220ec2d70665 0x11c442e859713c6 0x294426086b9077e 0x2144202885f09ba) (w 0x1e8c426810906ca 0x15242a3884f102a 0x1862202c05907b2 0x16bc2328a6f168a)) (q (w 0x2924382855088bf 0x2154326845f10b6 0x213442487c910a6 0x157c2a48547109e) (w 0x20c3998085010e 0x21340848851033e 0x117e2a488150f46 0x1b7c1e383e11599))) (q (q (w 0x21414d86890e36 0x381419743e1810e 0xf741bf86db05ae 0x153c2138259044e) (w 0x141c41785cd0ba6 0x6840a1815b0a16 0x1304239847b07c2 0x117c42f84dd14a2)) (q (w 0x10142ab855f0c46 0x151c426884f0212 0x214c42c83d90a92 0x1fe442888490f92) (w 0x15e402c87a3102a 0x11c4292425986ca 0x117e0ed8c52880b 0x205442487c905c5)))) (q (q (q (w 0x213c2a4884d0af2 0x21320aec15d0a8e 0x151c42785490d72 0x11ec23983e085c7) (w 0x13740848a510982 0x57442f84dd05c6 0x213c2bc88490f92 0x152442681090a8e)) (q (w 0x1e8c0428087102a 0x2a3c426415d8ff2 0x1e8c0ae88150a92 0x21441b2825907b2) (w 0x11d4369415d80b2 0x296c2dd8c3e84b3 0x36f2171c3390ce2 0xb5c171885f09ba))) (q (q (w 0x11e4314862f0c86 0x2972171c8570ab2 0xb5c17d882f0462 0x19045318e388463) (w 0x1e8c171885d0462 0x15242a3884d109e 0x214442c856307b2 0xb8e02c87f902ba)) (q (w 0x2bda1b2c5170d01 0x14ac3718a2f0782 0x11e428785130a52 0x264457487ca88c7) (w 0x1e0441788550376 0x118c0a1814b02b6 0x21404180870e66 0x6ee2e487c910a6))))) (q (q (q (q (w 0xff4231804b1691 0x56c0d08513020e 0x118e23c85c906be 0x12441d883b70831) (w 0x118c417885518be 0x21742b287f90376 0x21342a3884f0f46 0x214c3e488570a92)) (q (w 0x19ac10783588833 0xa042bd864704aa 0x76c317862d04fe 0xc8c19d833d05ae) (w 0x137439686b901de 0x11e40dd841910be 0x1f24429812510ba 0x1e8c2a3884f0ff2))) (q (q (w 0x6ee42b8549109a 0x256457f85f314f9 0x3464261420f90aa 0x168456643598982) (w 0x1a44294871b0db6 0xd640808551062a 0xc5626e8087010a 0x137418a852b0aa1)) (q (w 0x1f24429820f10be 0x213442787f91092 0x1e8a107c62310ae 0x50c51e43159202) (w 0x264407781cb0342 0xc5441782fb0676 0x1e8c0dd820f109e 0xb8c1ec85490a8e)))) (q (q (q (w 0x28402c885102ba 0x6ee53e85648343 0x35e44c886cd01d9 0x9cc1de87f50276) (w 0x43458984f70232 0x72e2968780821b 0x18bc32182d71519 0x163c26b88b6841f)) (q (w 0xcf2139c5af0d82 0x1e02171c5971522 0x16ac62186cd19d2 0x299c13982e30cb6) (w 0x214c42e855f08f2 0x43442688490f92 0x1e02139c7f910aa 0x29ec62186cd156e))) (q (q (w 0x2c9425185b701de 0x256468382e515fe 0x213c42a810d04e6 0x2840ae81a110a2) (w 0x1641ec85470f46 0x196c2f9827884e7 0x217423c8a6705c6 0x4344268547109e)) (q (w 0x83c314427990aa 0x217423c82790aae 0x151c427810d109a 0x13e450d420f90aa) (w 0x83c2b089590c9a 0x9cc2a38855021a 0x57402c80a107b2 0x391433240a18342)))))) (q (q (q (q (q (w 0x1cb41df858f0b32 0x43626e885d0abe 0xf84140895f13f1 0x130c3e5847b08e6) (w 0x3bc08881db0982 0x188c118833b0672 0x15e442487c9021a 0x1e8c6fe885909ba)) (q (w 0x213c2a4884d10a2 0x1004289410d8a8e 0x4341ec420f82b2 0x217c0d0815d0ff2) (w 0xa02086c0590142 0x1a3c14d851300ae 0x18bc2ad8703172e 0x3bc080833b05ae))) (q (q (w 0x1cb435c81db003a 0x1f2423c857905c6 0x21342e487f91092 0x1e8c2a3884f0a92) (w 0x1ae454b862e803b 0x137400e855708f2 0x217442f8549109a 0x4341ec8547109e)) (q (w 0x2144050815d0342 0x89c1b8401d80b2 0x1f2c0ad84131716 0xb5c17d82fd105e) (w 0x213c2a48dfd03de 0x742b087a30a8e 0x5740d0810d07b2 0x9845b8401d80b2)))) (q (q (q (w 0x1e9a02cc22100af 0x6940d48c211d66 0x4360f28cf28143 0x6a41498c211241) (w 0x21f441983a1073e 0x9f20aec01d04ba 0x6861bd8227155e 0x50c0f7c19d0f4d)) (q (w 0x6a461081a10463 0x57412e801d0742 0x68626e866882bb 0x21043da8ded0e89) (w 0x210c6a6884684e7 0xe8400e4279907e 0x20cc6cb87a685c7 0x88410c859085cb))) (q (q (w 0xd660e98c7a862b 0xb1415f879b01bd 0xf866b887b687b3 0x10663d38bd10f09) (w 0x1f52231c79b1c71 0x1c1a235c6a10a8a 0xdac33f447b801a 0x74c167436b8caa)) (q (w 0x6a45624489839e 0x74050825c8923 0x319451440a185c6 0x17b433e88f1190e) (w 0xb1415f8c210526 0x9740508491073e 0x2dc2171c01d02ba 0xee669f8bbf0772))))) (q (q (q (q (w 0x90c11485231a95 0xe7c0d482cf15da 0x740ae8a1f0742 0x39da24ec2e30142) (w 0x1e9c246c19d091a 0x287c43a8c21146a 0x19fa251c39f0526 0xddc28c85231cca)) (q (w 0x3084632837b1622 0x73c1cf829304ba 0xb8c24e8a790946 0x740ae825d0142) (w 0x2a1c08881bc8143 0x19f20aec33b0672 0xb8e2f68c5b028a 0x128e13483650451))) (q (q (w 0x142654386fd06f1 0x71a285c8f11a81 0x67c3d34415882a 0xcf40778c210a63) (w 0x29e412e839f0432 0x28600e80a1093a 0x228224ec273113d 0x21ac3c987b716e6)) (q (w 0x14ce41487e91176 0x1e3a22ec45d0c39 0x31a46da852d1b2a 0x157c6d9853b04e6) (w 0x19fc2f286150caa 0x15442938da30d02 0x22412e859f09ba 0x151c62d82930a92)))) (q (q (q (w 0xe7c16482bf143e 0x9ce050801d0ed2 0x207c41c8e990f59 0x152404482730a73) (w 0x1ca2139c0a10a8e 0x1164395454f9cf2 0x1a04293854f0aa6 0xe840d482cf04d2)) (q (w 0x9741cf85470a66 0x7450f801d0142 0x22429c82730ab7 0x9ce05085470a92) (w 0x159420381fb1c5d 0x321c50f86550a86 0x3cc49982bf1a2a 0x19f425785771366))) (q (q (w 0x742a385ed0d02 0x720fdc2730142 0x101c4e2455d943e 0x9a411486810cfa) (w 0xe841cf81a9059e 0x9cc0fd855d0a8e 0x28aa0fdc01d0142 0x9ce41b878908ae)) (q (w 0x287c3b48de71a21 0x19fc26e8a7e880f 0xf6406f831d0b3e 0x1da4478839f057e) (w 0x50c69943d9943e 0xb8c29383791416 0xf642488ad9171e 0x28412e8547080e))))))) (q (q (q (q (q (q (w 0x7ee00e81fb143e 0x218c4448b731109 0x1e1c3d4881b0fa6 0x152412e854703f6) (w 0x7ee00e8a1f0142 0x207c2a389851475 0x287c0fd88870f5a 0x7ee050801d0a92)) (q (w 0x156a171ce7f1121 0x195463d41fb83f6 0x26140cd43d983a6 0x1eb44438109143e) (w 0x151c2a481fb103e 0x153a0fdc01d0142 0x156e68887750a5a 0x1576688852d0ee9))) (q (q (w 0x11643978a190e75 0x15ee2a385550ab6 0x1cec36384590919 0x151c2bd8e92891b) (w 0x222467888848afb 0x1e1c3d487d310c6 0x19d426b857d0b43 0x287c2a385490716)) (q (w 0x156e2ad87b68afb 0x14cc2bd84dd0b3d 0x2282299c25d0a8e 0x5d439c448d891a) (w 0x1234299878702eb 0xb14110857d0ab6 0x151c2a4839f0526 0x7ec53c8a1f04ba)))) (q (q (q (w 0x1eb20fdc0a1003a 0x26142a488871476 0x287c0fd881f0f5a 0x7ee00e80a10a8e) (w 0x20c3938d470e61 0x9741498b4d0d8e 0x101c50f839f0922 0x123600e80a103f6)) (q (w 0x350408a895f0365 0x101c24689911ac2 0xe7c15f825d0a92 0x2842a38a1f18b6) (w 0x9742d0801d03f6 0xe7c15f847b06d6 0x742a38a1f18b6 0x101e050854903f6))) (q (q (w 0x12361bc895f02e5 0x1cc2248c54f0f6d 0x1b1c04189550302 0xe2c24883ed169a) (w 0xfb665785508717 0x14ce0c08dad1a65 0x14cc41b86c71b2d 0x27942e3891107da)) (q (w 0x6a41cf82930716 0x150c1d885270742 0x287c340867d095e 0x9a4130848904ba) (w 0x6a4203839f059e 0x7ec05085470742 0x5d4442438b803a 0x5d63ff87870f52))))) (q (q (q (q (w 0x15241d081a90716 0x2842a3801d143e 0x14b46f687268717 0xe2a1f6c53318d2) (w 0x156a203c01d14aa 0x4bc19e454f943e 0xe8411082190cea 0x248c39d455b873e)) (q (w 0xfb42bdc8a1114a 0x50c6e243ed8a8e 0x5f410c8723067a 0xfb44c8839f0366) (w 0x151c2a4854f0ab6 0x29e44ef81cd039e 0x740fd838b143e 0x5d412e80a1080e))) (q (q (w 0x151c2a4838b14f2 0x28600e8a1f0142 0x20c1cf82931699 0x7ec1d081a90e7a) (w 0x28440187ad003a 0x28656d867e803b 0x239c3ac41758cb2 0x3e4708417d8ec6)) (q (w 0x1d6c42681b389be 0x9bc00e884f0f46 0x67a0fdc5490a8e 0x1ce21c5c1b30d8e) (w 0xe2e2a4838b1baa 0xe2c07c8c910e71 0x1c921c5c2930a92 0xa4c0d3838b1922)))) (q (q (q (w 0x9bc00e839f0742 0x3469f84628717 0x101e0d383a087db 0x118e26f891f0f6d) (w 0x743a785490f52 0x33622a7c72904de 0x101c2a7839f06d6 0xcea1b5c38b0a92)) (q (w 0x19fc07786431526 0x11e42a885270982 0x1d3c26f836b0f72 0x741c587ab0f52) (w 0xdae2a4854704de 0xb0c15e817508f5 0x5d61cf83a10356 0x6cc3c48a2b106d))) (q (q (w 0x14b4299417d82fa 0x5f407c874d0ec6 0x1e1c51c888482fb 0xcea0beccb902fa) (w 0x356c1bc895f1a52 0x5f41cf83a10356 0x9bc00e817518b6 0x151c1b58c5b0a92)) (q (w 0x1d3c2ae8b5c82eb 0x9bc00e81750f52 0x11ea0bac36b0a92 0x5d40fd417d91e2) (w 0x1d7c07c8e9c82eb 0xe7c6ad850883f7 0xdac0fd887086d7 0xaf4161817d03ae)))))) (q (q (q (q (q (w 0x741d0839f0356 0x36220fdc54b04de 0x220a1b5c7851472 0xdac1c5c75f09d6) (w 0xdae0fd826f003a 0x19fc33e84ef17d9 0xb0c23d86590ce6 0xe841cf81ab057a)) (q (w 0x7ec1b5854518b6 0x7ee3d3826f003a 0xdae3cd8b7106ed 0x1a02284c4eb108d) (w 0xe2c2a845338306 0x69c1498eb08a9f 0x1e9c0fd83a1073e 0x1f520bac1751096))) (q (q (w 0x20d20fdcd8b0a92 0x14243ac455b96aa 0x15766c488708a13 0x15f665c854518cd) (w 0x3aa2cfc41b0795 0x12c60c681930962 0x2dfa1cec2bd0739 0x23cc22a8425093e)) (q (w 0x16862aa85510b36 0x2ae22d2c5ed1a29 0x56c39845a7839e 0x67c0cd80830e76) (w 0x46c08e81c28b53 0x115427286da8b97 0x356c1cf45d188a2 0x18162b9858e8bd3)))) (q (q (q (w 0x350a31fc8f10f35 0x21ca32dc00b000e 0x66c332c83302b6 0x1a765458c7a8cdf) (w 0xc1a35ac59b0cd5 0x31a441b46c5863a 0xcf410c8d408d8f 0x1b2e478839f0676)) (q (w 0xb3a367c8f10f7d 0x52c41b42cf84d2 0x44450b46e18efe 0x296c67f8cce8dc7) (w 0x1bbe0d483a08dcf 0x1bc651588e70f11 0x1b2a37ac2210b21 0x1bde1d08675025e))) (q (q (w 0x39a37ec39102e9 0x137c44846ff8826 0x331c44747038ede 0x1d6426f88348e0b) (w 0x1d3426f87868e0f 0x1a5e21786968e1b 0x372a067c31f019d 0xc8c4f841b5836a)) (q (w 0x1c7e0b48c708e23 0x23aa391c5771501 0x34044c6472b81ae 0x8de0db82368e6b) (w 0x268237dc8650df5 0x754117473f8372 0x147628e837a845f 0x1bb23a0c1d51ca1))))) (q (q (q (q (w 0x34040a746ed839e 0x1cec2968726829f 0x1dde1328b708e4f 0x1de633f8ab319d5) (w 0x31ea3bfc1d71296 0x98412747838c86 0x1e7607c8a2a8f13 0x20e23d8c2f90381)) (q (w 0xb9a3dec83509ba 0x1e743d940018002 0x223441f876b0f1e 0x160400f8bf485cf) (w 0xd760e7835c803f 0x36923cecc950515 0x1f0e3ea8d2509ba 0x235c44884dd115d))) (q (q (w 0x20063de88468ff3 0x22921d2c2b10749 0x191c3ef48038a5a 0x36ac54e87aa8c8f) (w 0xd9e1b387a08fbf 0xeea41ac2f91ae9 0xdda41ec12101aa 0x350442ac3390506)) (q (w 0x21a60f88ccc90cf 0x244a437c08d14c1 0xbec19d48a986ae 0x1ba622786e8916f) (w 0x1b461bd82410da1 0xdec1bc82f9037d 0x23ae17d8e3891a3 0x4da208c1190821)))) (q (q (q (w 0x37e247cc0e10346 0x121c31e49098492 0x246e0d1818c890f 0x4da0e5c1cb109d) (w 0x2d248ec13b1352 0xc346b249238082 0x12041b684550926 0x39b473783970aa2)) (q (w 0xe142968ced02a2 0x24a6063848282a3 0xe5249ac08d1aad 0xd54152439588f2) (w 0x21a615a8868854b 0x234249cc5f117b1 0x10c1fd493f969e 0x6c46d340438b7a))) (q (q (w 0x255603289109287 0x25b606d80dd0c81 0x1a1a12cc47d04b1 0x7f4710447d8052) (w 0x25ee0b6819492ef 0x121a4c1c24506fd 0x122c32044878ca6 0x18624c5c2fd130b)) (q (w 0x2e0a4c6c5730aea 0x1c440a646058c0a 0x1ee133807a829b 0x2052388c2451765) (w 0x33d430e4815935a 0x26860ad850e9333 0x239a4d4c54f10e9 0xbf40df49ad81ee)))))))) (q (q (q (q (q (q (q (w 0x10d43e649af8122 0x1e9a21ac42f0452 0x1bf43cf47cd9342 0x1ecc3d683e11612) (w 0x120c0638a2a9383 0x124c43b87850f4e 0x154c2a8848107c6 0x149c6d588750f9a)) (q (w 0x1f32241c4b50c46 0x154424084e31252 0x1efc0ad83db0cde 0x21dc43c88830f4e) (w 0x188c29384b510ea 0x163a241c48306be 0x15c42b98987099e 0x120e24188728f9b))) (q (q (w 0x2d9a494c5ed1591 0x244c43f49878762 0x120e4ac8482938b 0x216a4e7c01d1351) (w 0x154443a49199232 0x21d453b848293bb 0x1d0c0f2872e8907 0xbd411d879a93c3)) (q (w 0x279634c875493c7 0x278e1bd89e306f1 0x2ea24f8c9e51906 0x47450049f98402) (w 0x5940df49fb8406 0x282e4888a0900ca 0x2b2a507c1650385 0x8042cb4a1783ea)))) (q (q (q (w 0x6fc1bb4a1987a6 0x1a644f2892502ca 0x283e0b48a0e944b 0x5960b481650fa1) (w 0x30ea517c71f0015 0xd244ff4a398526 0x12942578dde93ff 0x28fe1498dc0947b)) (q (w 0x3932241c4831065 0x12041f184e301fe 0x29262a985510336 0x220c3c287a70296) (w 0x12d443a887710e6 0x249252ec5270c46 0x297440c4a61999a 0x28e651c839a94bb))) (q (q (w 0x278c4f885bd1469 0xa4c227814307f6 0x154c52484f5007a 0x20643d389a91376) (w 0x21d443b88731106 0x28941e78623096a 0x120c52e88f10f7e 0x212c29389cf0a4e)) (q (w 0x287c29389a8879f 0x19f21e7c3cf14ba 0x10e42ee43fb8bae 0x26a65678543085e) (w 0x30ec17a82b10f35 0x273e478824706ee 0xf3c3268ca117dd 0x24421e7c3cf1d5a))))) (q (q (q (q (w 0x1f9e4c58a090fce 0x5ca4aac9551411 0x25543aa88b70236 0x158c3f3475593f6) (w 0x1d561e784830eaa 0x1d543f3cd5f1415 0x22da3aac3cf0906 0x10bc2f0824b0b96)) (q (w 0x28f44d485430872 0x1d5424187e7079e 0x10e453e43cf879e 0x31bc08d81be8907) (w 0x22e46b04543867e 0xdd61ba8a2e8eab 0xcd40e080290521 0xa46b548b785f2))) (q (q (w 0x26a64a08b3892ab 0x5366cc814d0f3d 0x19ca4f8c0331ab9 0xac104464f8c9e) (w 0xa2c5e5828c93f7 0x66c4738dac947b 0x206c584888c9493 0x91c6a585e294bb)) (q (w 0x139427486da94cf 0x29e62fc8c9c94df 0x35d2540ccc30ce5 0x17ec45a4a8585de) (w 0x2dc03a81ac9517 0x154c215860e951b 0x34c40d5442b88a2 0x2a4e07886909523)))) (q (q (q (w 0x2abe24a80cb0da5 0x14c00d820d17bd 0x67413f827d0186 0x2ea00dc313033e) (w 0x9a450e40c3951a 0xb0445a427f9482 0x1aa61a986a8943b 0x6e1cd801b0731)) (q (w 0x3c409380bf0335 0x4d609a88b4817f 0x17820c4c1890169 0x4cc0754a8d886e) (w 0x6540c984ad0636 0x241bd837900b6 0x6cc3b8413382d2 0x22c42a4801d1126))) (q (q (w 0x2ace3fa88d8895b 0x2ae645884d709ba 0x213a562c1fd1205 0x2345754ac78d72) (w 0x259c04b81c09593 0xbe406a837e9597 0x7f417c81bc959b 0x165a0dec33d0676)) (q (w 0x5d44284ad183fe 0x2b560b7854a95a7 0x117e199845f0989 0x2c42578c01d1a5d) (w 0x16ec3384ab19562 0x2bde16b832e95eb 0x1eea587c4790a25 0x10bc20b4b138942)))))) (q (q (q (q (q (w 0x2c0038d22882f 0x2eba592ccbb1637 0x2cc259cc2af17ca 0xb844214b438c26) (w 0x32dc2dc8b5a968b 0x1d925a3cddb1296 0x2bec40a4b498ef6 0x2d361708332902b)) (q (w 0x16e44c685f916f5 0xc941cd4b4f8cea 0x39c35985810c56 0x310c2cc86730c86) (w 0x1e6c4b288b50ab2 0x34fc4de8007001e 0x16ec005800d16e2 0x16ec3808603131a))) (q (q (w 0x2d3c30e82930cea 0xd9c490849c801f 0x151c035807d06fa 0x10341bd83070812) (w 0xef4204843f0f7e 0xa4c3398a7d0cae 0xabc12e82670582 0x98453e8565137a)) (q (w 0x2d3c00781c90c3a 0x1ae4c686750b72 0x290c5e78a7d199d 0x2c2440943678c3a) (w 0x295a1bec9ed107e 0x1a0432b83bd085e 0x26341be807d0cfa 0xd9c12e82930b72)))) (q (q (q (w 0x26f4157867500d6 0x3c1308a7d0aca 0xd9c5888b4f0c3a 0x1874157826100d6) (w 0x1ae5a7800f14fa 0xb9c2d4897f0afd 0x113400e83bf029a 0x2d1c3df83bd085e)) (q (w 0x263433e86810cae 0x1f412e8a7d0a92 0x166412e8b1106fa 0xb0414986750b72) (w 0x9842b289bd055e 0x2d3c0078a7d0c3a 0x14643df865e85cf 0x2a1c183837b0d02))) (q (q (w 0x29f4035800505ce 0x2d3c30e800f04c2 0x3e33a85b9131a 0x3a035c07d033d) (w 0x2cc2007c6c10fea 0x376c4d98657149a 0xb744d942e788c2 0x20da183c46105bb)) (q (w 0x3a1b3c6f11492 0x17b459842e785ce 0x17742168a5886fb 0x1fd459a8d8a881b) (w 0xabc61e443f9632 0x18ac16b8a5a893b 0x17ec21a86808b53 0x15641b18580886b))))) (q (q (q (q (w 0x12742d443639102 0x10d443e855906c6 0x19d42cc85b9077a 0x1fd46c5887b10f2) (w 0x220432b86431632 0xb9c360843f0c9a 0xb84553862a86c7 0x10d617383631032)) (q (w 0x21e44a585b90ced 0x2b7c2a9443f85ce 0x2ac22d4c5270cf2 0x10d441986810bca) (w 0xb9c44083630cb2 0x21d42dd85a88cef 0x16a632c849d03f6 0x1ff46c682d30b01))) (q (q (w 0x10d4419887b0b52 0xb9c44083630d82 0x328c43a42d38cee 0x21cc4a584359832) (w 0x18a443c82d308f2 0x149c17388810c86 0x156433986770cf2 0xb9c43d89591102)) (q (w 0x10fc20b42d38d82 0x17b42ee80691392 0xb9c169887d137a 0x10bc21a83bc887f) (w 0x195c34088790a4e 0x21f42f685dd087e 0x17b40dd82e705a6 0x1b0417382d310fa)))) (q (q (q (w 0xb4e1e0857e8377 0x20ca217c2711095 0x164221ac8731342 0x10fe6878c0319b6) (w 0xa3a2d4c2e11031 0x23b450946779862 0x1bc60aa86848d67 0x332c6a48867073d)) (q (w 0x52c59747fd83ae 0x21e6232861c90cf 0x2f342c48aa50fa9 0x24861238e2b0516) (w 0x25fe49e86c919bd 0x15524d0c09310e1 0x24f4070814109ae 0xa346f4844f048a))) (q (q (w 0xfc44381a30176 0x73c00e8df70112 0x14f45e2893c8177 0x24f407080890346) (w 0x2542a5808d0122 0x187a05dc01d0176 0x29dc67349c98b66 0xe41d780e50322)) (q (w 0x1f540d187a9110e 0x3bc05d808915d6 0x27b436483ba93db 0x293c4bf43bb8112) (w 0x2bac3ea80e50776 0x22405d81a30d32 0x2d7c09140bb803a 0x2ec04480290d92))))))) (q (q (q (q (q (q (w 0x2a453a81388777 0x68c0c8818d0a4e 0x6361dd80bb110e 0x5b436480930a95) (w 0x24f21ddc0bb0112 0x63407089a118e6 0x2ee04480bb0776 0x63611d82ab1875)) (q (w 0x112c1ddc02d07a9 0x25fe00e84fe87ab 0x31ea4d0c5471109 0x2bfc56d49ed8c9a) (w 0x19344458a4392b2 0x29263048a7d0872 0x6341ec8d490fa9 0x9841cf4a4d8112))) (q (q (w 0xb5c1bb80df04c3 0x206c3b0834d1016 0x1ea400e8089112a 0x29363018a49149a) (w 0x2ec23581f5051d 0x1ce41ec823b012a 0x26ec14982a91472 0x224445881b003a)) (q (w 0x251c4268603112a 0xcc2235ca49149a 0x11ac4384a4f8d86 0x221c65c850488d7) (w 0x29344a3884d112a 0xe7a235c46b1492 0x317c57287d5062a 0x148424743158ac2)))) (q (q (q (w 0xde432087f301ba 0x22a43b047f385ea 0x21343ff8895003a 0x2242358a49062a) (w 0x7d437a8bcc862b 0x91c62f87d50deb 0x11ac2b087f3062a 0x251c51c43158112)) (q (w 0x273c524c84d08d7 0x293604482471836 0x13b453bce5b1099 0x2a9630182930562) (w 0x29da4f6c1cd13d9 0x199a53bc84d0552 0x22544a3859b0f06 0x2934552839f13da))) (q (q (w 0xc544468603039a 0x213411d846a8f07 0x1fcc3c187d5031a 0x27ec145418d8112) (w 0x63463a846b851a 0x1fcc3c187d50476 0x2d4a0c6c3150112 0x158c12383771936)) (q (w 0x91c5de47838112 0x1e0c3ea49ed8112 0x8846838a768f07 0x37dc39c87830562) (w 0xc540c6856313da 0x273c6848a488f07 0x11ac0e6828b0c06 0x6342b182470f06))))) (q (q (q (q (w 0x2aa20c6c3150112 0x206c04487a9029a 0x1ffc40d81e5003a 0x1e1c0a68ab68f07) (w 0x1ea41d081a70352 0x27b63118bac939f 0x2c422e8c5d10aa5 0xa841cf848918ca)) (q (w 0x1ffc301873903d6 0x1e0c4468089062a 0xa844e78e308543 0x206c00e8b3a8543) (w 0x1ffc150884d053e 0xc561238a388543 0x1226150818d1125 0x102e2f9840b12c1))) (q (q (w 0x2ec3c3852d1341 0x21c42a8891f0e72 0x38c23c1c4d7110e 0x52c3d449618a5a) (w 0x124c2a388850a1e 0x21c422a845103c6 0x221c4b085530aa2 0xd241a388631112)) (q (w 0x25863c3884d1036 0xe6437c825f1ca9 0x5dc05d87390552 0xd141a0876112c2) (w 0x206c3e98889068e 0x97e426808906be 0xa9c37c830f0659 0x5dc1cb839b04b6)))) (q (q (q (w 0x25861af87d31112 0x143c22a84770db1 0x11de29684810aa6 0x14408789f91119) (w 0x24f43d4819d1c92 0x50c43187d302de 0x221423b888682df 0x50c032822702de)) (q (w 0xcc416b837906ee 0x7143468739065a 0xa4c15382a9111e 0xe6c18a825b0712) (w 0x218c3e98889072e 0x122412f89610f0e 0x22440d82a1109a 0x97e100896682df))) (q (q (w 0x39e21d1c1a90745 0x1ce423bc45917ae 0x221c1cf8293056e 0x5be0b784898542) (w 0x2dc24b0c9970899 0x8ec63d831d1a92 0x22343218c16932f 0x17240e68a6518f6)) (q (w 0x31ec12986aa939f 0x18ac73986430e32 0x37dc1ea828e8d57 0x22343fa8add0b2e) (w 0x17242af88930ab2 0xe6c303855287ab 0x273c34083250a4e 0x8ec2e787d50bca)))))) (q (q (q (q (q (w 0x180c40d8b11044e 0x224426816f0542 0xf5444984890f06 0x1e0c0b781db0542) (w 0x256430185c90b56 0x11442a943258f06 0x71434986d90a5e 0xa8c27184e70712)) (q (w 0x26ec2828397054e 0x1f4c4448895128e 0x1224426881b10c6 0x17462e8855087ab) (w 0x14bc22a84e90aa9 0xa8c1c486930ba2 0xd1c5228397054e 0x22241ea83250ec2))) (q (q (w 0x213440d88630fa6 0x53419743258912 0xa9c15186f9061e 0x1d841a38a45072e) (w 0x222419287870176 0x2241af881b0fa6 0x1ce205dc489109a 0x122442680bb163e)) (q (w 0x201c16a40bb910e 0x17c49e81cf03a6 0x180c5d58bcf1622 0x91c14589030912) (w 0x223c0b781db0112 0xa840c682a10176 0x5be514867c8177 0x26f20c6c9bb1035)))) (q (q (q (w 0x304433542a1848e 0x258c42643258aaa 0x63605d8891031a 0xe2605d89631121) (w 0xf562b384430c3d 0x106c22682891875 0x16c45a1861d0bf2 0x151c72983d50b1e)) (q (w 0x19844c482a11116 0xa4c04480bb1122 0xfac1dd43d5831a 0x7d44e4828f0b26) (w 0xf5443843bb8b66 0x173c2f28e6a87ab 0x22342ac8a39044e 0xe24426894707aa))) (q (q (w 0x222c330818d0526 0x2244150888f1126 0x186a0c6c0890176 0x173c2f2880503c2) (w 0x1d820f0c2270476 0x78461d438999ca 0x78605d88910112 0xd1c2fc86150711)) (q (w 0x38ac1cd8659100a 0x22342ac81e10526 0x2134447888b1036 0x78605d88910ed2) (w 0x16bc24e8b070fa9 0x63444a81e11952 0x224404488930542 0x17b40b7418d8176))))) (q (q (q (q (w 0x157c2b28921048e 0x2ec4488089031a 0x2240b78b10831b 0x2ec448855f0bda) (w 0x8cc165892883c3 0x19644a38a891662 0x12bc426888b0faa 0x22442f6867d0d02)) (q (w 0x237c53243898176 0x73c2f686811882 0x157c2b285b31266 0x22440c683891116) (w 0x2240f082430176 0x740d541e18abe 0xb241bc818307ab 0xe84620839f063a))) (q (q (w 0x7843b486810cfa 0x157c0c680890bda 0x21320f0c0bb1122 0x22542f585e7073e) (w 0x1e1c183837d1662 0x1ce4230888b0a5a 0x154c4d0888708ca 0x113c0c687ff1036)) (q (w 0x2ec4488871110e 0x14ec0f58a5c860f 0xb140f0818d0ffe 0x224430f82931d0a) (w 0x2bfc3b044898176 0xe6c44a8347001e 0x17e4244884d1376 0x1864438888b1036)))) (q (q (q (w 0x2ec448861f0526 0x33a43d4400f860e 0x19fc3df88870f0e 0x1f543bf865d110a) (w 0x218c3e988890bf6 0x2a243ff88931116 0xc1c0c6884d128e 0x3c2d785b10b66)) (q (w 0x19f2244c0bb1122 0x7ac73d452f8cba 0x159e44a86670f52 0xafc30a852f0fa9) (w 0x3c2d98489073e 0x159a15fc0bb1122 0xa4c30a82c913b6 0x6343ff881b073e))) (q (q (w 0x224400785af0b32 0x17e454444898176 0xef4244884d128e 0x222c2d885af057e) (w 0x3c18380bb1122 0x224c086888e857f 0x3cc51f89bc821b 0xafc44681e5021a)) (q (w 0x206c183800f0b32 0x6343ff80bb1122 0x29543ea400f83c2 0x2242086c0bb1122) (w 0x146a0c6c0bb17fe 0xde433f863d013e 0x4340f0c2f50caa 0x436044800f031a))))))))) (q (q (q (q (q (q (q (q (w 0xbd44f1851b0c79 0x21c20c6c09f039e 0x91449e8de90132 0x6343ea8e2b1876) (w 0x27e445867f013e 0x222c2fc8e590779 0x39ac32a8e2b0ca6 0x27c32a87d51c56)) (q (w 0x2244044800f1116 0x8cc46e409f8176 0x187a15fc88b1512 0xe6c39c82930466) (w 0xc1e1de85bd0bce 0x22544a382bf0bf2 0x222c40d864d0ca6 0x213400780bb1122))) (q (q (w 0x122604f87ff021a 0x19fc21c888b060d 0x281a183c7ff0cfa 0x113c149832d1392) (w 0x18f416b85531376 0x149c18384a5110e 0x2252183c7ff0cfe 0xd24183443995ea)) (q (w 0x2ec448800f0872 0x1224086884d1036 0x37a183c09f0faa 0xc1c0e782f50712) (w 0x27c0868089001e 0x22544a382be813f 0x127453e86530ffe 0x206c04f85fb166a)))) (q (q (q (w 0x22400780bb1122 0x158a007c10d109a 0x1b4a044c377048e 0x2884063849300a2) (w 0x67400a84811606 0x15441f181490336 0x8b44d1409f8aa6 0x6741b7804f002a)) (q (w 0x136c36d40bb8336 0x1ae440e40c789b2 0x96c18b89a2821b 0x2fc09382110026) (w 0x4e0cf81290736 0x30ea05fca23097d 0x156431586430d3a 0x159403385e3119e))) (q (q (w 0x244438b82d711aa 0x7fc4648bcf06ee 0x18a2094c1fd127e 0x8ec6b042118ab2) (w 0x4a60f888bd0252 0xcf2116cd451ad9 0x4c1cb41298252 0x67c0cd804d0027)) (q (w 0x22ec3f4886b0f6e 0x23416a42bf90b6 0x1eda183cccd0522 0x17c45b43178336) (w 0xc5a1b7c3350522 0xdea18bc37b0286 0xdbe094837706de 0x7fc59385631429))))) (q (q (q (q (w 0xe26122824715de 0x1c5c2a181111079 0x914144802917b6 0xd5c15f42898252) (w 0x224427082bf90b6 0x45408e83e38ede 0xbe41768bdb1866 0x3bc45e828f0672)) (q (w 0xa24094824511ae 0x20d41f1428986de 0x7f438b8111045a 0x91446b80ef0512) (w 0x1c5a144c36f0252 0x4a46af8389159a 0xc4c2ac86aa86df 0xe6c16b88c90416))) (q (q (w 0xce42cb8d410732 0xbc018823b0526 0x22ec3f489551912 0xa243308129117a) (w 0xe2646788d50abe 0x18a423c85471141 0x342c46486430ab2 0xe245ed833903fe)) (q (w 0x2354144812910fe 0x1c5a144c8cf06de 0x22421b7c11b023a 0xa26094836f0512) (w 0x91c56689550e2d 0xa2442d436f8252 0x8b419c428986de 0x8b60948bdb0e2e)))) (q (q (q (w 0xbc19c8d491a81 0x4a445e8ccb045a 0x91418b422d8512 0x4a6116812901de) (w 0x1cb426184570f55 0x211c1a4882e845b 0xc5e1cd87a28513 0xdbe450815b1085)) (q (w 0x9ea1c4c2e106e1 0x67c1f0427b853e 0xad45e643e184fa 0x10e650281ba87c7) (w 0x27021f8c3f108dd 0x15244494489833e 0x1a3225fc1090927 0x664724836d0702))) (q (q (w 0xcbc71187128a37 0x146e39f851b0336 0x104e20982490bc5 0x24ca01ec03d0279) (w 0x240a297c0f30442 0x150e123828d0432 0x159e33f8a291621 0x39d2208c1150821)) (q (w 0xfdc4f940db81b6 0x4ea2c9c1370276 0x622055c13d0156 0x237c0a7413b8306) (w 0x626157879a829f 0x149c4c3854713b9 0x31440d884b10d02 0x12ac27f83b100f2)))))) (q (q (q (q (q (w 0xad433a867109ae 0xdcc11d8b410442 0xe1c33b895500ae 0xcd417682f91206) (w 0x1ec408e81151a0a 0x5b40c844ab931e 0x1ee05a807b0a7a 0x6b4057853d12f5)) (q (w 0x243a03dc2c300f6 0x2c4c571819b049e 0x1222057c66105a2 0x9740b6c6fd13a6) (w 0x1eaa057c0af0ed2 0x1ee43d484b18d72 0x17641bd81430336 0x349c2a885270d02))) (q (q (w 0x1ec2a583cb0836 0x34140e68225015e 0xfd426b8d690762 0x2d40c181ac80f7) (w 0x9a4133837b0d02 0xbb42f480c300ae 0xb3c29981aa815f 0x1da4535839f0742)) (q (w 0x9a460c82d0816b 0x1a5c1e5854a85a3 0x30841f044ff8a32 0x89c4c3854707c3) (w 0x1c627f837b00e2 0x220427fc19b1811 0x65c0a181730a8e 0x1c4340826b0d4e)))) (q (q (q (w 0x974168822f00e3 0x317c05780b50362 0x1594321807b000e 0xb5c1fa85950ce2) (w 0x341419a80ef05f6 0x263c0188023023a 0xecc0758d690956 0xbb417c87b1022a)) (q (w 0x6c4038825c80f7 0x159462f80af016a 0x16fc2dc85b5000e 0x1ec33986750c86) (w 0x341407782fb05ae 0x12ac4c78023023a 0x4541d980eb1ad2 0x1c617682f90f62))) (q (q (w 0x18bc26183c1155d 0x67c0cd8421010a 0x21f466085590aa2 0x220443087cf10f6) (w 0x157405c887510ee 0x3bc16b85030a8e 0x1ec408e81150022 0x1fdc20d407b85f6)) (q (w 0x149c227844d015f 0x3bc69385510aaa 0x4742a580311a0a 0x3a52117c2fb0f62) (w 0xd8c0a185c3039a 0xb4626b86fd09fe 0xb44299c9811155 0x338433986430c56))))) (q (q (q (q (w 0x3bc16b822f09ae 0x47408a80710956 0x8be03d82fb0f62 0x8bc3dc84ad1145) (w 0x47417d807b0a96 0x276203dc7b10956 0x1c451883bd0cae 0x1ec17d8565131e)) (q (w 0x2cfc65089e8845f 0x1ec2b28071131e 0x474117854b05f6 0x1ee255825d0f62) (w 0x2bb44a587bf02e5 0x16dc2af8d3f1602 0x1c403d85970b2a 0xbb417c82fb131e))) (q (q (w 0x1c63d88031066a 0x93a03dcc33073d 0x2132117c0b704c6 0x10b45464263958e) (w 0x190c2f084fe85a3 0x290433e814300ce 0x17ec64f82410da2 0xb5c3dc84a1039a)) (q (w 0x263c03880ef05f6 0x7341d786d080cf 0x305c3a14241931e 0x67c04187450e92) (w 0x119c310442d858e 0x4c44fb80470bf2 0x972023c22507ee 0x190c02382b5085a)))) (q (q (q (w 0x1e6c2dd8b190ce2 0xbb417d82d70482 0x1c4001833501de 0x157c6078067131e) (w 0x1b02023c33505f6 0x17842b2840f140a 0x11c12589bd0bda 0x11e4c7807105f6)) (q (w 0x19e57e8aff0241 0x4c64518c17113d 0x52c3ca8c170f21 0x52c44e42418262) (w 0x9060cd82410f1e 0x2d62207c703115d 0x19b44bf8adb076e 0x18b423c8130885b))) (q (q (w 0x90612087a68263 0x97403883350d61 0x65400e80ea88cf 0x263c33a85bf0f7e) (w 0x12ae2a081328943 0x31ec32b84a100ce 0x1b441bd81cd00b6 0x263c0018ae902d2)) (q (w 0xec41db8af082d3 0x9021dbc00300ce 0x299400e81210a8a 0xbec16b85ff0f36) (w 0xc07782ed05f2 0x119c137898f00e2 0x902250c6730c86 0xef41bd85b502e2))))))) (q (q (q (q (q (q (w 0x3bc16b84a118a2 0x19d433986570c86 0x9bc1768169076e 0x1c4023898f08ce) (w 0x1e6a0b4c2fb05f2 0x5a458085f319a2 0x19cc32b86750d02 0x119c13782ed076e)) (q (w 0x5a617c8071131e 0xdec0a18dc50f4d 0xef450883e08483 0x1b4411085bf0446) (w 0x904113806106e6 0x19cc33a865702d2 0x1c407782f9076e 0x11c233826f131e))) (q (q (w 0x5a62698596808f 0x28d443a42419896 0x15c1ba83d4876f 0xdd61d0839f131e) (w 0x1bdc03384ab0355 0xdd40e682210cea 0xe841cf898f0006 0xbe403d839f1ab6)) (q (w 0x19e4c7807105da 0x1ac400e85490241 0x1c402383350006 0x2d4620404785f2) (w 0xbec1cf82691ab6 0x740ea81cd05da 0x325c40440719996 0x16540b68811101a)))) (q (q (q (w 0x2ba40778bdb0062 0x6ac1a583c90bca 0x8641108d5b00ce 0xe841cf86cb0526) (w 0x1e6c6a48a55003a 0x1c417682fb11e2 0x1ff40f8847a8063 0x1f7437e897880cf)) (q (w 0x2a1c033895f0e56 0xc419c895d0676 0x1524171403191e2 0x154c2a88a3509ba) (w 0x149c1cf8963056e 0x15241e740678d02 0x145450d40718a8a 0x391a05ac7ef0c72))) (q (q (w 0x149c19e8115023a 0x3352090c33913a2 0x48407389fd012e 0xd6468e839f056e) (w 0x27442938963063a 0x1ae445041218672 0xc8433c85a282db 0xcec0d580d5019a)) (q (w 0x33607382ef0dc6 0x10c452b8a350c1d 0xadc14983b1086e 0x48414381ff03fa) (w 0x352423d8963073e 0x35603385750bca 0x152c02e81951521 0x24242f189b70826))))) (q (q (q (q (w 0x19fc32a831f0aca 0x62c09581aa85c7 0xcec17186790642 0x149c2098cd48257) (w 0x4ac17889d10aca 0x7fc06a86010257 0x7f44b18283019a 0xe841cf82b70242)) (q (w 0x19c2ba8d4908f6 0x10c452b887e81ab 0x4ac2f586010762 0xa0c14380cd01aa) (w 0xadc09081fd03fe 0x11ec1d0839f12c6 0x19e0338d490aea 0x14242be89010e9d))) (q (q (w 0x19a066c55509d6 0x3e447340679996 0x3bc0cd87ba81ab 0x235c73c874a8243) (w 0x19c1cf8963056e 0x2744090833a8257 0x3524692812b0a4e 0x1eea090c0671996)) (q (w 0xc4423812102b6 0x15f448f412b80ce 0x524090418b943e 0x4ac3dd818b0f2e) (w 0x258c15b88d70e96 0xc40338847073e 0x486178833a80cf 0x34444428bb70ec5)))) (q (q (q (w 0x20e2095c5470a92 0x1524443418b9202 0xbbe039889685c7 0xc8607787ad11ce) (w 0x35246d28dd30cf9 0xd6601888391996 0xc8601883211071 0xe7c4598293192d)) (q (w 0xc7445588af1a1a 0xc8419d8be112c6 0xd642f28d491b4a 0x343403343219996) (w 0xc8419d8963063a 0xdd6033832086b3 0x1964266812f0141 0xe841ac83750fea))) (q (q (w 0x2fcc6a4847a825f 0xc8466580670cc2 0x3e41714067825e 0x31aa097c8e710ea) (w 0x25c5ed42e3843a 0x27440c1851c8643 0x247a1acc37706f6 0xadc2d5872f129e)) (q (w 0x207c411828f0cee 0x30dc0f8879c86eb 0xf86161839e87ab 0x151c3d6812f112d) (w 0x1bf441c88750eca 0xc4033825d003a 0x19e2c584c88063 0x213a218c0470679)))))) (q (q (q (q (q (w 0x215c426885d072a 0x74c588446790b2 0x12ae26e88f28943 0x187a218c4310671) (w 0x7dc21844ad8b76 0x13fe2ba87768993 0x6ea28acd770039 0x1c405a41bb8ed2)) (q (w 0x53e680814e816b 0x8e228ec98d0b89 0x1da421c41b7836e 0x10e1d980428473) (w 0x8b21d9c3ab155d 0xad41dd422d896a 0x9661d582588777 0x20a221cc247132d))) (q (q (w 0x11a4021437586ea 0x11a604c8de88087 0x35fa2a0c3b10b81 0x5c44c1457d83ca) (w 0xef4241867e8b17 0xd2241c64d0b6a 0x272c3cf409d813a 0x16ae27f86808b47)) (q (w 0x19ea2d8c2931c81 0x15dc2ba88c1079e 0x15d6478836a879f 0xee61dc8cfb0015) (w 0x19a2dcc1db0861 0x14cc2c0406787de 0x232a2dfc8ab1162 0x722098c62d0262)))) (q (q (q (w 0xb9208dc11d0236 0x150a172c5450a92 0x2eea2e2cc7f1372 0x33e42f045d18b66) (w 0x8fc49582af0c3a 0x121c1de45e78be2 0x33d466685f9124a 0x7d430d83cd07a6)) (q (w 0x121e2d982b512de 0x103430e80590c31 0x16654f8c1f0bde 0x10365df89b706f5) (w 0x1d94459834d1015 0x1ac471d8c3a8bd3 0x17a43d645eb848a 0x1d641ab88468bd3))) (q (q (w 0x181e0d289448be3 0x7d45dd822114c1 0x16cc3fd85908c2b 0x186669b85f90f36) (w 0x18d41e6860509a9 0x1f34038867f077a 0x13ac54c8818879b 0x190c302c75f1106)) (q (w 0xec447d84cf0c72 0x47c3e68549079a 0xef2310c2ff05f6 0x1c43108ac10c32) (w 0x135230cc7cd159e 0x19ca310c6390cda 0x163c31084c70c6a 0x188617f82fb023e))))) (q (q (q (q (w 0x186431084cf14e1 0x1a041348c3c8c33 0x1f343cd801d00e2 0x186400e86150c32) (w 0x107230ac54910ea 0x20642cb81db01ee 0xf4c3af82fb0a92 0x152430a8a19003a)) (q (w 0xd3430487ba8c33 0x1d3c3cf8621865a 0x742cb81db0c32 0xbec30a8a1907a6) (w 0x1a0230ac07105ae 0x87432d86199a7a 0x1904267858f0b2e 0x18563e680710c2a))) (q (q (w 0x387a32ec6650f4d 0x10d4333852b0a52 0x21dc3e788191106 0xf6c3d3886110e6) (w 0x21d41298b230b32 0x165c2c7821d0cb6 0x15242a28471099e 0x190c4b284d10676)) (q (w 0x2b3c03886410c76 0x19fa21ac6150f9a 0x10d430a8071197e 0x343c19a83cc8ccb) (w 0x1a040e685fb0bfe 0xcf219ac0710c9a 0xcd43cd81f902d2 0x18e421a87cd159e)))) (q (q (q (w 0x17a440f41698cca 0x4f42f4c605066b 0x190c16b879b0446 0xef458285910c9a) (w 0x15242cb84cb15ba 0x3443e68acf00e2 0x18540b48bdd01ae 0x16463328639086a)) (q (w 0x17a224ccac10931 0xf322cbc1f5003a 0x12642cb879b160a 0x1c42a4864d0b22) (w 0x190c16b87cd159e 0x5a45ee80d70c72 0x5a621a86150cca 0x228442189ad0edd))) (q (q (w 0x26b441c43cd9052 0x1eb444b881f0eca 0xf361e687b6886b 0xee424cc23f08d5) (w 0x399c4c280ec8b23 0x365c370819c8b2f 0x122c17f86408bd3 0x185610c833c85ff)) (q (w 0x6c4610819705c9 0xabc13382c104ba 0x3ac01880710a92 0xa42133c2af003a) (w 0x26a160c687047a 0x2612332c0050012 0x20a2075c0eb01a2 0x1d92336c76f165e)))))))) (q (q (q (q (q (q (w 0x279233cc81f165e 0xc34175469782fe 0x212a186c3330662 0xa2c4b181db0d7e) (w 0x146a355c371044e 0x240405d8383002a 0x1e1450f884b11ce 0x19042388e6f041e)) (q (w 0x1aac16b82d905be 0x26d43af801d056a 0x206432e88331106 0x1e9c43088770f9e) (w 0x1524439887d0416 0x15246c588750a8a 0x1c469b82770c9a 0x99c53987348177))) (q (q (w 0x2b3c03881cd0bf6 0x23a2133c98b02d2 0x8cc43a8c21019a 0x3bc227825d003a) (w 0x186c39a821d067a 0x8cc73040cd8c3a 0x250c17242d9877a 0xc403885491842)) (q (w 0x17e423d82d9003a 0x7412e80eb019a 0xf3c0b48acf07aa 0x99c2a285490c46) (w 0x335c17240cd8176 0x9740d88c2101d6 0x185415a82c70232 0xc456780710a92)))) (q (q (q (w 0xf3c066847b04ce 0x99c2a485450c46 0x28343cd40cd8176 0x3344b2864d1352) (w 0x2b3c03880bb04ce 0x15242a28623079e 0x19fa05dc071138e 0x46445c40cd80e2)) (q (w 0x86c05b4119803a 0x2f4c03e8c21067a 0xa7c43f40b78c2a 0xf5412e8ad3016e) (w 0x2de0e680310c2a 0x3bc133c66f0f4d 0x10dc21e80b705b3 0xf3c03886810c02))) (q (q (w 0x2ec2a285490c46 0x2cc61040b7839a 0xb340ca82e5035a 0x974103810301d6) (w 0x5a4567828d003a 0x9a413584ff0062 0x2dc038847b0d02 0x15242a28623079e)) (q (w 0x1e9c48088728167 0x1f441985490a8a 0x2cc19e40b78a92 0x15242a282d9016e) (w 0x19a447186668167 0x22944d68772816f 0xf3405b882d0f76 0x40e40a8279086a))))) (q (q (q (q (w 0x22bc45988e11641 0x81e2d187ba835b 0x235a13cc2891025 0xa26414885b0692) (w 0xb3643d8d4d1105 0x190c2a4842f10fe 0x2cc13b864d02d2 0x14b404f40bb8176)) (q (w 0xb6650f8785013f 0x20cc44189b50ebe 0x21dc3e788751032 0x2ec3d3886110e6) (w 0x2cc13b86430c9a 0x10ba059c5450a92 0x23cc1c582cd05b2 0x21ec419887f1106))) (q (q (w 0x21cc43b87cf10ea 0x15142a487a710c2 0x2ee13b864302d2 0x225c41c812f0ec9) (w 0x326443f42cd8f5a 0x3bc45c825d15a6 0x1ad216cc03111ce 0x210c41785f10a12)) (q (w 0x1e9c018887305b2 0x46444182cd10f6 0x29642f285f50772 0x2c342a4854500b2) (w 0x1640b480710176 0x151431183cf0166 0x2ce03886090a92 0x1dca05dc0710c11)))) (q (q (q (w 0x20b446b885f17f6 0x17c6df8a94859b 0x6ba02fc37f02e6 0xec01a81390122) (w 0x17c12281c703e6 0xbfc56785450b2e 0x18d426784d10166 0x7ba02fc01d019a)) (q (w 0xec0a1803500fa 0x17c512837903e6 0x2cc00e84cf09a2 0x17e06686350a92) (w 0x151402f8a1f0919 0x33431a80b305fe 0xbfc2a2848c80bf 0x2dc44141398166))) (q (q (w 0x2de40a86790cda 0x17e41de80431285 0x2dc3d34043839a 0xde40a186810086) (w 0x1edc1a68a2c816f 0x1ecc3cf87bb0e9e 0x87c04e41ef8f5a 0x69c1cf82b10432)) (q (w 0x257c0e380b70742 0x1c402f80eb0272 0x188c1e78169159e 0x2cc17f85490a8a) (w 0x190c26784d10176 0x18d419d80cd0c6a 0x11b202fc4d1019a 0x187c2fc823307d6)))))) (q (q (q (q (w 0x92c206409d8c36 0xc1eb83b10c02 0x190449280b2816f 0x7408b85eb019b) (w 0x2cc02f8a1502d2 0x10c2a08600822f 0x734127837b1a52 0x1644e2884a8087)) (q (w 0x205412e86810086 0x1c41cf828f044a 0x15242a28623079e 0x3ac26981690176) (w 0xa40178003159e 0x285408b811f0046 0x8e05982ff00be 0x2054021c39b1095))) (q (q (w 0xa4c05d854900b3 0xb0c610848881d7 0x5a42a480eb058a 0x2cc50a811701de) (w 0x3ae02f825d0046 0xa4c075867700b1 0x47c01780290046 0x151431183cf022e)) (q (w 0x17c50a82ff0a92 0x10a011c0bb0166 0x24940168de90526 0x205434081cd016e) (w 0xef42de809c80b3 0x16204ec5f9056a 0x1c4340809d00f6 0x15242a28623079e)))) (q (q (q (w 0x2cc50a864105fe 0x8c26a81690176 0xcb202ccacf00be 0x3ae3b5875703ca) (w 0x188208bc9a51059 0x45c40587b303ca 0x3ae19a881501d6 0x10342f98ae114a5)) (q (w 0x151431183cf159e 0x1c434080b30a92 0x1e245b5837a822f 0xb0c05b81ef1842) (w 0x45c075839f058a 0x152402c825d0d02 0xb5c0e680710a8a 0x285431c86430c82))) (q (q (w 0x13540b480bb0166 0x235a02cc05f0046 0x45e414885b1376 0xacc0d68a350c1e) (w 0xcc016828f0526 0x179404e80b7124a 0x190c0e680710d02 0x7403d8169142a)) (w 0x18e401184d500b2 0xbfc05d805f0c82 0x151431183cf0166 0x11cacf0a92)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,14362787926),(9,16617134962784302054722305309299359754),(13,247607957531392624566368198670),(14,1425561),(15,2109625644654627951987072336199751),(17,8966135552100313497769),(19,69521204585161304847884436),(24,1581239),(30,7969898747490334834823),(33,113262583021616),(34,117660630597718),(35,1121499123834839191),(36,1049431081818857606),(43,1026919682966642856),(51,131957033328807),(53,9596821526),(56,16309264599),(57,1794144),(59,122407096840672632358789126),(68,1035952721415782575),(69,163421989087055435124835434502),(79,247617327665806401165731291165),(80,136905573974168),(85,7969682573058819367055),(87,1053963273715146890),(89,1094498968694898868),(90,134156727894237),(92,737310),(93,16712098007),(94,1761310),(95,16617195864489124568339110882378334214),(97,515041091276092816812334497928),(99,123314123386405015691821122),(102,73450582438299419767029894),(103,134700644655253),(106,409875398806200345),(109,981883135527706767),(111,1053945129088696492),(115,100615112966278),(117,41210997064384995491654232116277166127),(121,132506923434160),(129,5030631862445749520721580060246132),(133,9003105611886959968427),(134,65893172301802461796417558),(135,517972787932512298),(139,9150666030035837517872),(140,118209782292633),(141,968374536809668746),(144,133602945179798),(148,1080966727188471920),(149,113809654759438),(150,66526963794007),(151,432395595966308377),(152,599233709661055631262449590322),(153,990911227583766667),(154,4908788834487560870160056357888114),(157,66800826086393288456257672),(162,1103507265045233832),(166,117659959230487),(167,132505983983792),(168,2292159902540304564310505339240477),(174,100617260572810),(175,1121515062189375570),(178,927844338112880774),(180,1094501718212403380),(182,72543592475269423551930390),(183,129754922918058),(186,100611824025647),(189,1085494517682217105),(190,100617394946216),(192,3579082731498989117471),(194,6863008500583537827867),(196,72846193157825370428661928),(197,837722313356206094),(198,604188189827517873662635450543),(208,544999333096513592),(217,436899197472727065),(218,1819518574713471015),(219,262473513392659557448776220682),(221,16712081624),(222,842273747377504394),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,8043645193034236928064),(236,73450914551752541345202310),(239,16644759672),(240,133605025603765),(241,2434136767347830231678982132613144),(243,9187564034976889798686),(245,963849490866233359),(246,10847144907794660253702),(253,98967590600790),(258,100067437764751),(259,1116998272918429726),(260,1035927981128999046),(263,481935193410887691),(264,522480785875066962),(276,129206173704365),(277,132506923598000),(278,8043600134497370824774),(279,4746598883509989897574609851596936),(280,13825695758),(281,1085492868750647441),(283,247606446115881703097323814922),(284,1121528814138851532),(288,8523413688830437548166),(294,1094498968963309715),(295,1053937981860438154),(296,1053944578930204810),(300,2332724718724998253256490438705158),(302,1425454),(303,1040445325121503367),(304,12953428139),(305,65894353240215193989414934),(307,119860593377302),(310,1794078),(312,1117005969499889721),(313,65894353213230434428338207),(314,842259452384034912),(315,9003105606937009897652),(316,9150449853955188408377),(317,508942495175229478),(319,1121528813870252205),(324,9150666030035837517881),(333,122406174417886809864421391),(336,1085496717980688559),(338,66524815892497),(351,72542633271599188418961430),(352,8633913992245639692430),(358,74962256118053583631351855),(359,8855504605810728960144),(360,129206643695786),(361,468430992672743497),(366,75264524628589822028087453),(369,1085496714625097895),(371,1121528812863611072),(372,282280554095039643588122443794),(373,282270278373146871828672757766),(375,786522),(383,1094498968694907027),(384,136905507086505),(385,66526963753016),(386,1089971177462849682),(387,594269253753459172555980325003),(388,127005875372207),(390,2312358120432929795938135138451462),(394,1058448728513847352),(395,105556874756126),(400,7637758287066455728262),(402,8892123343589384847416),(410,1116992773347344434),(421,136355684122803),(428,914333540841504929),(429,8523328107792261324935),(430,1089973376687399081),(432,277328795044833385046067396624),(433,1121528812863488183),(434,15839486155),(435,981886983817388054),(437,1026923531458674856),(439,8855419042361449373723),(442,4868357725499439072062456422580278),(446,1085496718115086536),(451,100617126535303),(452,517946396431958042),(453,1117005967486885977),(454,4243192539750297198647),(455,100617126535337),(458,4243233078744281964594),(462,106114483224721),(465,106114617385105),(466,106114617516192),(471,10402127894),(473,2028471242300489109506482273075206),(474,136904567341208),(475,131955220938833),(476,8670951612624034693288),(477,72846304045474638944657577),(482,15839404129),(483,1468229558448218118),(484,9150675063626861543596),(485,7674777890850203615367),(487,1031444175865364594),(492,133606770819253),(496,12953395345),(497,1085494515534741673),(502,73450656238788712510881960),(504,1080983221607956624),(509,134156191031467),(513,1486237360156401674),(514,990912328102002771),(515,12953297041),(517,1058466322714157231),(518,8670987648019868377258),(519,1080981568514555993),(520,824242854582894678),(521,1058470171138973835),(522,8670956114573656211590),(523,995415378242396298),(524,113260167389198),(526,98409981984790),(528,58830449516621),(532,1026941673333424296),(533,62128917159984),(534,616564567905804625441052803224),(535,1117005970171936825),(536,136901748514982),(537,111611974123661),(538,981886985563209824),(540,72543961761472906471530667),(541,136905372786869),(543,614090803558139187331616596134),(555,8043744286519219970071),(557,544988887064920086),(558,1085497266461581488),(559,69823804402924402805981206),(561,8854874052375208992785),(563,599233709661055685143686545458),(564,932341891634372743),(565,8486322025807343861928),(571,62128916922385),(573,1026921332435419304),(574,70729023424472431063023751),(576,53332421484570),(577,9187573051525416386772),(578,12470512453668838203410),(579,601711705507443278377498566825),(584,1080943081916432414),(585,133054799429718),(588,71032878224385271357874344),(590,132503701938349),(592,1089973926376087722),(593,129207314555053),(597,4464634545523806445655),(598,1121528812326486185),(600,8043298378478862450710),(607,8929156439474142699543),(612,1121499123834757255),(630,1121529913986039985),(632,1026940026482163865),(639,130304208887976),(642,4464621025927824416824),(645,842273747646120104),(650,127005875388569),(653,1115127105272572548936901141727481802067623942),(654,9150670557827942711496),(663,132506923434153),(664,13824606222),(665,1053968764360220768),(666,133606502260949),(667,1026942225773822109),(668,981886985562751063),(669,8560329705972183711912),(673,1058448728514699406),(679,1117005967486885980),(685,12482953274),(686,13825163350),(687,16242262243),(689,15705358563),(690,16242229475),(691,1089992068653564074),(694,16644792440),(698,102816418201768),(701,74962256235126279530823767),(702,4464575984431777832985),(706,1121528264047108264),(709,986391134678147211),(712,4766935775170271871863816046633128),(713,68916926097736737762754708),(715,606664069832274635219849674901),(718,91816201084998),(719,4746623651983399795855580090941575),(720,299615948062349129859136684098),(722,8892389113697733558444),(723,1089995916877160617),(724,927841586514452531),(725,120958360051880),(726,2434166482744992868098160277864488),(728,96218407903247),(732,136901748514855),(735,8929278100439044980774),(736,1117024664621465800),(737,1080992019110232232),(738,71032730812578761746538665),(739,1117024664621220008),(741,1022435325195247754),(744,1085494518957334697),(755,8892389109301029232813),(756,981886983817388046),(757,8486344547104015343750),(763,1058458625931321514),(766,136905305669813),(768,1080994218401956012),(770,9150512902148935549025),(771,869290946961055897),(772,16712098012),(779,72846451542859436610936974),(780,120958829871277),(799,98968060395688),(802,522480784801194034),(803,20106946762928426961919654196513439778),(804,1675403390463148084),(805,1675405039931916340),(807,136905506881749),(813,1026919682631073959),(814,119860593377307),(815,119857237680263),(818,113259563843727),(823,981897980946931734),(833,8117288054694580789395),(834,14351864145614343323654),(835,8633913992245169733770),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(843,73449143412090745748889734),(844,102816082534539),(845,1117005963795832919),(846,134156526633137),(847,14698332214),(848,68916815340722098231640220),(850,3350811),(851,130304678666394),(852,982954616736415767350529507353),(854,8117382631936224346265),(855,3187015),(856,102816082608267),(857,842270992691879961),(858,544997684231733304),(860,517963990832963606),(861,842273746773524627),(862,16712106073),(863,544971292731129894),(864,136905372786904),(865,3288653839),(866,1103514962096447634),(867,981886983817895994),(868,7896048723000072126550),(870,13758734493),(871,14832697501),(872,8412557571358463312011),(874,3252597),(875,14647165200672710262850),(876,14942313105852063088706),(877,15052993570294320398402),(878,3285323),(880,8043618171433854951451),(881,100617461899411),(883,73148498426729119549341864),(884,932356183070220359),(886,1121515066954801321),(887,12953264273),(888,963144856061545443846476873734),(889,3187027),(890,1040455770481967273),(892,247606446115881701997610811420),(893,65889888668765151050661916),(895,8670902071379067289734),(896,1035926881885814886),(898,1053959970750283865),(899,7896044216647773003834),(901,932341341543014539),(902,7895909108658951888924),(904,69520134529876093897367686),(906,1089951383434608754),(911,102815948316811),(912,1116972981198831736),(913,1103484724587069579),(915,8043483056850581823504),(918,517963990832963654),(922,9150670557827942449320),(928,132502963724445),(937,810742502202212376),(938,8412557571358933221526),(948,16712081601),(956,1085492869287444661),(957,4243161012903637934105),(964,1053939631262097546),(973,1026919683100868776),(974,8633913992795529773222),(984,842273747645841542),(990,963872582959571002),(993,9150548929847785488473),(995,837749804301860922),(997,864771402066083904),(1000,113259496685702),(1002,963869287847886934),(1004,981864992377716826),(1006,80273610948704),(1007,119857236893723),(1009,129757070450866),(1011,133603213631645),(1013,409875398537764893),(1017,1094498968627798197),(1018,16711876789),(1020,1117024663345430617),(1024,1117010367815032890),(1025,9150566911255912357917),(1027,8670811983992216232071),(1034,1116998272919207993),(1066,842273747579052207),(1075,409857804741091353),(1076,1085468127255666827),(1079,1058442681200550027),(1084,1085497266461343889),(1108,544997681681260569),(1114,1089970077414260850),(1116,100617059377302),(1128,842273745968119942),(1133,1639370194860736556),(1136,1117019159009239136),(1138,1117024659184681049),(1139,50031738740758),(1140,1117012566838542358),(1141,73450582451812418142527634),(1142,12550815771),(1143,837722313356206107),(1144,229),(1145,544999334170386520),(1146,102816619577490),(1147,1080943081916342302),(1148,5792966772361025167496),(1150,1053962173196869770),(1151,1026937277300465809),(1152,50031738740750),(1153,1058448728514674830),(1154,136903694819497),(1155,12550619179),(1156,1058470171944280203),(1157,100617059246215),(1158,8966203116540420317386),(1160,133603213631658),(1161,62126769504303),(1162,8855419025868775497821),(1163,409875398806396959),(1164,8855301932278463569979),(1165,5792971277609987088524),(1166,50780788071051228687237254),(1167,62128917250065),(1169,62871558931738411075223692),(1170,1094477525801844870),(1171,123615875086320927760302090),(1174,102816282828814),(1175,30238650343438),(1176,16375980203),(1177,132506923630800),(1178,1085463728873414795),(1179,136904768675993),(1180,9150670557278186627245),(1181,132506923581642),(1182,963850593868234838),(1184,1876188),(1188,1040432131183337622),(1190,136345415245854),(1191,1117010367546597430),(1192,136905573982361),(1193,1116998272918749241),(1195,14315123807345938333762),(1196,16712098008),(1197,120409073991819),(1200,72543408422209337580191886),(1201,16174817455),(1203,932341341542989959),(1204,517964540790104090),(1205,136905507012824),(1206,133605830647955),(1207,1085494517078286505),(1208,1040432130981970062),(1209,8486484121853924925523),(1210,842269348726947979),(1211,70729798237272470224715911),(1214,1053905541636317214),(1215,977398781112287406),(1219,121510666248348),(1222,16175112400),(1223,2040037),(1224,102816619372691),(1225,132505715417264),(1226,16309256373),(1228,72846414644858892733243558),(1229,35737886384145),(1230,8080516165936191045776),(1231,6494024117452704669832),(1235,54407565543407564495143048),(1237,100616455241779),(1238,409860005374976025),(1239,601694174053664785226502627466),(1240,16309387445),(1241,1085492868750647503),(1242,544999333096251417),(1243,129207784136843),(1245,66524816007216),(1246,132506923581610),(1247,927841584635174926),(1249,96218408665131),(1251,1802357),(1254,517967838720778295),(1256,14765433011),(1258,958557),(1259,96218677321870),(1263,100616656593031),(1264,8486322008206566809616),(1265,8966144543353965183130),(1267,9187564037178396377293),(1269,1080959577744744497),(1270,1058472369826644083),(1271,12282150963),(1272,13356163207),(1274,8855301946026721869968),(1276,1040428282691068039),(1279,73446708122085550532780070),(1280,1094477526070509718),(1281,1094477526070542490),(1282,1085496718115152076),(1284,133603213631642),(1285,1094477526070435974),(1286,1121530462063894697),(1287,1022419930287661190),(1289,47830836396057),(1290,1094498968359362743),(1291,1121523314097250473),(1292,1040455773166362759),(1293,9003105606939157643476),(1294,73148904228073844054827122),(1295,12953297049),(1296,414381198463688735),(1298,1094477525533565062),(1299,8892267458776856535065),(1300,134702725243050),(1301,32437673631766),(1303,8412557569709195894923),(1305,129207784562893),(1307,1044962120431968425),(1309,47832447049754),(1310,8597218666330316988586),(1312,1121528814205984976),(1313,75264635376618704996057292),(1314,35737819283481),(1315,1085492868750573725),(1317,16375357528),(1319,252231818991026191),(1320,396364600662482975),(1321,8966176068551625236614),(1322,16174817449),(1325,1035928531555958952),(1327,1067482319605629128),(1329,14161469587),(1330,136904701575337),(1331,8670987648018593210524),(1332,1121529913046130869),(1334,1040455772629557383),(1335,123314123386405014953541657),(1336,136905506963666),(1337,136905507045596),(1338,14563418204),(1340,1121528813870227632),(1341,1121529911972389045),(1342,16712098028),(1343,14831853656),(1344,1121515066753458342),(1345,16376496221),(1346,118209782390931),(1347,12282380423),(1348,1085497266527543352),(1349,8929309629489828135026),(1351,47832447049742),(1353,1012654900665982928595003195398),(1354,792729753094414482),(1355,12281339927),(1356,544999332492271641),(1357,134697892724818),(1358,981870484633411611),(1359,8892389113699881304268),(1360,120954399948856),(1361,252561531298705554139634548742),(1363,16711876725),(1365,12549775387),(1366,1062978719844114637),(1369,1089989869227147378),(1370,16309256405),(1371,50029859676182),(1372,1089970623277113431),(1373,129757674537117),(1374,9150665977802995195921),(1375,127005875314838),(1376,1085494518957662409),(1377,134702725243034),(1378,8670811988390866698375),(1380,842269349196734603),(1381,62568515887658852229988495),(1383,133605831139541),(1384,1040455772025577647),(1385,105565397712943),(1386,963883582505574547),(1387,1085496717980950733),(1388,16175161564),(1389,1121530462466654360),(1390,127008761258150),(1394,133605830910133),(1395,1121528812259319953),(1397,842269349196734606),(1398,129205167038618),(1399,133603213631654),(1401,13282196222757367775281),(1403,98410049232918),(1404,1085496717980852429),(1405,1116992773347090489),(1406,1121521666105204940),(1407,1121521666105114777),(1408,15772385453),(1413,16711909557),(1415,517963990765748250),(1416,1089973926376145066),(1417,132502694854686),(1418,972895730300797011),(1419,102816619602074),(1420,136905372663977),(1421,8412526041763293757582),(1422,7084346957107501006992),(1423,62128917061649),(1426,72846451628415734097707150),(1428,136905506881717),(1429,62128917241929),(1430,9187573053174482428104),(1431,30238650351641),(1433,1121529911972421813),(1435,16376537323),(1436,1085495065290580110),(1438,8966153550553756844200),(1440,824254950418817166),(1442,8855274888140710928435),(1444,45943424328888459748630559),(1445,16711876821),(1446,517946396431925270),(1451,1085496716772614289),(1456,123615875086320927760424974),(1457,12027736551604970209352),(1458,1121515062189244466),(1460,123616834470152191827386402),(1463,4317056072838673784854),(1464,1026919682631098536),(1466,1026942225639629000),(1467,136354006221005),(1468,1000292125770471208420668547106),(1472,1044962121035997319),(1474,9150566931047121608734),(1476,1058448728716075162),(1478,1085495065357066328),(1479,1058459724436316316),(1480,66524816048153),(1483,122407096840658888262115334),(1485,35738087759897),(1487,819754099772031030),(1490,436899197137166362),(1491,133605831155925),(1493,129205167055002),(1495,1085463729074946190),(1496,981904030141407378),(1497,8486322025257252274310),(1498,32039338462675541940101126),(1499,47830836387854),(1500,1085463728604979342),(1502,133603213615274),(1504,117657945710681),(1505,133603213394067),(1508,14765400237),(1510,1040428282691272873),(1511,12550750355),(1512,50029859676174),(1513,824241198402494478),(1514,1103514961828012178),(1515,62128648749104),(1517,98416425255046),(1518,8966135548799832473746),(1520,127005875363990),(1521,788210208669253766),(1525,7711671320714378879023),(1527,134155050057884),(1528,4280162589091381600311),(1531,517946396499173414),(1534,136355684114605),(1535,16174817453),(1536,1089992068586430610),(1539,8929305058264664907793),(1541,6715317457154812338207),(1542,1035927976296177703),(1547,522480785875066930),(1550,16376357075),(1551,129207784546474),(1552,113259361722383),(1553,396364601467789343),(1554,113262181187611),(1555,1085496717980590253),(1558,8929021365024385925136),(1563,8412526042313250930856),(1564,98967590600734),(1565,102816149790890),(1566,102816149790893),(1567,1121530463741853863),(1570,824256599484997767),(1571,824256600088977543),(1573,8523413693231168536710),(1574,1094503917571063974),(1575,1094503917638443174),(1579,995415378779332754),(1580,6862977020473640075402),(1582,1117025214175502509),(1583,129207784399021),(1584,129207784300717),(1585,102816082665626),(1589,132506923630768),(1595,8486321992267675230262),(1596,102816216883354),(1597,134156526633132),(1598,9003092074696912765099),(1599,71032730812578761746538634),(1600,1058470170803527855),(1601,792729753027223687),(1602,788221753809838223),(1604,96768768532615),(1607,1121515067021893786),(1608,824185123242237969),(1609,130303873360038),(1612,4464621031976145002543),(1618,9187573047676253159636),(1619,136905507037415),(1625,517972787932479526),(1626,1117024664621293736),(1628,136353804386393),(1630,684613670324084766),(1632,963883580156289113),(1635,1053925882802675799),(1636,1089954680358510679),(1638,96768768655499),(1641,7969961806681882173575),(1645,128104850071694),(1649,70730536080009972552138919),(1654,35738087718941),(1655,1000285777286429109446454345762),(1657,517972787999858726),(1667,16712098024),(1668,1121529913986039975),(1669,9187577558970112794791),(1670,9187577558970112794774),(1671,9150666051479267508390),(1672,13892272158),(1677,932341339932188702),(1679,1121523862846480534),(1682,1116991675178483832),(1683,8929206034048377094166),(1685,995384038738034832),(1691,16175038637),(1692,522480785270988887),(1695,124806650757288),(1696,8412557571359201657000),(1700,12953444521),(1701,981896331747737756),(1702,544999334170386488),(1703,129205167063215),(1705,1012654900665982928595003260938),(1708,819707914578288666),(1711,133603213631623),(1712,8412557571358731862166),(1713,8412557571358731853959),(1715,8634121186418619629703),(1718,102816619511955),(1721,8892357563211104788625),(1723,127005875388591),(1724,8523422685585472848022),(1725,69823804974949733793865862),(1726,977364692157743238),(1727,544983387358937113),(1728,517946396499173398),(1729,120409946644614),(1730,102816082665619),(1731,130299712045104),(1733,113261778665640),(1734,1035941176207073319),(1740,963870386016215063),(1742,66526963793945),(1743,1089954680828477532),(1746,98967590600800),(1748,132506923532405),(1751,963872585039691799),(1756,391843957598109727),(1757,136123914136696357036982884273683326713862),(1761,62126769537071),(1762,10133692442),(1766,968367938397724810),(1770,25840603807761),(1771,436899197472727069),(1772,16711065689),(1776,66526695325752),(1777,1067480117562171565),(1779,9150287675434228965406),(1781,25840603840529),(1785,73449143430113391803678865),(1789,100616455266439),(1790,127005875183751),(1791,837770148085809267),(1798,5903665253400882323595),(1799,3431504273660417630230),(1802,14698594390),(1805,1058470169058599051),(1806,932341891634380939),(1808,70729798237268071574225031),(1810,136905574195431),(1811,9187573052624927580329),(1814,9150404794861318774800),(1817,1117013116661907613),(1823,66524816048183),(1825,579425760714622238660811366566),(1828,117570471175457090184601610),(1831,1085496718316142761),(1835,2398342472750273388566),(1838,66526963761208),(1841,153824247165813226898073070772647151149090),(1843,134702188167317),(1846,53332421509149),(1847,436899197137412125),(1848,270248416590946333),(1849,13724918086023686553650),(1852,62128917282833),(1867,391845606865494045),(1869,12885639232),(1873,8043428983964883476502),(1876,16711589981),(1882,824191721117311002),(1883,6751801097391148605466),(1884,55314112063901584438059034),(1890,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1660b9865f0bd5 0x220a02fc4c70199 0x6bc09b407b8cd2 0xec0f980350122) (w 0x165c26584cd00be 0xdec1228acf0c72 0x8c2638a1500b2 0x2cc2a2816905fe)) (q (w 0xa14118837a80b3 0x17e42e0822500fa 0xec0f9803509e2 0x352402c869900be) (w 0x188c1e7816909ea 0x8c26584cd0176 0x151405980710d02 0xad44c940598a92))) (q (q (w 0x16428083b10c02 0x2b3c2a285490b8a 0x8c0e680bb0166 0xb3202cc0710d02) (w 0x97400e88150cd2 0x190c26b8993073e 0x131c0598a150c72 0x2b3c02c801d0a02)) (q (w 0x9f202fc0230176 0x89c529803500fa 0x9740e68601081a 0x3aa04ec2190526) (w 0xfdc02f809d058a 0x7412e85010762 0xb5c321868100b2 0x132c3208639142a)))) (q (q (q (w 0x1c401184c7099a 0x15242a28169159e 0xdda011c0bb0166 0x2f243cd405780ae) (w 0x190c075405780ae 0xbec12e839f0cfe 0x26d45cf405985ae 0x3694692847b0ea6)) (q (w 0x16431d86190c86 0x11aa02bc01d00ae 0x8ec17d868104d2 0x8c02b836b0c32) (w 0x5a41e780b30176 0x1c42a285490c46 0x15e319867e8047 0x1c430c802300e2))) (q (q (w 0x19d202cc0231a7e 0x15842c8405f8b12 0x1f40778530813b 0x13c4146858d09aa) (w 0x17fc27f8c930c62 0x15c42a486810cfe 0x8c69f8563003a 0x34fc0388bc900e2)) (q (w 0x2f2404e40b38046 0x15142a4801d0166 0x2760118d3f00e2 0x206441989ad0ebd) (w 0x2a82059c7a710e6 0x152405940b789d6 0x151402c809d0167 0x15142a48266813b))))) (q (q (q (q (w 0x19fc319833b01de 0xaa439440bb80e2 0x2ec04e40cd8f6e 0xa2a02cc02300b2) (w 0x2d042e5833f135e 0x164159802303e2 0x2ee1598c82813b 0x1c414585d70d01)) (q (w 0x3ae02c82b30046 0x17a4089c11311f1 0x40e4e38102823f 0x1f434085d70519) (w 0x27fa081c103023e 0x1ecc3dd87b70b36 0x1514081879f0f46 0x76c05d81c700e2))) (q (q (w 0x8746838c6b0436 0x274011856101d6 0x353c02c82b310de 0x28f204ec0590566) (w 0x3ae30e861f0bae 0x297a081c4ef0c9d 0x19345398103141a 0x164011857100e2)) (q (w 0xaa47168396823f 0xa241cb41378732 0xaa41cd4137826e 0x5a642182790273) (w 0x21dc3e7851b1031 0x240400a807f10c2 0xaa44dd41ad8cde 0x6b440e88a1114a)))) (q (q (q (w 0x5a642581690706 0x1d0c3a38e2d1a99 0x212c09b81690e96 0x190c2b085d706ee) (w 0x47c33f86810c66 0x82c03885450a92 0x27405e802300b2 0x5a60f88aee826f)) (q (w 0x47c0d6c38b0aa9 0x21d42a483b70a92 0x1642a481370232 0xad41c74119813a) (w 0x135c48684d4826f 0x225a0f2c0710aaa 0xb40f287ad0316 0x176c04d807d1912))) (q (q (w 0xa2c666828f048e 0xad417185450a92 0x27401180590232 0xad409b80eb089e) (w 0x8c2b080590232 0x2760388ad8805b 0x21fc3af88a91105 0x239407b82be81d7)) (q (w 0x244c3b7882911ae 0x47c40a884b0f4e 0xb400e825d0a92 0x15240754119813a) (w 0x22a43b240eb95a6 0x796457818b9166 0x46404e801d01d5 0xb608f802d04ba)))))) (q (q (q (q (q (w 0x1c40fc80570671 0x8c016856300b2 0x276265896a80af 0x16dc50b84cb0ce9) (w 0x15c2a280b281d7 0xe6c2d889008167 0x21cc425842f1066 0x740fa80eb0f4e)) (q (w 0x1642a285490166 0x15c011802d0ac6 0x135c217807a8167 0x161c31e84d50c86) (w 0x37cc0df82250916 0x15c2a489f9007e 0x33345e68dcd0166 0xb42b1805903ea))) (q (q (w 0x6bc4d3403f8046 0xedc2aa887480f7 0x5fc31b837881d7 0x135c66984d5027a) (w 0xf4c01d807b01d6 0x373401f809b0cca 0x15246668bcd051e 0xb42b181f50166)) (q (w 0x6ba01fc02300b2 0x132c09f813d0d2e 0xacc2ca8d6709a6 0x2cc01f8221043e) (w 0xb42b1805903ea 0xe6c0e5403f8046 0x289443a88150a9e 0x151414982211ace)))) (q (q (q (w 0x158c0fa80b300ae 0xfc0118059005a 0x18c433f403f8a92 0x26c1e98c8909aa) (w 0x152401f8ccd051e 0xb42b181f500e2 0x2f201fc02300b2 0x37cc147807d125a)) (q (w 0x158c0fa80b30566 0x2ce0118059005a 0x2cc01f84d701d5 0x27450b403f8a92) (w 0x158c02c803f0b6e 0x1d7a01fc023005a 0x212c14f8819148a 0x7412e887f0a92))) (q (q (w 0xfe02b8549007e 0x113c11981030359 0x375439b82c70c3e 0x21d440c875f01ee) (w 0x121c00e825d0f4e 0x158c02b803f0b66 0x8c2b88549005a 0x338c721402380b2)) (q (w 0x72016c1cd0ac6 0xfe01180591a92 0x190c326860510e9 0xc403885490cfe) (w 0x2652011c03f0046 0x622011c02300e2 0x2b2c148403f856a 0x1661a9839a80af))))) (q (q (q (q (w 0x1b6436d81c516d2 0x1fd43b9407183c6 0x177427f85e2813b 0x1b8c48580e68167) (w 0x209408487b281d7 0x114018800e8207 0x466235801c808b 0x167208fc2b50959)) (q (w 0x308c40c417f8b32 0x92418341898f4e 0x1d3c1ab87ba835b 0xab41598c388397) (w 0x209c4dd88d283c7 0x353442f41ef90b2 0x7ce1cd885b10ae 0xbd41ec810b06ed))) (q (q (w 0xdec06d83768217 0x82e031841681b7 0x7440ea898d05a9 0x75654e86e083a3) (w 0x66c10dc1091031 0x6160c2881c843f 0xdea112c2b51c9d 0x7e457742318cbe)) (q (w 0x233c1ca88c883f3 0x99e44888d51142 0x11e44b48aab0c59 0x7e00f857e8513) (w 0x5240188eb710bd 0x112154c797108e 0xaa44168a3b03be 0x5263cb88470292)))) (q (q (q (w 0x77e20f84270b99 0x83610b820d0b01 0x20fa154c53f1569 0x209a15fc8410ab2) (w 0x13742aa42c598ee 0xb364928b88858f 0xb662f68aad153d 0x290a16fc4ed073d)) (q (w 0x88c02442e38c9a 0xb962a3884e8093 0xce417fcadb1801 0x56c28943078862) (w 0xf360188ad286d7 0xf3e018815b0f45 0xdc43ad82d71889 0x20bc11380311426))) (q (q (w 0xc43e581fd12ce 0xb921e9c0310f46 0x20bc1e98031079e 0xf3412e42e58062) (w 0x2b12172c2e5079b 0x1f2c1e683cf8132 0xf4e018884d05ca 0x3242f28a8312d1)) (q (w 0x43c20080010b9e 0x157c3128a6d10ae 0x1f24424832310ba 0x21641af8011109a) (w 0xc443218031109e 0x7f44b382271abe 0x157c53684668023 0x4601880111abe))))))) (q (q (q (q (q (q (w 0x157c536821110ad 0x44018885910ba 0x213c6af885d08f2 0xf342a38031109a) (w 0x21343e582e507a6 0x20c00d40118062 0x84643687b90e92 0xb9645787f90aa9)) (q (w 0x1ee44498a130ee1 0x8be3c4822e879b 0x167a1e9c9410851 0xf5600183b107e6) (w 0x226445f8d391111 0x1ed21ebc56f0ad2 0xfae3d987ab072a 0x1cf21fbc5551a4d))) (q (q (w 0x1cec39487250366 0xb5c1f5440d8e72 0x20c59e8a870f72 0x97414e8bd303d6) (w 0x7f4101801d081a 0xc0028011067a 0x10c20f5c4c90a8e 0x10c20f5c1eb005e)) (q (w 0x357c2af44178406 0x32440e5441f94da 0x10de206829d1336 0x14008825d003a) (w 0x10f60f585470006 0x113c09481d1007d 0xc420683f7123e 0x357c5438d2705da)))) (q (q (q (w 0xc0de80ef1972 0x1d520e8c1fd051e 0x74408a846791e2 0x2640fe89670476) (w 0x7462a381eb087a 0x29b42eb834b150d 0x74410183d1189a 0x1784309846e83d7)) (q (w 0xfce22083f305a2 0x16cc30e8bfd0595 0x37540e542cb8062 0xb2c4f5839b081a) (w 0x1eb2165c01d04ba 0x225c45888871692 0x11342ea82ca887b 0x3bc01481eb07e6))) (q (q (w 0xc0028011067a 0x31345c083cf0a8e 0x29b40e8820307a2 0x358a014c2030862) (w 0x357c2b2843118be 0x740148437131e 0x440e883cf04ba 0xa62a38003000a)) (q (w 0x32e42aa818b05c9 0x14008844f08ca 0x62e12e80290006 0x1fa412d849f0c8d) (w 0xe6c33488d510d6 0xd5c33588a91722 0x7462aa8551084a 0x22940f5c1b30f75))))) (q (q (q (q (w 0x440e888950597 0x7462a38003000a 0x141422a86d916f1 0x1dbc2948dc31932) (w 0x1d8c3b987510eba 0x15542a8842503a2 0xc002801103ca 0x74665c854707ae)) (q (w 0x22ac3b583570a09 0x32e40e888cd1192 0x74600180050022 0x22943b9877b0f75) (w 0x9720f2c89511b2 0xd820e8cd5f03a2 0x15441e084250a52 0x32e43b2872d0aaa))) (q (q (w 0x1d9c3b5875d0ee2 0xa405187630ec2 0x289a172c6030a8e 0x1400882e51972) (w 0x7ac45943618006 0xb941b08895114a 0x357c2a3818b03a2 0x7e41fb418b803a)) (q (w 0x113c2328cb51972 0x3bc1ad8b810a8e 0xa40c58203067a 0x23540b6889083a3) (w 0x7ae1d7837a82db 0x72e14f839b0396 0x5ec5ab8d410671 0x32e462681cb02da)))) (q (q (q (w 0x744226841f0bb6 0x29b419e857301de 0x80c1e88b8106b6 0x14008825d0316) (w 0xa404985470006 0x5ee1ea85c682db 0x79417683570ea5 0x4465c839b0672)) (q (w 0xa4c5758003000a 0x5b40fe8b41051e 0x23ac2a380290126 0x5ec5c08563000a) (w 0x151c0498b411772 0x5b40fe8029100e 0x62e6a0833682f7 0x230444d87c30e59))) (q (q (w 0xefc0c581d71116 0x45401c8a01006a 0x7f45a08aeb02f6 0xa4049854702da) (w 0x68c7338672806b 0x25fa09fc13f027a 0xe409f84fb09f2 0xcec00181bd0052)) (q (w 0x352a09fc035022a 0x317c117841b0d9a 0x24c00188ff089a 0x30fa0b6c0250aca) (w 0x35cc061417b8cae 0x24c0b6817b08ca 0x27c46b182ed004a 0xc46af843114b6)))))) (q (q (q (q (q (w 0xd426480290a8e 0xa601a8417027e 0xa6014898f0069 0xd401481fd0861) (w 0x31644c780068053 0x2640fe80030052 0x884683835c806b 0x7f41478029006a)) (q (w 0xc7418340358132 0x1401a833905e2 0xd60fe8dfb03fa 0x66c3d04093803a) (w 0x383c41b40c39b5e 0x15442a380c31b5e 0x24c02288390e0e 0x18243dc40c38052))) (q (q (w 0x33b437d86b911ce 0x130424a8527053e 0xdbc509876e827f 0x115409f416d8f6e) (w 0xa7c21585550aa2 0x1bb44ac86e6827f 0x11426b84df013a 0x1824373409d8cc2)) (q (w 0xcf40fb8c3f063a 0x154409f852701de 0x1140b68a87013a 0x4bc3d6409d84ba) (w 0x151c04e88970eca 0xa400180050022 0x2760618093006a 0x10b2097c5af1701)))) (q (q (q (w 0x15cc2da8dfd1c42 0xc2a480291702 0x25641e88203189a 0x5ee0b68044827f) (w 0x5ee0bd829f0c21 0x66c73980ef1355 0x2a720c5c661079a 0x1aa20c5c18b1576)) (q (w 0x1b540c5874f0f32 0x179421388db0e1e 0x30c30683d70706 0xa7c6e1839b0626) (w 0x17242ab85730b6a 0x9740bd8a6d0abe 0x80c09f8093006a 0xa400180050022))) (q (q (w 0x2e042cc85470a92 0x114049816d025e 0x4bc2a385490052 0x1c2fd8a7c8187) (w 0x4be543898d05e2 0x7dc09786c505fd 0x2a1c0498029000a 0x143628306827f)) (q (w 0x5b654380930052 0x4fc0b68301025d 0x135c1b1412f8a92 0xb743c5413f8062) (w 0x118441c8beb19da 0xed412e813f0aaa 0xa400880350126 0xc097844f0a92))))) (q (q (q (q (w 0x152404e4011800a 0x25da008c0c30022 0x25c38840358006 0xabc14540938006) (w 0x27d204ec1fd0476 0x135c61140c3839e 0x1d946bf88b2825f 0x25c390413f903e)) (q (w 0x20ac25f819e82db 0x203c44080830062 0x4d20bdc7490f72 0x22d209ac1a9073a) (w 0x228a0c5c39d07c2 0x22040e5c8670a8e 0x1e54018882b0ee2 0x5ec09a818b034e))) (q (q (w 0x1ee406b82f301a2 0x69c0e5879481af 0x67c44080830e92 0x203c3dc83a101ee) (w 0x1a3209ac0311056 0xa0413e81dd052e 0x51c1bd8e49044e 0x21b43f6819f033a)) (q (w 0x1e54018882b117e 0x6943dc87490106 0x4d43b883a10352 0x35c182830b101e) (w 0x1bbc3b840d78062 0xc4415819b01ee 0x37ac3a441358286 0x50c3dc880f026a)))) (q (q (q (w 0x23b40cd40d781ae 0x1ee40a3c0f7026b 0x1dc406b80311056 0x12fc0cd40d7803a) (w 0x2204018817b9056 0x35c42287b902b6 0x151c44040d79146 0x6ea06bc0d70317)) (q (w 0x21e20e5c8d909ae 0x22040e8cae71516 0x26d437c88d90616 0xe5c14982950532) (w 0xd7c33f8643148a 0x14b429388bf0fda 0x203c1a3891311aa 0x1ee20eec0d710ba))) (q (q (w 0x7760ee8845135a 0x23546cf81cb0aa1 0x217440783471226 0x1dc445181dd01ae) (w 0x28740e841cb8316 0x289c46c8b0b15ce 0x217423285510a4e 0x16e413d41d181ae)) (q (w 0x7761c18257108a 0x115446c86db0d26 0xd5c1a785290a56 0x370c2a8855506a6) (w 0x1fb40e888d51226 0x217440788bf10da 0x1c20e8c8a301ae 0x370c1a7842b03ba)))))))) (q (q (q (q (q (q (q (w 0x21b43f6829f1226 0x35c42e880f117e 0x13ac46c84e909ca 0x1c41b188d480e3) (w 0x135c66484eb11b2 0x62c06b877103a2 0x162038c1cb1056 0x1c444040598532)) (q (w 0x22fc3f6821080e3 0x35c42e8749053a 0x744588071101e 0xf9c33185ac80e3) (w 0x2c7c45840d7842e 0xd641d041cb8e92 0xc41238c811622 0x7761cc885c83a3))) (q (q (w 0x1c41228e1d1101 0x290414182d083ef 0x7720fcc5ef14f2 0x28a20eec2930572) (w 0x7740384203848e 0x73410e879c83bb 0x85e58f885c8423 0x66c077833b02f5)) (q (w 0x22041b882d70f72 0x220455c849282f7 0x2112117c8b10aa2 0x1524440417b82f6) (w 0x20aa13dc89304af 0x95c44981090eaa 0x5ec11d819b01de 0x9f603888c1044e)))) (q (q (q (w 0x217457581cb11a9 0x1f40188755175e 0x3bc084819d1056 0x9f403888c10336) (w 0x10a419d428184f6 0x34dc46a42959182 0x22c0188217052a 0x1f4027882b13ae)) (q (w 0x42408081070a4e 0x66c0c0890101de 0x224c44085471146 0xa04422817b04ae) (w 0x9bc43687ed04fa 0x63a0bdc8b100e2 0x2ac05484d714fe 0x5ec0a180ef11f2))) (q (q (w 0x1c5407081a31162 0x2360388091011a 0x1c4146807d033e 0x2ae0c588a28153) (w 0x5ec0c5c84502b6 0x50c19982d706f2 0x1ac038828f03b6 0x14dc451421782f6)) (q (w 0x267c0ad818f0082 0x2c5c075884500de 0x20ac5a088b501ca 0x1c4460806b042e) (w 0x2a40d1817b0286 0xc6c70680ea8083 0x1c45a0833b116a 0x42413d406b8346))))) (q (q (q (q (w 0x234035882b00df 0x5ec0a1804101de 0x52c05540418e92 0x1060bd80410f2a) (w 0x20414781db0619 0x21b40cf807d009a 0x1ae0bd806f00e2 0x26441c381f701cd)) (q (w 0x1c41af806b1056 0x1060bd818b0082 0x19d446c84dd04f5 0x135c14986110b32) (w 0x228a035c8b10aaa 0xdc2a386950de2 0x2041f482151102 0x1b405280a7009a))) (q (q (w 0x1e541cd80e5032a 0x1d240bc885d116a 0xaec0ee82b9056a 0x154c293806b11aa) (w 0x1c443687ed0aaa 0xa4c092817b0286 0x1a4201bc8b10082 0x56406389270102)) (q (w 0x1524451889302aa 0x1d2444084530a8e 0x5ec45f886d0fda 0x8bc45a406b9162) (w 0x1c42a6806b0566 0x1b601b88b10082 0x217461682b9180d 0x1ab445a406f80e2)))) (q (q (q (w 0x20603882b30346 0x22d44228ac30cfd 0x235445182b502b6 0x1d2444084590a8e) (w 0xe640bc87950102 0x1b42a8852700de 0x1c40208293006e 0xde458817b0286)) (q (w 0xcec5438d7d0ce5 0x2364071831b063e 0x6c41ab882b0322 0x1dc41c8839b148a) (w 0x1554664827a8083 0x1542036c8b100de 0x1ae458855300d6 0x22d410c843106b9))) (q (q (w 0x149c0bc87950082 0xd5c41588d900d6 0x1b41cc839b148a 0x5ec0a180710146) (w 0x10614980370ee2 0xd5c46c8ea9045d 0x30b4159839b116a 0x1c414980410e92)) (q (w 0x1612020c0370ee2 0xc243fa8b0b029e 0x29141ab882b11b2 0x1ae0e780710736) (w 0x15446cf84d71565 0x2dc46c406d9162 0x149c117406f9616 0x1dc4035839300de)))))) (q (q (q (q (q (w 0x1ae4588041006e 0x104035839f10b9 0xe7c5c8885c80d7 0x1b2037cb0b11b2) (w 0x1dc4035806f0a4e 0x293a035c041006e 0x3dc4978a45068e 0xe7c42e838f1056)) (q (w 0x10401b877100e2 0x62a01bc06b116a 0x5ec0388037187a 0x23540e5885c8083) (w 0x10415782ab055a 0x178a01bc071006e 0x1ee2020c28d0892 0x2a4c5374037806e))) (q (q (w 0x1b60ff86ba80d7 0x2a82037c221146d 0xfa038c35709c2 0xfe6bb830905e2) (w 0x18f2040c2110c3d 0x255a046c4af094a 0x31f2052c5290a56 0xaac2ba8bbd0caa)) (q (w 0x29e1cf82b90562 0x151c226898708dd 0x91c02b82870b1a 0x5c42a540a98aca) (w 0x146411840ab9756 0x175405480ab0382 0x60c1bb8bcf03a2 0x31ec2f98bab048e)))) (q (q (q (w 0xadc053867d0cfe 0x1eb2054c2b90742 0x28ec39487b708ee 0xa14141814306ea) (w 0xc741018a2906f2 0xac415b85750152 0xc400782930572 0x8ec25040a9873e)) (q (w 0x29e01880a70152 0xe7a054cea30f55 0x2ae0e68681059e 0x2aa05bc0a70039) (w 0xe7c5ff82bd1a56 0x9841bd83a1014e 0x329c16f40ab816e 0x1da4055864d18f6))) (q (q (w 0x14f42a8843c816f 0x149c33a84d70356 0x15d41cf82c30442 0x196405b83a10156) (w 0x37543d640e395b6 0x118c3a741258e7a 0x6cc394414f9baa 0x494054814f0e4a)) (q (w 0x5344ce876904ba 0xe84053800f06f2 0x15d41cf82c30062 0x2a605580e31616) (w 0x17cc03c81950355 0xdcc00480d1049e 0xe7c16180a917aa 0x2c2c2ba8b110742))))) (q (q (q (q (w 0x2dc071867f0d02 0x1e605580a70062 0x1c943a589e11afd 0x1eca054c19f0106) (w 0x1d3c3cf87bb0afa 0x2a601880a9016f 0x220c3af8d8d1afd 0x154419a40d19032)) (q (w 0xb5c4e8852701c7 0x97401880b7026a 0x32e4018800f029a 0x4fa092c0a700f2) (w 0xf84054413f981a 0x53e2a3881c8153 0x2a43ab81b301a2 0x4fc05581250aea))) (q (q (w 0x29c12e80b7029a 0x2a6018800f00f2 0x2eda05bcd7f1105 0x6cc0a740838106) (w 0x34600787570f3e 0x37c1e4831d18f5 0xc4068881881bf 0xd62068c031103e)) (q (w 0x2dc3af41258bb2 0x2de2eb8add03b6 0x2dc1bd85190acd 0x2b4092844d0a96) (w 0x78406f839f0162 0xf842e383ef0aea 0x2ac03c80a901a2 0x2b6018800f014e)))) (q (q (q (w 0x19f44c3831d0fc5 0x69c2e380ad0d02 0x2ac03c83e10aea 0x19f418e8134815b) (w 0xdec2eb853a8163 0x2c41d780a70062 0x1e42ba81e101be 0x2b405480a70156)) (q (w 0x2a6018814d07c2 0xdc05486b90171 0x5341f0857503c2 0xc400780791972) (w 0xb241cf40a98156 0x20c39d40a98152 0x1ae43b140838366 0x38cc258843d0106))) (q (q (w 0x29c00781ab04ba 0x1e465c80a90062 0x15d2041c1e1006e 0x534055808314aa) (w 0x23dc2aa40838062 0x1e465c80a90f5a 0x375420640838106 0x29c018825d1b32)) (q (w 0x6ac71980a90106 0xe8403c80a70152 0x51203cc0a7003a 0x190401b40838aee) (w 0x2a632a8036814f 0xda055c4710981 0x26dc5d540ad84ee 0x17941a588f48163))))))) (q (q (q (q (q (q (w 0x156410682370b9e 0x1c8402580b111a6 0xe6c1cc83131ada 0xa4c0fe88cd0aca) (w 0x230c146829112e2 0xc442f826f06be 0x1c8205bc911006e 0x25c068c099179e)) (q (w 0x10741bb40b7816e 0x2de0ed80b7105a 0x2dc4b3816d0521 0x1c2c06840b7979e) (w 0x152444a40d193ae 0x20b405bc0b70212 0xddc06888c51a82 0x20b4488834a81a3))) (q (q (w 0xddc0688269016e 0x1eec5e7837b152a 0x3460118036816f 0x81c3d180cd062d) (w 0x1e8c6eb8e9a819b 0x2144011884d0f02 0x49666d867481bf 0x19fc33e85ff05c5)) (q (w 0x8e01185711a7e 0x35dc18482f103c5 0x7404a854a827f 0xacc1568b1a828b) (w 0x5b665e87ba829f 0xda0b8c2f1006d 0xbdc01b417985ea 0x62e328803682f7)))) (q (q (q (w 0xda0c7c639006d 0x158401b41918c7a 0x6ae311855e834f 0xda0d8c633006d) (w 0x193401b41cb8c62 0x776329803683a3 0xda0f0c2fb006d 0x188c2b241e385fa)) (q (w 0x83650a803683ef 0xda108ca7b006d 0x286c01b42158a6a 0x8665948036842f) (w 0xda110cba7006d 0x188c5fe422f9786 0x8de48880368463 0xda127caef006d))) (q (q (w 0x2ccc01b42579a0e 0x9de5ee803684c3 0xda13dcb2d006d 0x182401b427d95ca) (w 0xa0e4ac80368503 0xda142ca69006d 0x389c01b4287994e 0xa5e1ec8036852b)) (q (w 0x169a14ccd09006d 0x188c1ae429d8c46 0x93612680368557 0xda158c96d006d) (w 0x282c01b42b7944a 0xb0e4f18036857b 0xda164c4ed006d 0xfb401b42cf9406))))) (q (q (q (q (w 0xb76652803685a3 0xda16fca71006d 0x188c5ea42e592d6 0xbc63f9803685db) (w 0xda179cc4f006d 0x2d401b418d831a 0xbd62418036816b 0x16fa17bca09006d)) (q (w 0x188c25042fb8c46 0x99e311826685fb 0xda085c10b006d 0x1f9c01b42ff932a) (w 0x5a60b480368603 0xda154c2a9006d 0x188c09842e385c6 0xc1631183d68263))) (q (q (w 0xda0f2c62303c9 0x188c36242cd859a 0xc3631183f6860f 0xda01fc03f006d) (w 0x23401b41d983b2 0xc4e4d88036811b 0xda090c121006d 0x8c01b40df81be)) (q (w 0xde09f80368047 0xe6209fce2d0e65 0x1a341c1836904aa 0x9561a28341064e) (w 0x22ca18bc9191085 0x2a19ac7971006 0xe6a19bc2b3055a 0x75c3bc434195f6)))) (q (q (q (w 0xd2e2ac85ce83af 0x22921a9c87b10fa 0x115a1acc89709ba 0x33ca1adc0ef1292) (w 0x1154731435d8b36 0x20e4363855086c3 0xbf611d82fc86c7 0x2c3a1b4c9e71409)) (q (w 0x1a140ac819d00a2 0x15542a883dd014a 0xdbe35c8101020e 0x2d21b9c2d70321) (w 0x5344734375834e 0x6821c7c79f070f 0x686423883904f2 0x4f21c8c1430809))) (q (q (w 0x1ef41b140498092 0xb1c19a4363908e 0x8ec23543358aa6 0x17e422e4399839a) (w 0x1f1c4808d1a873b 0x1e7a1dac07d0fb2 0xf26409881d1202 0x1ad2172c5b505c9)) (q (w 0x34c05343cd89ba 0x12cc18f8e6701da 0x3b6321837281a7 0xdce23a849f0c51) (w 0x2d8a169c3e505a5 0x336c58d43cf88f2 0x312c12481aa87ab 0x137428243d797c6)))))) (q (q (q (q (q (w 0x116c3dd43d98692 0x23fc22643e18f52 0x19fa1f3c8f1011e 0x151c24784a718ae) (w 0x19fa06cc54901b2 0x248c1de41cb8396 0x23c1f3840900ba 0xef202ec8f111fe)) (q (w 0x23c4006408f91e2 0x2e478800a801b 0x2bf2003c8f1000d 0x23c450243bd91e2) (w 0xfa64788afe87cf 0x2dd21f6c8f11365 0x23c461b43ef91e2 0xfde4788d6287e7))) (q (q (w 0x9ea204c8f11af1 0x23c46b0427b91e2 0x105e47886a0881b 0x1b4220ec8f116e1) (w 0x23c4161441f91e2 0x109e4788a2e8587 0x8ca214c8f11649 0x23c458d423391e2)) (q (w 0xb4647882d0885b 0x164a1bec8f106f9 0x23c447f443791e2 0x636478818c887b) (w 0x8e221cc8f10871 0x23c432d423991e2 0xbd647882f488a7 0xb8a22dc8f1148d)))) (q (q (q (w 0x23c40a742e391e2 0x8ae478822a829f 0xcda01fc8f1007d 0x23c41b4433791e2) (w 0xf5647883d486d3 0x31ea17ac2f50ac5 0x74c33086591626 0x2c2a22ec37b048e)) (q (w 0x98222ec45d0a32 0x3aa44b4850f08e2 0xca41cd42618286 0x218c08484c48653) (w 0xe9c43085490f4a 0xf8c1dc44638756 0xeac1d4836a8773 0xf8e29382fe86d7))) (q (q (w 0x343a1b5c36b0f49 0x9f462f86f508a6 0x11b60d38247050e 0xa3a237c54710c1) (w 0x88410b4475856a 0xbdc0a1851288ef 0x118c40b83ab0752 0x20c21d4c46f10ca)) (q (w 0x11bc43283a906d6 0xb442238c5886d7 0x2b4414280b30826 0xea60ff81a7052a) (w 0xdac1d583ad0c5d 0xe161c28e7086d7 0xe9c2a484c510c5 0xdaa1d3c0ef0756))))) (q (q (q (q (w 0x118c40b83a713de 0x16c40cf436b90c2 0xac40b943a78736 0x19402d891a8563) (w 0xdac0788d5280b7 0x100c36e86a28757 0x174c211805502c2 0x376435c41618696)) (q (w 0x7d423a43ad8c5a 0x8ce119861c888f 0x118e3b28b2f0f59 0x210a237c0d10a95) (w 0xfdc0df44758252 0x822121c24b0486 0x1542125c9030a86 0x12620b6c52702da))) (q (q (w 0x336c12b43f7839a 0x120e0e88a4a88f7 0x85a243c3b30981 0x74412b84f905ea) (w 0x49210bc0d10506 0x11ec00e412580fa 0xa2c1fd82dc85eb 0xa0c0e8829909f2)) (q (w 0x34417a8445023e 0x7410b829508de 0xa6415a82c88533 0x85e00e8217052a) (w 0xa56077833d0299 0x85c050c1d10141 0x88416e421781a2 0x344050429981a2)))) (q (q (q (w 0xb2606884768143 0xb442a184490b89 0x3441788c8118be 0x55400c8aa281a3) (w 0x66c26284db009a 0xdac23c86b9033e 0xfd41f785f685bb 0xa0c49882e30ac6)) (q (w 0x74414080b504ae 0xb6616c8ad885c7 0xabc5d784ff0c39 0xbd625183f685e3) (w 0x2e46c58125151d 0x135c14143ef9032 0xfde163888287eb 0xc416b83851095))) (q (q (w 0x28ec07788190676 0x20cc3c28c251456 0x1142a385030172 0x137c2aa43858a8a) (w 0x2c60588c7e87f7 0x11de33a821d0861 0x131223dc54710fd 0xe22195ccb30656)) (q (w 0x10f44914489844e 0x25604a81a300ea 0x1a2a21eca3b1051 0xdac347448b86d6) (w 0x123e1b58690891b 0x1b62249c36b0dad 0xdac4ab449586d6 0x12861b586da8933))))))))) (q (q (q (q (q (q (q (q (w 0x1a22251c36b0d09 0xdac5cb44a586d6 0x12b61b58dba894f 0xbaa14dc36b0535) (w 0xdac5b042eb86d6 0x1de1b58076895f 0x542258c36b0b41 0xdac00d415186d6)) (q (w 0x12ce1b58a6e8037 0x31a009c36b0025 0xdac04f40c786d6 0x22e1b5808a813f) (w 0x35a1b0c36b06c1 0xdac00040d786d6 0x2961b580a48003 0xdba035c36b00d5))) (q (q (w 0x2bdc1bc436b86d6 0x19a4076832e86df 0xcc015844c81db 0xce1af80448057) (w 0x35a25fc6c90089 0x73c01640d78ad6 0x42e054810a805b 0x15542a9852b0965)) (q (w 0x132622c8730898f 0x2ec2267c4a30931 0x84610c821114c6 0x2a6419786270981) (w 0xeca197c34d01fa 0x641d9c3dd084a 0x28ec1fd8551009a 0xfee07e84c1125e)))) (q (q (q (w 0x13461a48b6f0cd1 0x65a26ac4a30d19 0x34fc059407580ea 0x4040ac848e832f) (w 0x67429580c7020e 0x13862a98555033e 0x6aa275cb451051 0xef42ca858f03f2)) (q (w 0x152423786c10996 0xe6a0fcc5af0a8a 0x9045f0427184e2 0x1e140b283788483) (w 0x373427a803c877b 0x2c2c1de88550682 0x212c514831f03ae 0xad415c8d8b07a6))) (q (q (w 0x149c33f8d370526 0x157429687850d32 0xf62a48875096a 0x2b040eb85d107e5) (w 0xd0661d822706a6 0x34dc34085e5007a 0x152423781ab0a4e 0x6ac1a0403d8a8a)) (q (w 0x34dc2a2854908de 0x9c21a0c6810bca 0xf4c4258b0b10aa 0xa4c15a82b91b16) (w 0xae669b85490682 0x11fc2508401091d 0x143c2408511002a 0xd060a58bd10336))))) (q (q (q (q (w 0x187c1498a1f0085 0x77c00f859901ae 0x1b3c560887b0ab2 0x138c22783410f0a) (w 0x15442a9838b09ce 0x2f42a2846f1106 0x1f3c43b84b50aba 0x7e301854910ea)) (q (w 0xae400f8a750375 0x151423781ab10ea 0xf601e854910fa 0x17b40fb816f0771) (w 0xf42f38247137a 0xf62a4854508de 0x212c14981f904e1 0x1d7c1138a1f051a))) (q (q (w 0x2f8440c89ad0712 0x27c3c2865d08de 0x1f43e7887510ee 0x151447380ef1202) (w 0x20cc05e84b50aba 0xb640fb8549007a 0x10e2a4854508de 0x18aa06bc6cf03ad)) (q (w 0xf4c321833b0b52 0x13cc0dd416f8cfe 0x15640b78527003e 0x362c06b8ac110f6) (w 0x21f42a2846f0356 0x21dc04f87850086 0x239c07787cf10ea 0x20cc05e84b50aba)))) (q (q (q (w 0x206200fc549007a 0xad445c828d0912 0x5be15787408087 0x1f40778043003e) (w 0x27c48088e70f0a 0x12d42ae80bd08de 0x20cc43a87cf10ee 0x15242a2803d0cba)) (q (w 0x17841058680803f 0x151411f8c9312e2 0x6b201ec1ff0a92 0x2f8426985cb00de) (w 0x7fc0d580310612 0x15142a4846f03ee 0x11bc0fb81ab007a 0xf62a4801f0a8a))) (q (q (w 0x15240ff8a190481 0x133419d4043807a 0x18ac2cc82d70cea 0x318443e855919e6) (w 0x11bc0ed8d0b0c86 0x6b62a4887b0a8a 0x11bc0d684311bfd 0x6b60e985450a92)) (q (w 0xcf46ff86b10235 0x74c2a2854908de 0xd74630887c8237 0x6b4441811b03b6) (w 0x7c43f854508de 0x1524021887b007a 0x177c1498d868237 0xd7443e82491c36)))))) (q (q (q (q (q (w 0x17f444141ad8b36 0x114c54287d1035a 0x11bc0ed81f103fa 0xf400f887f0a8a) (w 0x46c2a4804310f6 0x1f44ba865c807b 0x4745ed819f0336 0xf419e833901de)) (q (w 0xf62a480bd0a8a 0xb840778b150c59 0x190c17e883311ce 0x24dc4a884f700ce) (w 0x7c01e88190aba 0x15242a2846f017a 0x4d42ad4043896a 0x10c3af89ad01ee))) (q (q (w 0x206425a855d017a 0x114a033c549007a 0x24dc27b821d0fea 0xf440c81470ebe) (w 0x19e0338549017a 0x128c50f82551095 0x1e1407f875f009e 0x239c4d68389002a)) (q (w 0x19745fb8901013e 0x46e3e788771066 0x139c2718b690941 0x14144dd86bf061e) (w 0x21dc425842f1c7e 0x47644188190f9e 0x39e428880510115 0x287c3c2852d026b)))) (q (q (q (w 0x1f3c0ce8481023a 0x1d7c033887f04de 0x11bc43a811b028e 0x157400f81db0a8a) (w 0x2f407f8105096a 0x66c2a4803d1032 0x20640ed811b11da 0x12d42ae8875007a)) (q (w 0x15242a2846f017a 0x14b40a5813480cf 0x46e3e787850832 0x2544021821d0105) (w 0x46c50f842f126e 0x41407f80f70ebe 0x19c16b8333065a 0x12d42ae80bd03b6))) (q (q (w 0x7c43f826f10ea 0x10e2a4803d1032 0xf5433282230225 0xc7417682fd03f6) (w 0x11bc217893712a2 0x287c2a484b50a8a 0x7b418c8c1680cf 0x67425386b7038a)) (q (w 0x1b0c15382a310fa 0xcb41cd8397062a 0x151423782d700ce 0x287c42587cf10ee) (w 0x206408280ff0236 0x9bc00f887f007a 0x2f425a855d10ea 0x1b0c49640838a92))))) (q (q (q (q (w 0x2440b241138652 0x1cdc149828f06f2 0xef2048c1390736 0x21f4679887b1432) (w 0x190c31585570162 0x10bc49b89510b32 0x20c0898091064e 0x46c0bb8a1f1096)) (q (w 0x1514237810501fe 0x21d425a855d017a 0x206400f887f04de 0x20e0218549007a) (w 0x212c1d3806706f1 0x50c0a58785143e 0x157405e80830336 0x10c01e8549096a))) (q (q (w 0x212c21c837880cf 0xa3c1488293148a 0x24bc0cd807d0286 0x2f4033875f01ee) (w 0x152401e8819003e 0x1f44e1401f8086 0x20cc32e89010712 0xf440c8043003e)) (q (w 0x157405e854508de 0x71200fc549096a 0x3ad45cd838300b2 0x3c440c848d02ea) (w 0x239c4d68087010a 0x19743e788771202 0x157405e85451066 0x1d7c12e8875096a)))) (q (q (q (w 0xf62a4801f003a 0x15440cd848100d5 0x14b40a58087010a 0x1f3c43b87850832) (w 0x195c22d887e8087 0x29433f83db08aa 0x131c2a880598a4e 0x3c41d5806b0946)) (q (w 0x1f3c43b819b0902 0x16643b805880cf 0x12cc22881bb10fd 0x131c02c855109ae) (w 0x19c0aa84a3091e 0x1f3c43b8087010a 0x1a9c2dd8d8a80b3 0x131c227861d0c3e))) (q (q (w 0x564247887f162e 0x3c4149829f0286 0x67c00d819d01ea 0x157405e804300b2) (w 0x1d7c3e78877096a 0x9740ba803d003a 0x1662a48875003e 0x19e1ab8de11b39)) (q (w 0x5d402c88830716 0x743af825d10ea 0x212a02cc549003e 0x50c1b78347080e) (w 0x10c0cf819b1842 0xf402c881901ee 0x7c12e801d0ebe 0x152425a855d10ea))))))) (q (q (q (q (q (q (w 0x53c147401f817a 0xd3c18c8396807b 0x11dc37640438c96 0x38403a800c80b3) (w 0x1d60f4808a80d7 0xd200dc29f0035 0x7c03c40838052 0x21e00c848e810b)) (q (w 0x66a048c3fb14a1 0x6465940b182aa 0x241c41940bd802e 0x136c26140f18286) (w 0x124c08388750786 0x1b943d3855d0916 0xd2c2e984230806 0x125c3e7887701e2))) (q (q (w 0x156431780cb0c56 0x14c02a85d28197 0x1514257887080a7 0x122c35280bd02c6) (w 0x108c20186e50dd6 0x89c1a585d302c2 0x32c16b80c906fe 0x50c3e7855900a6)) (q (w 0x1c1a029c83310e6 0x60432289691556 0x151c3b1874f003e 0x7c3b0854d1982) (w 0x154c3b240558eca 0x74402a85270193 0x32e321801f1972 0x15643078af30c15)))) (q (q (q (w 0x331c34085e50c52 0x14ac24a8b010e12 0x2f043b184790192 0x1d9426d84d90ece) (w 0x32e40e880550ec2 0x1560658643003e 0x154064c5470ebd 0x7c0dd8cb880ab)) (q (w 0x7c02a840f09ae 0xa24170875880ab 0x1d8c00f87610c8a 0x135c65c80590eae) (w 0x13404340cb803e 0x1384058819b098a 0x1534063874f029a 0x1d8c23c80cb0a56))) (q (q (w 0x1d843b287510ece 0x135c00f8cb900b2 0x102c482808e810f 0x1d4c06480868197) (w 0x190c0e8865900aa 0x330202ac01f1972 0x15433940878a8e 0x15600f8cb909ae)) (q (w 0x11457684bf171d 0x109c46840f1803e 0x7c022800f097e 0x1c34296834081eb) (w 0x44078870501ea 0x1394274854b0f52 0x221444487d3001e 0x15426f87f50faa))))) (q (q (q (q (w 0x21c00f84d71972 0x137c007804508ee 0x135c00f8cb900aa 0x3c600f854a810f) (w 0x225c02a80d50f59 0x35600f8087110e 0x284c0a1841f11a1 0x32e407880110f5a)) (q (w 0x20e400f888700aa 0x21c039808701aa 0x3fe476846281ef 0x11e41d6883905ae) (w 0x3f465c889701aa 0x221c02a80f7103e 0x21c039801f010e 0x11dc07f881e80ab))) (q (q (w 0x354322883905ae 0x190c0438887112e 0x7c65c80550ce6 0x156043807309ae) (w 0x7c26b82831971 0x135c3fa405580aa 0x1eb40b68070810f 0x7c02a81e50f46)) (q (w 0xcbc086407181f2 0x213206ac1e5029a 0x7c44a888700ce 0x284c026801281ef) (w 0x2e4452812b06ae 0x1ae413187d710e6 0xc14038801f00aa 0x15400f803101ee)))) (q (q (q (w 0x1c406a800e80e3 0x3da038c01f00aa 0x39743ed40d58062 0x212c76283570026) (w 0x284c0cf8883009a 0xc42a387a701f2 0x356038805501aa 0x3c441832f1031)) (q (w 0x151c00f805501aa 0x2c742f0407180e2 0x1104232806f0c2e 0x17b45448443088a) (w 0x110449d40d58456 0x17b406a8a8903ee 0xc402a80f681ab 0x4e1ab801281ef))) (q (q (w 0x1543dd80670f45 0x2294009884e81ff 0x6cc02687d71132 0x3fc07c819f0336) (w 0x4e07b803100aa 0x1aca07bc0290579 0x15b400940ff83c2 0x212c02a8066820b)) (q (w 0x4c2a38031020a 0x143c07d80768027 0x1924239849f0982 0x3fc3d640678632) (w 0x71438e80671072 0x84c12d83190d26 0x19ac334839b072e 0x1f6c0388055112e)))))) (q (q (q (q (q (w 0xd5c00f8887114e 0xc400988511166 0x1d2009c01300e6 0x3a033c15702a6) (w 0x1ce00f80130596 0x207403ac38f1025 0x1d42424077869a 0x49c23880c101da)) (q (w 0x3c02a814d0982 0x127c24c86f3003e 0x1dc335866907ca 0x15442aa84251d8a) (w 0x7c009807100aa 0x111466d407380e6 0x17b40798c6b0e6a 0x15472e82ca80eb))) (q (q (w 0x4c57d801f001e 0x30603c87a280ef 0x302079c079109d 0x3c03980770366) (w 0x7c079801f0026 0x3b2039c07700e6 0xd3407e80778156 0x15403988b3103e)) (q (w 0x7c009800f00e2 0x1da039c0130d3e 0x2443dd40ab869a 0x1cc05588c30fe2) (w 0x534007807100aa 0x22ca039c013003e 0x534039881f0156 0x4c007807100aa)))) (q (q (q (w 0x1ae43b04013803e 0x1c60098055003e 0x20540cd814306dd 0x239c3ac80f70eae) (w 0x2adc3a6801f00e2 0x370a038c0130ec6 0x1dbc00d829b19de 0xa7415585a504ba)) (q (w 0x143c2938b0107a6 0x1d443b3875902b6 0x7c009876108f2 0x1bfc12189ec8037) (w 0x8c401482f90812 0xd4414a833b0036 0x404077877306aa 0x53400987610e9e))) (q (q (w 0x14fc6d4401b803e 0x39bc1f6874d0cd2 0x3542f687591512 0x11e400d85050ede) (w 0x1d6c3b0877300aa 0x6da00dc01f0026 0xe4c1c1804f095a 0x56c1b6890106e2)) (q (w 0x76c16b81e10eb2 0xd541a882950676 0x3bc3b987510ece 0x1d3c0838101029a) (w 0x13e00f80130ec2 0x17b4544846106f9 0x6c02785050ede 0x1d6c2e4877300aa))))) (q (q (q (q (w 0x1d942a580710026 0x4c3b1874f003e 0x13e26884c08037 0x6e00980c90035) (w 0x151c3b183870e9d 0x1e43ac80310ebe 0x6e009801f0036 0x1d8c038c36b0e59)) (q (w 0x1543b2875f0a8e 0x7c3b087510ece 0x128a039c0130e9e 0xba43468371046a) (w 0x3ad408081070706 0xc043ac815b11ce 0xd541a8852d0e9a 0x39742a8834915f6))) (q (q (w 0x1dcc3a8876700aa 0x1cc3b6801f0ec2 0x151c3b1875b0eca 0x4c3af874f0036) (w 0x2463618db88037 0x38a055c0c90ec5 0xd0c61182eb0a0e 0x294403b81590032)) (q (w 0x154473819b033e 0x4c3ab87610ee6 0x6c0188d9900e6 0x1d3c00980ab003e) (w 0x4cc02c40138026 0x1e1c25f88d101ea 0x44293852d1616 0x154442854b0aa2)))) (q (q (q (w 0x221c022800f0026 0x6e00f8e15003e 0x640268425090d 0x66c0cf855107ba) (w 0x226418688970986 0xeca02cc6b90fae 0x15442aa88770f9e 0x66c0cf804d0032)) (q (w 0x130c43a80738982 0x3e402c85470157 0x6e00f80550036 0x842060c0730985) (w 0x28400940d5803e 0x76c198401b8036 0x7c40be40a1874e 0x150c21640e38862))) (q (q (w 0x292076cc810892 0x1cb41ee83cf0d5e 0x1eb4079c5510aaa 0x1ea43d787a71a22) (w 0x6c02a801f0af2 0x3de00d87a681eb 0x191207cc17f1a3d 0x125438d804313de)) (q (w 0x14a4295872d0782 0x1ae42a880ef029a 0x1ebc009866100aa 0x1e8c00f87a90f66) (w 0x3d407b8d110f5a 0x15424140438036 0x6c3d680f58026 0x164688401b8086)))))))) (q (q (q (q (q (q (w 0x152c021c01f0d72 0x2ac3d34059803e 0x15402c854701ef 0xc400f814d001e) (w 0x1e4241843481f7 0x3ec018801f00aa 0x3f600d80fb8026 0x3c02a80ab0171)) (q (w 0x151c018801f029a 0x6e07e801b0a06 0x1d9c02a80f30ec5 0x6c00f87610eca) (w 0x3f600d80c90af2 0x29407fc20f0945 0xda41e0876d020b 0x149c22782e70e5a))) (q (q (w 0x15442aa8101020e 0x1d443b3801300b2 0x11e42a5874f0eca 0x15400f87610ec6) (w 0x4e00d80fd0ed6 0x56428980510339 0x41c22a80a50946 0x1642a885550202)) (q (w 0x1d8c23c80130ede 0x1d943a8876700aa 0x6c3a7801f0ec2 0x1d92009c01b0192) (w 0x3ec00d801301ea 0x39a009c01b0192 0x1f44ba801b9322 0x702028c013033e)))) (q (q (q (w 0x3bc4a4806d0d62 0x1ea401481ff00a2 0xa600f800f008a 0x20044ba8dfd0035) (w 0x7c0cf88e700fa 0x6e009801d03fe 0x6c02ac0ef17c1 0x117a00dc013003a)) (q (w 0x1b7c0d584a50372 0xf7c00c83c71756 0x2c402681431002 0x2a3c51d8917098a) (w 0x7400d894f0212 0x11e400f85790026 0x152c0148359129a 0x6600f8013003a))) (q (q (w 0x37f419c86b10f61 0x7c007804503fe 0x4441eb401b8026 0x1f44b88dfd17c2) (w 0x7fc009801f033e 0xa6009801d00aa 0x254c42880910735 0x253c34d806d951e)) (q (w 0x642a3801b0052 0x2534009801d003e 0x66009801d0036 0x246014821b0181) (w 0x244036c06d103d 0x7400d80190052 0x72048c7a70026 0x1b2060c01317c2))))) (q (q (q (q (w 0xc14084881d01e6 0x3cc3d540c9803e 0x3bc06080c90f5a 0x2442a3830500b2) (w 0x15e4009801d0036 0xd9a00cc019003e 0x389416a831b00b6 0x37fc2a38057047a)) (q (w 0x4445ed83070556 0xc24218802901de 0x7fc6fe8be11aee 0x6e00c8013003a) (w 0x5c0f6848d0d6d 0x54c6c08333068a 0x1f3c40c883305c2 0x67c026857904de))) (q (q (w 0x10b200bc84b0336 0x5c014cc8f18c6 0x66c0cf814300fa 0x7c007821b14ca) (w 0x6400d801d09ae 0x17c2ef40178026 0x8fc148828d04d2 0x1f453287f5085a)) (q (w 0xb7441b405b833e 0x76c19981b905c2 0x614043842d0582 0x3c0cf807d0336) (w 0x135c02d405f803e 0x246477889680b7 0xa4048805b00bd 0x66c0cf814300fa)))) (q (q (q (w 0x299400d8579003a 0x151c009801909ae 0x2ed40ce405b802e 0x61202fc481161e) (w 0x172402f81431756 0x4243e081070202 0x2941ff850c8193 0x83c24784a3018e)) (q (w 0x207c26d80c9104e 0x40408384570f82 0xc1402d84b90212 0x4c00e80170a8e) (w 0x5e00f801b001e 0x7c00d80ab001d 0x6c007821b002e 0x3cc40f405b803e))) (q (q (w 0xc1402c810908ae 0x3c00b805b0a8e 0x5e2bc801f0036 0x444183401b8f4e) (w 0x3043398d770862 0x16e009801d03fe 0x1ea43d08aa717e1 0x323a060cd11003e)) (q (w 0x32600f87a904c2 0x30406482fd1871 0x135c532805b0f3e 0x1ea400d8d1101e6) (w 0x7c00b87af0f5a 0x642bc8013003a 0x66c1c884c0802f 0x11420884668033)))))) (q (q (q (q (w 0x1ae200dc013003e 0x20dc40088130212 0x8a202dc01f001e 0x8fc14582910892) (w 0x39e3678b0a8183 0x6e00f801b001d 0x20cc64085231755 0x44445c40f583ee)) (q (w 0x4c0758be30852 0x4c485809b01f7 0x137405540fd9212 0x26fc0cc810d9106) (w 0x6c07e8113843e 0x7c2a589091272 0x4c00e801703ee 0x4c07a801c81fb))) (q (q (w 0x46e00f80f58a96 0xedc08d83f70065 0x21d400f801701fa 0x3ac09b83f281fb) (w 0x2d3208dc9090026 0x424027411d8212 0x212c441881909ba 0x24e408d89090036)) (q (w 0x7c2a580fd0576 0x4c00e801703ee 0x24e400d811b00da 0x7c2a589090576) (w 0x4c00e801703ee 0x5c07a404f81fa 0x275425540f5803e 0x11ec43d8883025a)))) (q (q (q (w 0xcc43a801f0a96 0x7c00b804f01ea 0xcc56b82388067 0x5c0fb801f0a96) (w 0xaac630863e809f 0x7dc00980eb02ba 0x149c58583ee81eb 0xedc2aa855309ae)) (q (w 0x13c07a80450a06 0x7c2a589090066 0x4c00e801703ee 0x2a3c033811c809f) (w 0x21ec3e788191476 0x9bc02780a31066 0x152c48480f5008a 0x7400b81f7003e))) (w 0x7443a8c610026 0x13e00b81f70026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14362787926),(8,136903090692231),(9,152),(11,15503720563),(12,66499000662484398471634966),(13,96218811285590),(14,1425561),(15,215),(17,9187577551823085830258),(19,69521204585161304847884436),(20,75263602106719857513021582),(21,936862535503896711),(22,8634098645877877235881),(24,1581239),(25,9150643519734953173023),(26,8634008573885799587975),(27,8523220017002620796958),(30,810744151335379086),(31,1085494516071653490),(32,8670987641970541060266),(33,8043712724488055087126),(34,14362820694),(35,1121499123834839191),(36,70427898675125208245993606),(39,8670897561732327039007),(40,56524034363536094861189142),(41,62263922943232146711986203),(42,127005875363863),(43,7637758287067730985106),(44,981847946591658006),(45,74961444434292740163321887),(46,64080706283422559432220811),(47,19109802615014026643703779301288722438),(53,544748025146276650297196699793),(54,9150449851750394028063),(55,127006882013353),(56,284756435760206055206260326431),(57,62263258774868302879776790),(58,74962293205222906997899439),(59,36574212297355938035589142),(60,14362878139),(61,475423382503541968087664427144),(64,72846414644858892733243561),(65,8634040110628063273095),(66,1581243),(67,16711589977),(68,1035952721415782575),(69,13903901385238838151036934),(70,121510330515570),(71,14228750536),(72,981886979790856219),(73,8486434621845811880075),(74,524949145984545636301342449809),(78,8892172917275381571719),(79,30226724568576032986357789),(80,6456653190564138967062),(82,14315123814493904920648),(83,124258908258418),(84,16443154546),(85,927789907588669462),(86,9003029023752843591794),(87,1053963273715146890),(88,50029859618835),(89,1058470170803470504),(90,134155587002482),(91,9150517408498885935224),(92,737310),(93,96218610016391),(94,517972787932028935),(95,16617195864489124568339110882378334214),(96,1058459723631009958),(97,1080969475833340048),(99,15052993577442018517068),(100,9187451429043353378846),(101,616565172036668534728856821929),(102,9150666030035837779998),(103,134700644655253),(104,8670987648018593210482),(105,1103506163989913714),(106,1121516166265086066),(107,132504574402717),(108,14161666199),(109,981887534513750159),(111,105563586183232),(113,9187320822455069958316),(115,136902620913821),(117,824258249356419210),(118,71032730763028720015237292),(120,1786062),(121,34760380900124920679956567),(123,113255603953686),(124,75262384594584995663503430),(125,72846451425750999872127110),(127,963149692687377280480303005702),(129,1035927976699158551),(130,145657470359732989718342727961833950560262),(133,8855419057759646556274),(134,9150512855415328595990),(135,517972787932512298),(137,9150512902145244323871),(139,9150666030035837517872),(140,8486322025807008301209),(142,4243142982560062423071),(143,1121528812326477993),(144,100617461874802),(146,1121515066216488975),(148,1080966727188471920),(150,66526963794007),(151,977328953398583327),(152,70730646931578211273465906),(155,132503433502889),(157,66800826086393288456257672),(159,9150449851753615007760),(162,981902376779784335),(164,1116994972639232031),(168,279804675603064521460401061917),(175,1121515062189375570),(180,842273747377660018),(183,132502896615581),(184,100617462112370),(188,102816485367922),(189,99517816004722),(190,100617394946216),(191,128104312660038),(192,3579082731498989117471),(196,927841584702742610),(197,136905640812658),(198,73752629421246096021512306),(199,134155586912370),(200,134154512908402),(203,1058456975187476648),(208,74960485203600907333984314),(211,129208120270962),(216,134705409581170),(218,1819518574713471015),(222,842273747377504394),(223,94018043199622),(225,124804368777350),(227,92918531571846),(228,95117554827398),(229,124809335431282),(232,16712114290),(234,981886983817388059),(236,71032915262005098922950770),(238,16443416690),(239,58830449418317),(240,102816619585650),(241,100617327632498),(243,9187564034976889798686),(245,102815745957910),(247,9150639008438073245744),(249,74962256289195864613126192),(251,15436898419),(257,1103511113872875695),(258,100067437764751),(259,1116998272918429726),(260,1035927981128999046),(262,1017928977057505394),(263,481935193410887691),(266,129757070663794),(267,136903828775026),(268,136903694655602),(269,927841584635174935),(272,124259378307186),(274,1085496718316134569),(277,16175161520),(278,8043600134497370824774),(279,102814673166450),(281,1085497266796888209),(283,102816619511922),(284,136905372819660),(293,71032878246906568029356166),(294,1017933924591100018),(295,102816619479154),(296,1053944578930204810),(299,16712007794),(300,2332724718724998253256490438705158),(303,1040445325121503367),(307,594281949503914164038923059250),(310,1794078),(313,65894353213230434428338207),(314,842259452384034912),(315,8338874179505261527154),(316,9150449853955188408377),(317,1121526064285810802),(318,124257364779122),(319,1121528813870252205),(320,16711909490),(321,16711876722),(322,1121520564311597170),(323,136904970133618),(331,131957100290162),(332,1121520566660702322),(336,1085496717980688559),(338,66524815892497),(340,14295474290),(341,837770147750289523),(344,8338910191807794069618),(347,842269348122902642),(351,8634112156672665083962),(352,8633913992245639692430),(353,842269348861263986),(354,8634112154473641828406),(355,66526963753040),(356,1099002568523849842),(358,71031291772857637833588850),(359,842273747041992818),(360,8043744285425212391538),(361,463924643528056905),(366,284757040223115861967535071254),(367,136904365981810),(369,1121522765415161970),(370,1121523315305422962),(371,1121528812863611072),(375,786522),(376,72845455288060222754848910),(377,1058473471284396146),(378,8671005662966522962093),(379,102816619380850),(381,8634112117639264075814),(383,14765432946),(385,66526963753016),(386,119861129666661),(388,127005875372207),(393,15839174770),(395,8855301948774091194429),(400,7637758287066455728262),(402,8892123343589384847416),(404,292764215570391063),(405,284758551601733291993645637683),(410,9150566931047121608784),(411,810745251450986635),(428,1117012560395837527),(429,571994192503022884788084400151),(430,4464630041924447559718),(432,2292159902540046377447467346436130),(433,9150566962938932068410),(434,15839486155),(435,981886983817388054),(441,517967839459205205),(442,1099007517198622834),(450,14698365084),(454,4243192539750297198647),(458,4243233078744281964594),(460,8486344547104082747565),(462,132505044361392),(465,106114617385105),(466,106114617516192),(468,41376988307056557189834117586112340082),(471,10402127894),(474,539804425902567862544498770054),(475,131955220938833),(477,72846304045474638944657577),(482,15839404129),(484,981886985562406926),(485,7674777890850203615367),(486,4464621029226963460152),(489,120958292951208),(490,1049437680969285774),(492,4464621025927757307959),(496,9150548884212012007446),(497,12147638365),(499,132506923507916),(500,136903761952921),(501,70730646931577659638300702),(502,132505379938511),(504,1080983221607956624),(506,16711041113),(507,1117005963795816528),(514,990912328102002771),(518,842273747176325270),(521,1058470171138973835),(522,8670956114573656211590),(523,8043622688235273388188),(526,98967590625448),(528,58830449516621),(531,842272097640358027),(533,62128917159984),(534,810744151738220686),(535,1117005970171936825),(536,136901748514982),(537,111611974123661),(539,8154379702874804502676),(541,136905372786869),(542,8855256872091256086554),(543,614090803558139187331616596134),(547,1085494515534733454),(553,98967590600871),(555,8043744286519219970071),(558,9187464939842236178462),(563,842273747377684630),(564,932341891634372743),(565,8486322025807343861928),(566,8855495628299160641650),(567,14631420018),(570,1080964527627829306),(571,1121515067021910185),(574,70729023424472431063023751),(576,53332421484570),(583,1841990940500246534),(584,1080943081916432414),(586,1824012830304206920),(588,1747451636638908488),(590,132503701938349),(593,1751918947952836614),(600,36574212409954727766007896),(612,6862837375895211745338),(615,247613398103517339262421909510),(618,247603725516224686323537100806),(629,8855274924974552252467),(639,130304208887976),(642,4464621025927824416824),(645,842273747646120104),(650,127005875388569),(654,9150670557827942711496),(663,132506923434153),(665,1053968764360220768),(668,981886985562751063),(673,1058448728514699406),(689,15705358563),(701,74962256235126279530823767),(709,986391134678147211),(725,120958360051880),(737,1080992019110232232),(739,1117024664621220008),(768,1080994218401956012),(771,869290946961055897),(799,98968060395688),(833,8117288054694580789395),(835,8633913992245169733770),(844,102816082534539),(845,1117005963795832919),(846,134156526633137),(856,102816082608267),(860,517963990832963606),(861,842273746773524627),(862,16712106073),(865,3288653839),(870,13758734493),(871,14832697501),(881,100617461899411),(884,932356183070220359),(896,1035926881885814886),(911,102815948316811),(912,1116972981198831736),(913,1103484724587069579),(915,8043483056850581823504),(948,16712081601),(974,8633913992795529773222),(1000,113259496685702),(1006,80273610948704),(1007,119857236893723),(1013,409875398537764893),(1018,16711876789),(1024,1117010367815032890),(1076,1085468127255666827),(1079,1058442681200550027),(1116,100617059377302),(1136,1117019159009239136),(1139,50031738740758),(1140,1117012566838542358),(1145,544999334170386520),(1146,102816619577490),(1147,1080943081916342302),(1150,1053962173196869770),(1152,50031738740750),(1157,100617059246215),(1162,8855419025868775497821),(1163,409875398806396959),(1166,50780788071051228687237254),(1167,62128917250065),(1177,132506923630800),(1178,1085463728873414795),(1181,132506923581642),(1182,963850593868234838),(1191,1117010367546597430),(1197,120409073991819),(1200,72543408422209337580191886),(1201,16174817455),(1204,517964540790104090),(1207,1085494517078286505),(1209,8486484121853924925523),(1214,1053905541636317214),(1219,121510666248348),(1224,102816619372691),(1228,72846414644858892733243558),(1245,66524816007216),(1246,132506923581610),(1254,517967838720778295),(1258,958557),(1263,100616656593031),(1287,1022419930287661190),(1295,12953297049),(1296,414381198463688735),(1300,134702725243050),(1305,129207784562893),(1309,47832447049754),(1320,396364600662482975),(1331,8670987648018593210524),(1343,14831853656),(1344,1121515066753458342),(1348,1085497266527543352),(1351,47832447049742),(1354,792729753094414482),(1355,12281339927),(1357,134697892724818),(1360,120954399948856),(1374,9150665977802995195921),(1375,127005875314838),(1380,842269349196734603),(1386,963883582505574547),(1388,16175161564),(1397,842269349196734606),(1404,1085496717980852429),(1408,15772385453),(1413,16711909557),(1417,132502694854686),(1420,136905372663977),(1429,62128917241929),(1435,16376537323),(1436,1085495065290580110),(1445,16711876821),(1458,1121515062189244466),(1467,136354006221005),(1474,9150566931047121608734),(1476,1058448728716075162),(1478,1085495065357066328),(1487,819754099772031030),(1490,436899197137166362),(1497,8486322025257252274310),(1500,1085463728604979342),(1508,14765400237),(1511,12550750355),(1515,62128648749104),(1517,98416425255046),(1520,127005875363990),(1527,134155050057884),(1541,6715317457154812338207),(1550,16376357075),(1551,129207784546474),(1553,396364601467789343),(1555,1085496717980590253),(1564,98967590600734),(1567,1121530463741853863),(1571,824256600088977543),(1573,8523413693231168536710),(1582,1117025214175502509),(1583,129207784399021),(1584,129207784300717),(1596,102816216883354),(1600,1058470170803527855),(1602,788221753809838223),(1625,517972787932479526),(1626,1117024664621293736),(1657,517972787999858726),(1670,9187577558970112794774),(1672,13892272158),(1691,16175038637),(1692,522480785270988887),(1695,124806650757288),(1708,819707914578288666),(1723,127005875388591),(1725,69823804974949733793865862),(1729,120409946644614),(1730,102816082665619),(1733,113261778665640),(1746,98967590600800),(1762,10133692442),(1777,1067480117562171565),(1779,9150287675434228965406),(1790,127005875183751),(1791,837770148085809267),(1808,70729798237268071574225031),(1835,2398342472750273388566),(1838,66526963761208),(1846,53332421509149),(1847,436899197137412125),(1852,62128917282833),(1867,391845606865494045),(1882,824191721117311002),(1883,6751801097391148605466),(1884,55314112063901584438059034),(1890,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082629 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2e245a580cb0c7d 0x148c28b8b0b07d2 0x91c62f8c81183e 0x7c2a58033009e) (w 0x5c0fb8013003a 0x26ec14983248067 0xcc13680f0809f 0x24ec22480fa8067)) (q (w 0x7dc019890b0826 0x19e009801d002e 0x28e23c8a2107c1 0x229440e83491511) (w 0x3bc0d080a3109e 0x39459b813d0c86 0x10741fc8527130e 0x14bc499851d15b2))) (q (q (w 0xff422083e70472 0x7c2f689bd1276 0x309c00d8af90a8e 0x5c0fb80330826) (w 0x28e0338013003a 0x16e2a3805b0f41 0x6c2a380a30a71 0x7dc0198413184e)) (q (w 0x19c009801d002e 0x7dc009801d0542 0x11242164067802e 0x3ac07682ab0166) (w 0x1eea051c4130026 0x253c26e80b3922e 0x81c28287b68197 0x17a07ac7a30f76)))) (q (q (q (w 0x42408081070f82 0x32c07a815b0d72 0x20741a4850480bf 0x213c1ac88a51142) (w 0x172400f805b00be 0x28c209801b0a8e 0x7dc019806718c2 0x17e009801d002e)) (q (w 0x128c04580a51cf1 0x67c1ef83c302b2 0x131402c819b0162 0x20ec3e288130212) (w 0x9bc3d08843107e 0x22e23c8013003a 0x240433a807d07a9 0x5c0fb8c610fea))) (q (q (w 0x2d9207dc013003a 0x28c07d879f05c2 0x104c630801b08f2 0x7400b81f70066) (w 0x28cc1f440fb8026 0x6c2a3808b01f6 0x19c63080a30826 0x7400b81f70066)) (q (w 0xf5207dc05f0026 0x135c33a86730cb2 0x115c0cf805900fa 0x7c02f80fb0f56) (w 0x28c209801b0a8e 0x5c0fb803318c2 0x151c29c8013003a 0x318405184130036))))) (q (q (q (q (w 0x7400b81f70066 0xe409d405f8026 0xb54125867f14ce 0x11040e7837b1452) (w 0x320407680410892 0x3184051805f048e 0x74019854700ce 0xce00b81f70026)) (q (w 0x234c19d82d70729 0xe600f804509ba 0x128a020c3d30675 0x3dc02fc101020e) (w 0xb4c1b984990096 0x77c07584dd025a 0x2e46c588830ab2 0x21dc3e7887d07ee))) (q (q (w 0x74155804510f6 0x3c4281801f0026 0x2a02033c0170066 0xcf2051c67502fe) (w 0x135c07b80ef01f2 0x12dc0af40a38146 0xdcc26740eb89ae 0x3dc2a881010842)) (q (w 0x1f442ac804b01d6 0xf0c43b87cf10fa 0x21ec05187a70782 0x114033817d0dc6) (w 0x4c00e82ab1216 0x19e00b8033003e 0x74033801718b9 0x5c43d40a38026)))) (q (q (q (w 0x3ac2cc8b8c81db 0x21f42ac8cb319e6 0x28c6ff81db01da 0x7403381d3055e) (w 0xcc00f80450026 0x41c24740a390ea 0xb7424080c70202 0x149c02040c781e6)) (q (w 0x1ae428780eb81de 0x1fd446640ed82b6 0x1c0407684d709ba 0x1ecc44e8973107e) (w 0x23a2076c01f008a 0xd6426e803901de 0x10201cc01f008a 0x149c022805901de))) (q (q (w 0xaac07680390aa2 0x28c2a38013003a 0x106019801f002e 0x2c216800d0769) (w 0x362a38013003a 0x3ae02c80eb0aa1 0x1140068041010e 0x28c2a3890b003e)) (q (w 0x106009801d0556 0xfa2063c20f018d 0xabc62e82e7073a 0x5c009801d0082) (w 0x27544b440418146 0x1eb423c80910c52 0x151c0208533112e 0x7c00b80450146)))))) (q (q (q (q (q (w 0x162c2a540418066 0x7c00d88690a16 0x7424e8013003a 0x9144ad40918026) (w 0x6fc51440a38e42 0x19cc071858b01db 0x135c26e80a3008e 0x44408a80f70a96)) (q (w 0x4c00e846701de 0x24424e8047803e 0x7aa048c013003a 0x6c233824501de) (w 0x127400dc01f0f52 0x1c8412280b68147 0x38c39180ec81f3 0x137407c8b190ce6))) (q (q (w 0x4c233811109ae 0x151c23380ef00b2 0x7c04880a30106 0x7424e8013003a) (w 0x1443d640918026 0x4c00e80ef022a 0x27435887dc80a3 0x7402884670d76)) (q (w 0x314058409d8026 0x83c31483110002 0x225c3d68479072a 0x32cc1e188750a8e) (w 0x22ac299809d03b6 0x24444387db115a 0x5c191804106be 0x122020c033003e)))) (q (q (q (w 0x19cc33a8bb9063e 0x220c58c800b0412 0x4c00e84d709ba 0x24091800f002e) (w 0x18400f80030082 0x624293840480c3 0x19403480610aa2 0x3c400f8041001e)) (q (w 0x394024867480c3 0x13744418b190016 0x24091800f09ae 0xe1400f80030082) (w 0x4c00e8061126a 0xad4104400981e2 0x1494031828d0522 0x15440c4852708e2))) (q (q (w 0x1841c2816b0012 0x3c009801d0006 0x3c400f80170082 0x82404d86868013) (w 0x126017847c8017 0x4f401080250521 0x1c07280490043 0x11ac15d83850016)) (q (w 0x135c26e88831632 0x3c00b8013003a 0x944078801f0082 0x2a012c0330012) (w 0x202005c46b0576 0xca43cf4049856a 0x7bc0898cb30f46 0x13ec06b4061801e))))) (q (q (q (q (w 0x39403080210026 0x2c1498007070a 0x113c25e804908d6 0x3dc2aa818901de) (w 0x21ec0048251004a 0x3c009801d01e2 0xcc00f80170082 0x253c05983588013)) (q (w 0x3c26e854700b6 0x2426b82e7003e 0x1ba4116400b8082 0x2ecc034800b0aaa) (w 0x4c00e8003012e 0x7c00b8041001e 0xf22001c0090a8e 0x16c0f78559139a))) (q (q (w 0x32010c5470066 0x2ecc03e80211616 0x12f42a885270206 0x151c0078059045a) (w 0x12423582930012 0x7c0058555089e 0xc12880170082 0x86009801d0066)) (q (w 0x8471080af0055 0x15442aa8527089e 0x242a380030016 0xe0198013003a) (w 0x1872004ccf310f9 0xabc08c8265078a 0x4c00e8003039a 0xbba001c041002e)))) (q (q (q (w 0x20e440f8533071a 0xcc00b80030017 0xe00f8041001e 0x67c0a1807d0051) (w 0x1fd45cf40218336 0x7c00780210212 0x117461c402589ae 0x220c58c80250053)) (q (w 0x4c00e84d709ba 0x9600f854b001e 0x1e8c3cf8207009d 0x3c07b88830436) (w 0xa2015c041003e 0x113c015811f0436 0x7401280f70aaa 0xc020800f0026))) (q (q (w 0xe62012c01f0a96 0x740128029855e 0x5c00180410026 0x227408182dc804b) (w 0x1262015c7b30fc2 0x2c4251810f07fe 0x11e41078227017a 0x234c3f88109151e)) (q (w 0x3c4a78359016e 0xc2c000404f860a 0x209c5cf8395041e 0x42408081070f82) (w 0x2c6401084b908ae 0x3c009801d009e 0x135c2a3835f003e 0x1eec06481e68003))))))) (q (q (q (q (q (q (w 0x136426d80011a22 0x7c00784d709ba 0x1f04082882680b7 0x3c61184570202) (w 0xc9c5508b1280c3 0x12f4030879f07d6 0x8b429383c10786 0xac02d80590aa2)) (q (w 0x3c0128547060a 0x104009801d0052 0xcc00f80170006 0x202dc875004b) (w 0xcac33083df0936 0xe540368c230c52 0x151c44b87ad08f2 0x22ac40f853300b6))) (q (q (w 0x3c0198025115a 0x4c00e8029003e 0x600b80030082 0x22001c01f10e1) (w 0x19d46ff81db0b32 0x5c26b887b0d36 0x6d2004c1d30066 0x23cc1b98025892a)) (q (w 0x15641ae8455079a 0x21ec762887d10fe 0xa62a88555084a 0xb5c315855910f9) (w 0x220c686833b0c86 0x3dc43d80ef0052 0xcc00080030012 0x94c009801d002e)))) (q (q (q (w 0x12ec0bf400980ce 0x1a6c01084310cea 0xa6009801d09ae 0x3bc1db8ac90379) (w 0x21ec01480f70aaa 0x1e9c0048047039a 0x4009801d0006 0x56c0634003802e)) (q (w 0x22744b988c7107e 0xe2004c7b30fc2 0xc140228009010e 0xaac00b800d0a8e) (w 0xcc009801d0106 0xaac0758003003e 0x151c0228013003a 0x3fa006c01f0006))) (q (q (w 0x6040528101020e 0x1eec46987f108f2 0x1374400835911d2 0x239a014c04509b6) (w 0x25f415f889f0976 0x76c2c08cf30b06 0xa433a8dff0b32 0xc14022800909ae)) (q (w 0x7c01980030a8e 0xa600681d3002e 0x19fc23c85591535 0xe629388a511a6) (w 0x10644f87e500e1 0x11e3f480711141 0xf3447981b506b9 0xdcc1698495008e))))) (q (q (q (q (w 0x155421280410ab2 0x941ae40418aa2 0x14a422a83cd11e6 0x10468887b70f6a) (w 0x109400f8547060a 0x4c2012c5510aaa 0x343419d864305ae 0x3bc01280390083)) (q (w 0x94c01480590aa2 0x740228009001a 0xc2a383050026 0x7c00b80330002) (w 0x1e1c22c8e6c8013 0x24f4564871f0e72 0x7c442801b1322 0x3442006c5470026))) (q (q (w 0x11dc01080e30192 0x10c26b84dd01f2 0x151c23380ef0222 0x7c009801d0106) (w 0x4c416b88f48037 0x2dc33989910c86 0x151c00984d709ba 0x3cc44e40298476)) (q (w 0x9402080b68073 0xa402c80ef0072 0x3400d82530476 0x20c18280090252) (w 0x4c00e80030a8e 0xcc00f80170002 0x239c54b83948007 0x21d42a388970f5a)))) (q (q (q (w 0x2600f88871072 0x2382006c051067d 0x340ed82fb187e 0xe5431482d70c86) (w 0x21d42a3889708f2 0x22ac45785330012 0x40018887115a 0xe019801f002e)) (q (w 0x962004c21b01ed 0x18bc361804d0856 0x2a3c51d811d03d2 0x20cc2ac800d85c2) (w 0x21dc3e7887d1032 0x1e9c00484db10fe 0xcc00b800110f6 0x2600f8003001e))) (q (q (w 0x210200dc4eb04cd 0x9644f8827122e 0x29410787c100bd 0x22c1c6818111ce) (w 0xac2ac830508f2 0x2072014c01f001e 0xa43eb8837001a 0xac18280250ab2)) (q (w 0x242a3801b001e 0x5c01980010006 0xe343d0400d803e 0x3c688879f12fa) (w 0x2cac0064025803e 0x151c015801b004a 0xcc00b80010012 0x2c00f8003001e)))))) (q (q (q (q (q (w 0xc0078033002e 0x14c51d4009803e 0x1e9c43d887d1032 0xcc00b80f10a06) (w 0xd7c00f8003001e 0x494010400b8012 0x34e2006c109151e 0xb1435e881d0c86)) (q (w 0x4c00e804f001a 0x135c2a3801f001e 0x1eec23c815e8037 0x136c00d8d1112fa) (w 0x2426b84dd09b2 0x7c00785470056 0x5c001800b0066 0xc9c1b0839a8037))) (q (q (w 0x1edc1f5852905b6 0x34443cc87a30f3e 0xf041e184bd00c2 0x1642a88555045a) (w 0x151c182802b0036 0xcc00b80010016 0x600f8003001e 0x2e52884d70019)) (q (w 0x11e4036812f0019 0x21d42a388970f5a 0x3c0048001103e 0x7c009801d0006) (w 0x3c23c8e6e8003 0x4018881f003e 0xc50f877c8007 0x401880131026)))) (q (q (q (w 0x42450f83668007 0xc400780130006 0x2001c01f0002 0x7c1394009810a) (w 0xc50f80010062 0xe00080130012 0x1e00384531895 0xe12004ca1f0025)) (q (w 0x7c001800900f2 0x7c00340038002 0x4c4b1801c800f 0x6e50f8384802f) (w 0x1dd423c87df1749 0x3c468887ad0f42 0x7c0008031001e 0x4c0008a1f0006))) (q (q (w 0x1e400980010036 0xce2000c001003e 0xe00081ff02e2 0x207c409809f0ef9) (w 0x42422b88210f82 0x6e0ea80450336 0x4c00e8dc517c1 0x401f402183aa)) (q (w 0x16bc2228b38804b 0x8400d402984fe 0x2a40c84021803e 0x4090817101b2) (w 0xce00f83628057 0x7c09b8c5d05a1 0x137425840398002 0x1e4c3c68797007f))))) (q (q (q (q (w 0x1140008eb70f1e 0xe475c801f03aa 0x754009801d0066 0x7c00082e28067) (w 0x85c021c2d10083 0x40158033008f 0x7c010801b003e 0x8600080df08de)) (q (w 0x2f6c19b84c9058d 0x37f46bb8be10612 0x11441c884708ea 0x4c00e8003003e) (w 0x1366f186808067 0x24040cf81e306b5 0xd403e8097076a 0x400f80c10582))) (q (q (w 0xd6009801d03fe 0xc2447382b30af5 0xd41688abf01de 0xcc00f80450002) (w 0x4c00e8003004a 0x225c02a88e6806b 0x740128033006a 0xc8416040338026)) (q (w 0xea46bb8be105a2 0xc0198011042e 0x74000801f03fe 0x12c423a40038026) (w 0x20fc41d88471002 0x4c00e80011072 0x16ac1464011803e 0x60429380339792)))) (q (q (q (w 0x22e4168890100fa 0x4c00e88e701de 0x135201ac001003e 0x25439e807f054a) (w 0x22cc36682a9011e 0xb4401a87db114e 0x4041c083831172 0x239c75a801501de)) (q (w 0x114000815b1202 0x4c00e80390022 0x12c44504011803e 0x225c44e88a506b2) (w 0x7c02280111132 0x84001802b0072 0x4c00e800108de 0x217c01f885a8023))) (q (q (w 0x44429885110ae 0x4c00e802b0072 0x11bc001801f008a 0x7c02340118002) (w 0xc008800101aa 0x1da001c00108de 0x9e440080118212 0x1140008813108e)) (q (w 0xf8c0c04015803e 0x400a806d006b 0x4b201fc01f008a 0xfc44b88a507c6) (w 0xfe00f80450002 0xefc0258455017d 0x165417986871052 0x2e7c1ea81f5088e)))))))) (q (q (q (q (q (q (q (w 0x208400f80450002 0x73401940478f82 0x253c2938555008e 0x1f408481070302) (w 0x2404473806d0902 0x4c00e801502b6 0xce01f801f008a 0x20dc45283491cad)) (q (w 0xcc427881d08ae 0x112c4b74033803e 0x5bc168403f888e 0x11e000801f007e) (w 0xd2019c0030065 0x7741f640358002 0x1d40168049015a 0x7c62e82d1056a))) (q (q (w 0x12c441640498002 0x10f448b88251042 0x7401a80490196 0x114000846f0026) (w 0x540ad8033003e 0x7c022806d0006 0xd2405040158006 0x213c40e8457114a)) (q (w 0x7c009801d002a 0xa416840038006 0x410b801f0876 0x51402e8686802b) (w 0x16243ce80c30346 0x13e416486710b0e 0x74c10c818b050e 0x42378015003e)))) (q (q (q (w 0xb92014c013003a 0xa0436686cf07d2 0xb44019c0010026 0xc10b801f0052) (w 0x39a01ac0010042 0x4009821909f6 0xc10b80350086 0xe000801f0042)) (q (w 0x13740008a7f05fd 0x1eb2010c7ad0f76 0x23dc1634035970a 0x7401280370087) (w 0x1eb400f80450026 0x3d2012c0010f76 0x8401a8025008e 0x42378013003a))) (q (q (w 0x7c02287bb09ba 0x1eda010c0030f5a 0xe2012c7af0962 0x13743d980250056) (w 0x400f87bb008a 0x941038e5c804b 0x11bc009801d0042 0x1143dd84dd0002)) (q (w 0x8600187ad003e 0x1e8c01481510ee9 0x1eac3cc87af0f5a 0x8400a87b70f42) (w 0x4009801d08de 0xcc3ba40258006 0x1edc0128c3902a2 0x11bc009801d002a))))) (q (q (q (q (w 0x1e643d787ad0f46 0x85c00187a10f56 0x170a00ac0010042 0x62c27d86711626) (w 0x198400981d30432 0x30e2012c001042e 0xc00a80250082 0xe0008021042e)) (q (w 0xa5c17f80a906e9 0x4c00e89630002 0x7c00d40158006 0xb4200dc0030062) (w 0x6c30381a5074a 0x400f80150037 0x560018013003a 0x9c02b820512c1))) (q (q (w 0x3a404684a902f6 0xc4c5f785d50bae 0x261c05a81a9073e 0xa5c17f83a10152) (w 0xc400e8001003e 0x11bc00b8013143e 0x6c00180150002 0x4c00e8001003e)) (q (w 0x287c6f340158006 0x4c00a87ad0f56 0x5e001801f008a 0x1eac29687690921) (w 0x2400a87750f5a 0x7400180170746 0xb41dd40038026 0x8ca00ac01f056a)))) (q (q (q (w 0x7fc12740178576 0x63433f401b8002 0x86000801f0152 0x8ec15780db0519) (w 0x9601f8021082e 0x13743dd87eb0f2d 0x3c2a88359129e 0x11bc0128002804f)) (q (w 0x96009801d0002 0x4c00e80210005 0x33c0d7891c8043 0xb0c0918aeb0d3a) (w 0x97c5e780db051a 0x11b400f84170476 0x4001846f0036 0xf2014c013003a))) (q (q (w 0x4c00e801f028a 0x153448f87268057 0x3c19a8027122a 0x74001801b003e) (w 0x7d401580250026 0xa40108013003a 0xb42012c0250042 0x11bc01f8021093a)) (q (w 0x4c00e80030002 0x23f42264021803e 0x8042ca8cb50b8e 0x1a6415b83d10132) (w 0x9e000846d039e 0xb4411d825f056d 0x9e0138001003e 0xadc1e8806f08d1)))))) (q (q (q (q (q (w 0x9401080270053 0x4c00e800108de 0x73c16140218006 0x8c14c40258002) (w 0x410b828303a2 0x421d810a8047 0x840118003003e 0x5cc20680928043)) (q (w 0x2e240c880dd01b2 0x9f40bc85630406 0x8e00081cf03a6 0x9e11d8001046d) (w 0x11ac63c8d8502e5 0xb4411d80270126 0xae0118001003e 0x150a016c00102d1))) (q (q (w 0xac2b1824701b6 0x11a411781c68063 0x40168093056a 0x106c1f883ca806b) (w 0x5045bb822109fa 0x1ec06c818f01a6 0x26405d803b035e 0x344237801f038e)) (q (w 0x4c00e80010006 0xc41588035045e 0x8c015802d0126 0x4c00e800108de) (w 0x11ba011c0210006 0x4c00e80010056 0x401182170006 0x5e404440238042)))) (q (q (q (w 0x10da015c00104fa 0x1b3434081870306 0x72402b802f0026 0x109c6c283770586) (w 0x11bc013846b04d2 0xac00f82d10476 0x7400180210046 0xb32017c0010026)) (q (w 0x158c2a18099141e 0x11645eb8abc8063 0x3c08b81f3027e 0xa4c34e8643003e) (w 0x71c23480bb056a 0x24c01880d1042e 0x8c237802f005a 0x7400080030042))) (q (q (w 0x1415b40218026 0xc01180010042 0xb0a010c013003a 0x6c60540238002) (w 0x743d688970006 0x7c01088870026 0x4241d78024805f 0x74001801b103e)) (q (w 0x1eb400f88870026 0x8ec12f401b8042 0x6c0118da504ea 0x840018013003a) (w 0xa4017800108de 0xc009801d005e 0x1b200dc00108de 0x3562012c217005a))))) (q (q (q (q (w 0x8c6d28143004e 0xac00f88870f5a 0x94009801d0006 0x7400087ad0036) (w 0x8444380030026 0xe0018085003e 0x37c2a3842f072d 0x85400b401b8002)) (q (w 0x1e69f8006802f 0xc5c1ec81490f75 0x37c2a388190036 0x7c02280030002) (w 0x861c280028037 0xacc05d81d90f39 0x400f81cd03ea 0xc2a38013003a))) (q (q (w 0x9629e82fe8047 0x9e00180210002 0x4c00e853d0099 0xc2a380070006) (w 0x332014c021004e 0x7c0228819151e 0xae03e80030a8e 0x68c0358a950325)) (q (w 0xac34084ff0026 0x13fc134826b051a 0x7429e8d370d02 0x1c01480030026) (w 0x8401380030a8e 0x151c01380070066 0x19ea003c0210006 0x360c1d886010a7a)))) (q (q (q (w 0xc240ec81b100de 0x277c09b8d7b0a2a 0x7c00185470002 0x4c00e81f5039a) (w 0x69c112843e804f 0xc2a38001003e 0xa6009801d03ea 0x5ac03481cb0a49)) (q (w 0x14f401586870522 0x8401180270002 0x151c00f8015087e 0x740fa80290006) (w 0x95a00ac0070026 0x400380150b6e 0x2a460e8190800f 0x56001800102e2))) (q (q (w 0x18fc0cb851f014d 0x1782011c0011a7e 0x8c11f85f506ca 0xc009801d002a) (w 0x21bc0df828a802b 0x9e009801d0566 0x1eea00cc69b0031 0x21d400cc0190086)) (q (w 0x105401383850a7a 0x4dc0f880ef0222 0x7400a88b913be 0x11400185470026) (w 0xad41154015803e 0x2c040118013003a 0x41c2853d05fe 0x3840ca40278006))))))) (q (q (q (q (q (w 0x6429184150866 0x7c02280130436 0xc2a38385002a 0x81c26e8aa08053) (w 0x1754340402b8f76 0x64002851f04ee 0x114015821b0052 0x2c040118015003e)) (q (w 0x41c2853d05fe 0x21d40018547004e 0x5a002c0030a8e 0x4c00e80010bda) (w 0xbd400e40178006 0x6a00cc0030026 0x5e00a8005002e 0x1eb43c58e97103d))) (q (q (w 0x7c02280171072 0x8c0128017802a 0x5400c80030002 0x59c3414015800e) (w 0x71c00b853d0346 0x5415980bb10de 0xc009801d000a 0xfa42f9827a800b)) (q (w 0x4009828309f6 0x362a002c003000a 0x741fb83b718ba 0xc2a380450026) (w 0x22e40908007003e 0x74000810d01de 0x11400185470026 0x4340224015803e)))) (q (q (q (w 0x5e00f80030a8e 0x1c001854710f5 0xbc464289988033 0x12c443f401b855a) (w 0xfdc26e844f0036 0x640be88771106 0x93400f8547008a 0x22e400a80030ac6)) (q (w 0x5c0778121003a 0x40098007000a 0x2e4001854710ea 0x11200ac0030a06) (w 0x7c00185470226 0x81c1814017802a 0x7c02280170f76 0x1b43d64017802a))) (q (q (w 0x7c02280170033 0xfd40554015802a 0x5e00185470002 0x22e419d82e30c7d) (w 0x7c022801701de 0x1c0028563050a 0x4c00e80150002 0x5e00185030172)) (q (w 0xfd40c4847105bd 0x5c2b180450002 0xc2a38005003e 0xb3a002c015000e) (w 0x70c0df820d0a42 0x2b5417b40078002 0x7842c58c47000e 0x4c00e8001003e))))) (q (q (q (w 0x42003c0030a8e 0x220c40c842f09ba 0x3c00185470002 0x60028007003e) (w 0x7c00783030f75 0x140038001040e 0x14003800f0032 0x3400e4001803e)) (q (w 0x7c003800f0026 0x74039800a801b 0x42400185470026 0x135c00f8007001e) (w 0xc2a38819001a 0x1e9c0028001000e 0x151c43a80030a8e 0x8400480018006))) (w 0xf800100f2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h64 h79 h92 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4024,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z962,Z1872,Z2802⟩,⟨⟨Z305,(R Z4111 u39 39),Z305,Z305⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2086,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z525,Z1282,(R Z2275 u112 112),Z3765⟩,⟨Z699,Z1501,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),(R u34 Z1910 34),(R Z2911 u128 128)⟩,⟨⟨(R Z352 u79 79),Z4129,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1192,(R u34 Z2135 34),Z3445⟩,⟨(R Z560 u79 79),(R (R Z1337 u92 92) u94 94),(R u111 Z2315 111),Z3866⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2655,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1057,(R u111 Z1986 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1224,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3559⟩,⟨(R Z617 u92 92),Z1395,(R u126 Z2375 126),Z3911⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,Z2694,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4079 u39 39),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2043,Z3071⟩,⟨Z486,Z1248,Z2233,Z3651⟩,⟨Z643,Z1452,Z2525,Z3929⟩,⟨Z926,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,Z967,Z1882,Z2878⟩,⟨⟨(R Z322 u39 39),Z4116,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1167,Z2096,Z3319⟩,⟨Z531,Z1287,Z2285,Z3799⟩,⟨Z706,Z1512,Z2624,Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1025,(R u34 Z1918 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨Z380,(R Z4134 u112 112),Z380,Z380⟩,Z1202,(R u98 Z2154 98),Z3489⟩,⟨(R (R Z590 u16 16) u140 140),Z1349,Z2330,(R Z3897 u79 79)⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),Z2670,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4065,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u111 Z1999 111),(R Z2990 u62 62)⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,Z2200,Z3586⟩,⟨Z621,Z1401,(R u127 (R u111 Z2425 111) 127),Z3915⟩,⟨(R u82 Z902 82),Z1778,Z2700,Z3987⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4093,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2056,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z501,Z1259,Z2241,Z3668⟩,⟨Z652,(R (R Z1468 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z937,(R u34 Z1814 34),(R Z2778 u62 62),Z4009⟩⟩⟩,⟨⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u18 Z982 18),Z1892,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z332,Z4120,Z332,Z332⟩,(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),Z3327⟩,⟨Z541,(R u18 Z1297 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3816⟩,⟨(R Z720 u94 94),Z1606,(R (R Z2642 u119 119) u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u98 Z1937 98),Z2946⟩,⟨⟨Z399,(R Z4138 u112 112),Z399,Z399⟩,Z1213,(R u98 Z2161 98),Z3496⟩,⟨Z600,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2344,Z3902⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1735 98),Z2679,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4070 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,Z2025,Z2995⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1232,(R u111 Z2209 111),Z3613⟩,⟨Z628,Z1407,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3920⟩,⟨(R u82 Z909 82),Z1791,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3994 u39 39)⟩⟩,⟨⟨⟨Z277,(R Z4103 u39 39),Z277,Z277⟩,Z1130,Z2064,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z513,Z1265,Z2253,Z3691⟩,⟨Z664,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z948,(R u98 Z1836 98),Z2783,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4038 u39 39),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z345,Z4125,Z345,Z345⟩,Z1187,(R u34 Z2128 34),Z3390⟩,⟨Z548,(R u18 Z1306 18),(R u111 Z2306 111),Z3847⟩,⟨Z735,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2647,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z172,(R Z4056 u112 112),Z172,Z172⟩,Z1046,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,Z1217,Z2174,Z3506⟩,⟨Z613,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u126 Z2363 126),Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2690,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),Z2031,(R u126 Z3004 126)⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1236,Z2224,Z3639⟩,⟨Z633,Z1415,Z2499,Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u97 97),Z2736,Z3998⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4107 u39 39),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1150 u31 31) u151 151),Z2076,(R u126 Z3220 126)⟩,⟨Z519,Z1273,Z2265,Z3726⟩,⟨Z681,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2594,Z3942⟩,⟨Z952,(R u98 Z1841 98),(R u126 Z2793 126),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,(R Z1874 u39 39),Z2859⟩,⟨⟨Z308,(R Z4112 u39 39),Z308,Z308⟩,Z1156,Z2088,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z528,Z1283,Z2276,Z3773⟩,⟨Z701,Z1502,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1012 82),(R u34 Z1911 34),Z2912⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1197,(R u98 Z2145 98),Z3446⟩,⟨(R Z564 u79 79),Z1341,(R u111 Z2317 111),Z3868⟩,⟨Z814,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2656,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z186,Z4061,Z186,Z186⟩,Z1058,(R u111 Z1989 111),Z2965⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3560⟩,⟨Z618,Z1398,(R Z2377 u112 112),Z3912⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2696,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2044,Z3091⟩,⟨Z491,Z1251,Z2235,Z3661⟩,⟨Z644,Z1453,(R Z2537 u97 97),Z3930⟩,⟨Z934,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4029,(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,Z1886,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R Z323 u39 39),Z4117,(R Z323 u39 39),(R Z323 u39 39)⟩,(R (R Z1177 u95 95) u119 119),Z2106,Z3321⟩,⟨Z532,Z1288,Z2294,Z3800⟩,⟨Z710,Z1514,Z2630,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R u34 Z1922 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z384,(R Z4135 u112 112),Z384,Z384⟩,Z1210,(R u98 Z2157 98),Z3491⟩,⟨Z592,Z1355,Z2331,Z3898⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),Z2671,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4067 u39 39),Z194,Z194⟩,Z1069,(R u111 Z2002 111),(R Z2991 u62 62)⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,(R u111 Z2201 111),Z3598⟩,⟨Z622,Z1403,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3916⟩,⟨(R u82 Z903 82),Z1779,Z2706,Z3988⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,(R u82 Z1121 82),(R Z2058 u112 112),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R Z509 u66 66),Z1260,Z2242,Z3670⟩,⟨Z653,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z938,(R u98 Z1826 98),(R Z2779 u62 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),Z1894,Z2897⟩,⟨⟨Z333,Z4121,Z333,Z333⟩,Z1182,(R u34 Z2119 34),Z3328⟩,⟨Z542,(R u18 Z1299 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3817⟩,⟨(R Z721 u94 94),Z1617,(R Z2643 u119 119),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4053 u39 39),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u98 Z1938 98),Z2947⟩,⟨⟨Z400,(R Z4139 u112 112),Z400,Z400⟩,Z1214,(R u98 Z2163 98),Z3498⟩,⟨Z604,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2354 u62 62),Z3903⟩,⟨Z830,(R u98 Z1736 98),Z2680,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4071,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z2026,(R u126 Z2997 126)⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1233,(R u111 Z2214 111),Z3632⟩,⟨Z630,Z1411,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3921⟩,⟨(R u82 Z910 82),Z1792,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3995⟩⟩,⟨⟨⟨Z282,(R Z4104 u39 39),Z282,Z282⟩,Z1132,Z2065,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z515,Z1267,Z2257,Z3697⟩,⟨(R Z666 u79 79),Z1490,(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨Z949,(R u98 Z1837 98),(R u126 Z2787 126),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4126,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1189,(R u34 Z2131 34),Z3422⟩,⟨Z554,(R u82 Z1322 82),Z2309,Z3848⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2652,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z175,Z4057,Z175,Z175⟩,Z1051,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,Z1218,Z2179,Z3517⟩,⟨(R Z614 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2364,Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2691,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4075,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R Z2034 u39 39),Z3007⟩,⟨(R u65 Z449 65),Z1239,Z2228,Z3641⟩,⟨Z634,Z1418,Z2511,Z3925⟩,⟨Z917,Z1799,Z2745,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4108 u39 39),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2077,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z521,Z1274,Z2269,Z3745⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2597,Z3943⟩,⟨Z953,Z1850,(R u126 Z2794 126),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R Z1875 u39 39),Z2872⟩,⟨⟨Z314,Z4114,Z314,Z314⟩,Z1158,Z2089,Z3317⟩,⟨Z529,Z1285,Z2281,Z3774⟩,⟨Z702,Z1503,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3949 u39 39)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1021 u92 92),(R u34 Z1916 34),Z2921⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4131,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1199,(R u98 Z2148 98),Z3449⟩,⟨Z565,Z1343,(R Z2327 u125 125),Z3895⟩,⟨Z815,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2664,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,Z1063,(R u111 Z1993 111),Z2968⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3582⟩,⟨Z619,Z1399,(R u127 (R u111 Z2420 111) 127),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1768 u39 39),Z2697,Z3985⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2047,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z497,Z1254,Z2236,Z3665⟩,⟨Z650,Z1455,(R Z2538 u97 97),(R Z3931 u112 112)⟩,⟨Z935,(R u34 Z1811 34),Z2753,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z1887,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),Z2109,Z3323⟩,⟨Z534,(R u18 Z1290 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3810⟩,⟨(R Z718 u94 94),(R Z1525 u62 62),Z2636,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨Z387,(R Z4136 u112 112),Z387,Z387⟩,Z1211,(R u98 Z2158 98),Z3493⟩,⟨Z595,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2333,Z3900⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),Z2673,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4068,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R Z2007 u119 119),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1230,(R u111 Z2203 111),Z3602⟩,⟨Z624,Z1404,Z2446,Z3918⟩,⟨(R u82 Z906 82),Z1780,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3991⟩⟩,⟨⟨⟨Z247,Z4097,Z247,Z247⟩,(R Z1126 u94 94),(R Z2059 u112 112),Z3111⟩,⟨(R Z510 u66 66),Z1262,Z2247,Z3689⟩,⟨Z654,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z940,(R u98 Z1827 98),(R u126 Z2781 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4035,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z984 18),Z1898,Z2898⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,Z1184,(R u34 Z2122 34),Z3351⟩,⟨Z546,(R u18 Z1303 18),(R u111 Z2303 111),Z3823⟩,⟨(R Z722 u94 94),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z3958⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,Z1043,(R u98 Z1942 98),Z2948⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,Z1215,Z2170,Z3500⟩,⟨Z606,Z1381,(R u126 Z2361 126),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2681,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z2028,(R u126 Z2998 126)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1234,(R Z2220 u123 123),Z3633⟩,⟨Z631,Z1412,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3922⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),Z2732,Z3996⟩⟩,⟨⟨⟨Z287,(R (R Z4105 u39 39) u112 112),Z287,Z287⟩,Z1135,Z2067,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z517,Z1268,Z2258,Z3704⟩,⟨(R Z670 u79 79),(R (R Z1494 u94 94) u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3940 u79 79)⟩,⟨Z950,(R u98 Z1839 98),(R u126 Z2788 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z350 u79 79),Z4127,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1190,(R u34 Z2132 34),Z3427⟩,⟨Z558,(R u82 Z1323 82),Z2311,Z3849⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2653,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z176,Z4058,Z176,Z176⟩,Z1052,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,Z2185,Z3521⟩,⟨(R Z615 u92 92),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u126 Z2365 126),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2692,Z3981⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),Z2040,(R u126 Z3010 126)⟩,⟨(R u65 Z450 65),Z1242,Z2229,Z3642⟩,⟨Z637,Z1420,Z2512,Z3926⟩,⟨Z922,(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4109 u39 39),Z300,Z300⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2080,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z522,Z1277,(R Z2270 u112 112),Z3747⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1498 u94 94) u125 125),Z2598,Z3944⟩,⟨Z960,Z1852,Z2795,(R Z4022 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z1881,Z2875⟩,⟨⟨Z317,(R Z4115 u112 112),Z317,Z317⟩,Z1161,Z2093,Z3318⟩,⟨Z530,Z1286,Z2283,Z3793⟩,⟨Z704,Z1508,Z2623,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u34 Z1917 34),Z2922⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R Z4133 u112 112),(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1200,(R u98 Z2151 98),Z3488⟩,⟨(R (R Z588 u16 16) u140 140),Z1344,Z2329,Z3896⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),Z2665,(R (R Z3969 u39 39) u79 79)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4063,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1064,Z1997,Z2969⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,(R u111 Z2197 111),Z3585⟩,⟨Z620,Z1400,(R u127 (R u111 Z2422 111) 127),Z3914⟩,⟨(R u82 Z901 82),(R Z1769 u39 39),Z2699,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4085 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2053,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z498,Z1256,Z2240,Z3666⟩,⟨Z651,Z1464,(R Z2539 u97 97),Z3932⟩,⟨Z936,(R u34 Z1813 34),Z2757,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4031,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),Z1888,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z330,Z4119,Z330,Z330⟩,(R (R Z1180 u95 95) u119 119),(R Z2112 u97 97),Z3325⟩,⟨Z536,(R u18 Z1293 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3813⟩,⟨Z719,(R Z1526 u62 62),(R (R Z2641 u119 119) u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z393,(R Z4137 u112 112),Z393,Z393⟩,Z1212,(R u98 Z2160 98),Z3495⟩,⟨Z598,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2342,Z3901⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2678,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4069,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,Z2011,Z2994⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R u111 Z2207 111),Z3603⟩,⟨Z626,Z1406,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3919 u79 79)⟩,⟨(R u82 Z907 82),Z1781,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3993 u39 39)⟩⟩,⟨⟨⟨Z275,Z4099,Z275,Z275⟩,Z1129,(R Z2063 u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨Z512,Z1264,Z2252,Z3690⟩,⟨Z663,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z941,(R u98 Z1828 98),Z2782,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R Z1900 u97 97),Z2901⟩,⟨⟨Z342,(R Z4124 u112 112),Z342,Z342⟩,Z1185,(R u34 Z2125 34),Z3385⟩,⟨Z547,(R u18 Z1305 18),(R u111 Z2304 111),Z3845⟩,⟨(R Z723 u94 94),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z3959⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4055,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1044,(R u98 Z1943 98),Z2958⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,Z1216,Z2172,Z3505⟩,⟨(R Z612 u92 92),(R (R Z1388 u92 92) u95 95),Z2362,(R Z3906 u39 39)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2682,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),Z2029,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2223,Z3635⟩,⟨Z632,Z1413,Z2488,Z3923⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2733,Z3997⟩⟩,⟨⟨⟨Z288,(R Z4106 u39 39),Z288,Z288⟩,Z1141,Z2070,(R (R Z3123 u92 92) u128 128)⟩,⟨Z518,Z1271,Z2259,Z3706⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z951,(R u98 Z1840 98),Z2789,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4041 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z351 u79 79),Z4128,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1191,(R u34 Z2134 34),Z3428⟩,⟨(R Z559 u79 79),(R u82 Z1334 82),(R u111 Z2313 111),Z3854⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2654,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1053,Z1955,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z411 1),Z4147,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3553⟩,⟨(R Z616 u92 92),(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3910⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2693,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),Z2041,Z3015⟩,⟨(R u65 Z452 65),Z1247,Z2230,Z3644⟩,⟨Z638,Z1447,Z2513,(R Z3928 u39 39)⟩,⟨Z924,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z4003⟩⟩,⟨⟨⟨Z302,(R Z4110 u39 39),Z302,Z302⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2083,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z524,Z1280,(R Z2271 u112 112),Z3756⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3945⟩,⟨Z961,Z1860,(R u126 Z2799 126),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
