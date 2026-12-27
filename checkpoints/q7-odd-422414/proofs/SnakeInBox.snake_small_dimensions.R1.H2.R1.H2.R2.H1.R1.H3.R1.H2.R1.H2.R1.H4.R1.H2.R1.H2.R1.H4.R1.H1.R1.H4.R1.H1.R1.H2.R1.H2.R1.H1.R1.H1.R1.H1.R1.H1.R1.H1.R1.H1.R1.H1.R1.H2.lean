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
private def s2082629 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1433647) (lf 48934106587159) (lf 3309923)) (node (lf 79724190736521) (lf 133603213631667) (lf 1761487) (lf 131951865233436)) (node (lf 50029859676187) (lf 35738221977629) (lf 130307900334251) (lf 105565330604086)) (node (lf 1876149) (lf 5436448781) (lf 16443416757) (lf 136353804124246))) (node (node (lf 9597689991) (lf 96218677297294) (lf 53332287348761) (lf 100065222246416)) (node (lf 10403111059) (lf 2007221) (lf 860261) (lf 15435874334)) (node (lf 120409073885339) (lf 1745101) (lf 16175177901) (lf 117660227125306)) (node (lf 127004935774343) (lf 936862535504150670) (lf 1933532) (lf 15436914790))) (node (node (lf 2885804043) (lf 132503030849709) (lf 1117012018962432152) (lf 10939990040)) (node (lf 47830836387863) (lf 16711688375) (lf 127008828350631) (lf 14362632278)) (node (lf 990879889489084556) (lf 1646665) (lf 132506990739632) (lf 15369502784)) (node (lf 15637815465) (lf 1728595) (lf 3277083) (lf 133057014022256))) (node (node (lf 1171471) (lf 8855301943827363070096) (lf 990912328639266970) (lf 136349643374616)) (node (lf 819738705199775878) (lf 33539064487979) (lf 136904835915977) (lf 100067235512366)) (node (lf 319523) (lf 58829979623499) (lf 134156727763122) (lf 1687648)) (node (lf 129205167055019) (lf 6241820755) (lf 3342661) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 48384350765078) (lf 3342701)) (node (lf 7674638256168252850316) (lf 8929061901273753084066) (lf 6510313552) (lf 1335326)) (node (lf 50029859659795) (lf 4362567728) (lf 129758144315562) (lf 119858981978166)) (node (lf 56628003282983) (lf 15906480331) (lf 8121122920) (lf 126458467762266))) (node (node (lf 13355835527) (lf 62125695688749) (lf 66526963769417) (lf 117657408552976)) (node (lf 14161240211) (lf 3691298838) (lf 1908965) (lf 16643981342)) (node (lf 981886983818403986) (lf 1630279) (lf 1974385) (lf 15369453626)) (node (lf 127005875298439) (lf 62128917192777) (lf 3195139) (lf 16108003440))) (node (node (lf 10403029131) (lf 106114751783057) (lf 50033349713947) (lf 105563317338136)) (node (lf 47830836371475) (lf 12953493657) (lf 127558852591782) (lf 1335392)) (node (lf 2080587798) (lf 5973352521) (lf 1990771) (lf 133053792796736)) (node (lf 1400875) (lf 63228026216531) (lf 3309861) (lf 1400875))) (node (node (lf 25840603750411) (lf 63225878454323) (lf 53332555816989) (lf 95667980976156)) (node (lf 963870385950048390) (lf 32989308665898) (lf 132506789159081) (lf 13825851438)) (node (lf 1368227) (lf 129206509478091) (lf 2007157) (lf 15705161834)) (node (lf 8633859947400709554314) (lf 5973385237) (lf 3162443) (lf 8633859947400709554314)))) (node (node (node (lf 1105927) (lf 25841342136334) (lf 14430134471) (lf 3252619)) (node (lf 1812111379) (lf 1482805) (lf 106993846205060452603936802) (lf 12885426206)) (node (lf 50031738707987) (lf 581699) (lf 13429720636300764741676) (lf 126456051843126)) (node (lf 56628540137479) (lf 14832738445) (lf 16712114409) (lf 136354072559706))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 119311441764505) (lf 126453501706256)) (node (lf 86321931657363) (lf 12282290327) (lf 57731273482279) (lf 12215148598)) (node (lf 51131384569883) (lf 12027736542807803314182) (lf 62129655578704) (lf 133053390143546)) (node (lf 1384489) (lf 132505178595533) (lf 3326211) (lf 16644874360))) (node (node (lf 13624270987) (lf 132504104607917) (lf 50033282596890) (lf 119856968712216)) (node (lf 47832446984199) (lf 16711688361) (lf 66527500755017) (lf 15704342563)) (node (lf 88521223381137) (lf 14564270279) (lf 63779392733234) (lf 14630469699)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 3162419) (lf 58827831894059))) (node (node (lf 113809185431691) (lf 92484965266054652776169490) (lf 14832853205) (lf 10469531676)) (node (lf 10805780631) (lf 102816351084699) (lf 9150634525732254580904) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 13724918087123332661300) (lf 119861129461846)) (node (lf 4094042157) (lf 16443416787) (lf 3211601) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 1777753) (lf 85771570872336)) (node (lf 3422773267) (lf 7852236853) (lf 1053968771944571042) (lf 14630469662)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 132507057873069) (lf 136351656640566)) (node (lf 96218610196615) (lf 114912858267791) (lf 16443613405) (lf 15704342624))) (node (node (lf 756688309946753158) (lf 62126769446953) (lf 136903762026649) (lf 136349106503696)) (node (lf 1237015) (lf 12282405017) (lf 56631426072614) (lf 12886237248)) (node (lf 121506572230805) (lf 127008023109831) (lf 132507057856721) (lf 117660629778496)) (node (lf 11879653543) (lf 132505178595473) (lf 3162391) (lf 136354877866086))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 121510733439131) (lf 126454038577176)) (node (lf 118207768879239) (lf 1116998272919437480) (lf 108807751456828358694338600) (lf 16241279011)) (node (lf 88521156264080) (lf 15638143177) (lf 134706483716275) (lf 16241279043)) (node (lf 129204361732267) (lf 133605361344659) (lf 3178821) (lf 129204361732267))) (node (node (lf 113811198697611) (lf 133602945179827) (lf 14832738461) (lf 10469769244)) (node (lf 1269787) (lf 102816283967642) (lf 59380809351210) (lf 131953073193006)) (node (lf 1417385) (lf 5436448843) (lf 16443662549) (lf 126458199326806)) (node (lf 15906218155) (lf 16443482325) (lf 3342675) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 26941189349415) (lf 48934106488855) (lf 3342691)) (node (lf 114909770817679) (lf 133602945163411) (lf 14631485646) (lf 133051376877596)) (node (lf 32437539397643) (lf 11658617006051033448476) (lf 129207851638955) (lf 12214362166)) (node (lf 1026919682631073954) (lf 7315628109) (lf 9150688575524852891828) (lf 14630518874))) (node (node (lf 13355786375) (lf 1450033) (lf 66526426882073) (lf 102264245534736)) (node (lf 12013723795) (lf 1499191) (lf 893029) (lf 15704342558)) (node (lf 120409073868947) (lf 1876173) (lf 132507057627309) (lf 119859250413626)) (node (lf 100617059360903) (lf 1712209) (lf 16376496348) (lf 15704342629))) (node (node (lf 5033287691) (lf 106114751783081) (lf 1117012018828214424) (lf 95667712540696)) (node (lf 47830433718279) (lf 12282306713) (lf 127558852821190) (lf 14630469667)) (node (lf 990878240020267148) (lf 5436416071) (lf 132506990543024) (lf 126456722931776)) (node (lf 1384585) (lf 50033618231379) (lf 3326235) (lf 136355548954736))) (node (node (lf 17043571204107) (lf 1466419) (lf 1810525) (lf 10469228572)) (node (lf 963853893275631750) (lf 33539064487963) (lf 136904835915945) (lf 102266258800686)) (node (lf 352291) (lf 58829979607051) (lf 1099011914909499570) (lf 1687653)) (node (lf 129204361715851) (lf 7852433491) (lf 3162439) (lf 129204361715851)))) (node (node (node (lf 1335435) (lf 26391433527334) (lf 48384350666774) (lf 3285391)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 6510280784) (lf 11677319198)) (node (lf 32437673615371) (lf 532528) (lf 129207784521898) (lf 12214599734)) (node (lf 56628540153895) (lf 13758980237) (lf 8121122904) (lf 128657491050586))) (node (node (lf 11208417415) (lf 35737416622121) (lf 53332287234073) (lf 119856431841296)) (node (lf 14161436819) (lf 30239925518358) (lf 1941733) (lf 11677319203)) (node (lf 981886983818403978) (lf 56630687899719) (lf 62129722695729) (lf 126456320278586)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 3227907) (lf 16241279077))) (node (node (lf 13624254603) (lf 132504104607919) (lf 50583642456138) (lf 10201096216)) (node (lf 30238650327047) (lf 16711688373) (lf 127008761233574) (lf 1876131)) (node (lf 2080587790) (lf 7047094345) (lf 64329148555315) (lf 136352327729216)) (node (lf 32438747504683) (lf 50033618214931) (lf 3326245) (lf 32438747504683))) (node (node (lf 25840603750407) (lf 32439284424723) (lf 53332555767837) (lf 100066027552796)) (node (lf 1253401) (lf 32989308665882) (lf 136904835670185) (lf 117659421818926)) (node (lf 1400995) (lf 129207314784459) (lf 66528306159701) (lf 16107815024)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3244363) (lf 8633913990596238000266)))) (node (node (node (lf 1006706695) (lf 97318524510351) (lf 14430134423) (lf 3187075)) (node (lf 1812127763) (lf 4094074931) (lf 106994141352965631956762658) (lf 548894)) (node (lf 50031738707979) (lf 614467) (lf 13429734148748914294828) (lf 128655075131446)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 16712114393) (lf 827488))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 136903762043081) (lf 128652524994576)) (node (lf 99516339658901) (lf 100617327796375) (lf 57181517660230) (lf 12482723875)) (node (lf 414364153013288980) (lf 127007486189767) (lf 62129655578672) (lf 136351925076026)) (node (lf 3288670247) (lf 114912858316945) (lf 3350935) (lf 128658296356966))) (node (node (lf 11476885643) (lf 132503030833297) (lf 14832853203) (lf 10201333784)) (node (lf 84023517438318590189256710) (lf 16711688345) (lf 66527500754985) (lf 15704809578)) (node (lf 106113677893785) (lf 15638012103) (lf 63779392602162) (lf 786499)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 3277107) (lf 58827026554891))) (node (node (lf 96216999387271) (lf 92487031301390908245950482) (lf 14832853197) (lf 13825703964)) (node (lf 10805780617) (lf 12550815914) (lf 9150666052578913616040) (lf 15369355310)) (node (lf 1384611) (lf 981897982156300426) (lf 16712114419) (lf 14362083414)) (node (lf 7315267629) (lf 14295916693) (lf 3244369) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 53332287348821) (lf 9663922192)) (node (lf 5570256915) (lf 1482931) (lf 1089997568963535010) (lf 786462)) (node (lf 120407060603027) (lf 1679561) (lf 15906726093) (lf 105565599039546)) (node (lf 127005338443943) (lf 14027448463) (lf 16376496348) (lf 16107044960))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 136903761928345) (lf 85772107743256)) (node (lf 17044108140563) (lf 16711606453) (lf 128108608643271) (lf 1687587)) (node (lf 121506572230797) (lf 127007486173319) (lf 132507057856689) (lf 119859653066816)) (node (lf 1384615) (lf 132505178579089) (lf 3277079) (lf 131957099724906))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 14698569931) (lf 128653061865496)) (node (lf 118209782161559) (lf 1116992775226982552) (lf 136905372803303) (lf 16241680498)) (node (lf 105563922071704) (lf 15638012041) (lf 134706483585203) (lf 16643981379)) (node (lf 102815948431499) (lf 981902380739747986) (lf 3195205) (lf 102815948431499))) (node (node (lf 113811198697607) (lf 102816485367955) (lf 995415378645057692) (lf 10469810204)) (node (lf 17044376608787) (lf 35738222026805) (lf 59380809154602) (lf 133052584837166)) (node (lf 1482921) (lf 7315497035) (lf 16443662517) (lf 128657222615126)) (node (lf 11879686285) (lf 14832803989) (lf 3244381) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 26941189349391) (lf 47834326425623) (lf 3309929)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 53332555800657) (lf 136349911810076)) (node (lf 50031738724379) (lf 1581121) (lf 129758144512202) (lf 13825916982)) (node (lf 1368103) (lf 14027432139) (lf 2039929) (lf 14630559834))) (node (node (lf 10134610055) (lf 35737416622125) (lf 66526963769429) (lf 105562780467216)) (node (lf 14161207443) (lf 3691397158) (lf 958565) (lf 16107044894)) (node (lf 120409073868939) (lf 1876181) (lf 15906480301) (lf 12483035194)) (node (lf 127005875364007) (lf 62128917192781) (lf 3162371) (lf 15705350250))) (node (node (lf 2885902347) (lf 97318524493969) (lf 1794139) (lf 100065759117336)) (node (lf 47832447000599) (lf 16711606441) (lf 127558852821158) (lf 14631067738)) (node (lf 990879889489035404) (lf 5973286983) (lf 132506722107568) (lf 128655746220096)) (node (lf 1908905) (lf 63227757764691) (lf 3178789) (lf 136355683172466))) (node (node (lf 17043571204103) (lf 32439284441139) (lf 53332555817045) (lf 10469269532)) (node (lf 963870386017198226) (lf 33539064422427) (lf 136905372803273) (lf 105564793733166)) (node (lf 417827) (lf 12175256454401242972170) (lf 1099011914909499570) (lf 1876174)) (node (lf 129205167022219) (lf 6241853525) (lf 3211591) (lf 129205167022219)))) (node (node (node (lf 1335443) (lf 26391433527310) (lf 47834259308566) (lf 3309941)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 1859683) (lf 12214255646)) (node (lf 50029859659787) (lf 12953460897) (lf 1941613) (lf 12214640694)) (node (lf 30239724199943) (lf 14832771277) (lf 8121024600) (lf 131956025983066))) (node (node (lf 13355901063) (lf 62125695688745) (lf 66526963769369) (lf 9664462864)) (node (lf 7748434236364146507923) (lf 12282388647) (lf 2007269) (lf 11678277678)) (node (lf 981886983751221386) (lf 56630687883271) (lf 62129722499121) (lf 128655343566906)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 3260675) (lf 16242221170))) (node (node (lf 10403045515) (lf 132503030849681) (lf 50583642456090) (lf 13825671192)) (node (lf 47830836371463) (lf 16711590041) (lf 1908841) (lf 15435874339)) (node (lf 2080555022) (lf 7047159881) (lf 64329148424243) (lf 1687619)) (node (lf 58827026571307) (lf 63227757748243) (lf 3162407) (lf 58827026571307))) (node (node (lf 9961448974183116652550) (lf 63225878470707) (lf 53332555702301) (lf 102265050841116)) (node (lf 48380189523988) (lf 32989308600346) (lf 9150666052579048063144) (lf 119858445107246)) (node (lf 1466531) (lf 129207314800843) (lf 66528306159669) (lf 16242032754)) (node (lf 1417261) (lf 14564368595) (lf 3260747) (lf 1417261)))) (node (node (node (lf 4764803079) (lf 96218744414351) (lf 14430036119) (lf 3219847)) (node (lf 3422740499) (lf 7852171315) (lf 106994141370980030466244642) (lf 1687582)) (node (lf 85232590957988797898440714) (lf 680003) (lf 16175177963) (lf 131953610063926)) (node (lf 88859811084653856798556166) (lf 14027448523) (lf 16712016089) (lf 1876064))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 119311441666201) (lf 131951059927056)) (node (lf 954862087250813074) (lf 100617260679318) (lf 57181517660198) (lf 12483584058)) (node (lf 414364153013288972) (lf 127008023060679) (lf 62129655382064) (lf 12885450816)) (node (lf 3288670217) (lf 132505178595529) (lf 3244303) (lf 131956831289446))) (node (node (lf 13624369291) (lf 106114751733905) (lf 14832853195) (lf 10201374744)) (node (lf 100615582834835) (lf 16711491737) (lf 66528037642281) (lf 16107044899)) (node (lf 106113677893777) (lf 14564335817) (lf 63228495937586) (lf 15704342595)) (node (lf 102816082665643) (lf 133605092925651) (lf 3277117) (lf 102816082665643))) (node (node (lf 113809185431687) (lf 102816619602099) (lf 14832853149) (lf 117658213859356)) (node (lf 14563942553) (lf 12550815898) (lf 1925227) (lf 126455514972206)) (node (lf 1417379) (lf 1053962173263995018) (lf 136905641320661) (lf 14362124374)) (node (lf 7315365933) (lf 14832836821) (lf 3162451) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 53332287348809) (lf 10939924496)) (node (lf 10403094675) (lf 16443154611) (lf 1089999767986790562) (lf 827422)) (node (lf 102814874558603) (lf 1745097) (lf 15906726061) (lf 12482797626)) (node (lf 100616656707719) (lf 13893197967) (lf 1999084) (lf 16241279072))) (node (node (lf 1138699) (lf 106114751783085) (lf 977398781112287384) (lf 10200793112)) (node (lf 17044108140551) (lf 12953510057) (lf 128108608643239) (lf 1687715)) (node (lf 720662262378037388) (lf 127008023044231) (lf 132507057660081) (lf 12885688384)) (node (lf 15637749927) (lf 132505178546321) (lf 3293463) (lf 133056611369066))) (node (node (lf 918828891648401546) (lf 7084346957107568115856) (lf 14698569883) (lf 131951596797976)) (node (lf 118209782145171) (lf 1116998272785121432) (lf 132506789404873) (lf 16643981347)) (node (lf 105563922071696) (lf 8560262142083443769480) (lf 134156727894226) (lf 14362984534)) (node (lf 129205167038635) (lf 1744981) (lf 3227973) (lf 129205167038635))) (node (node (lf 927820697673220230) (lf 133603213615283) (lf 1794263) (lf 126454307012636)) (node (lf 17044376608779) (lf 35738222026797) (lf 58830449360938) (lf 136351119769646)) (node (lf 1482925) (lf 6241787981) (lf 16712114389) (lf 131955757547606)) (node (lf 15906250925) (lf 16443416725) (lf 3318163) (lf 15906250925))))) (node (node (node (node (lf 1335431) (lf 26941189316623) (lf 48384350765126) (lf 3244397)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 6510313560) (lf 286750)) (node (lf 32437673615379) (lf 532540) (lf 129758144512170) (lf 117659958689846)) (node (lf 30239724216359) (lf 14832738507) (lf 66528238960728) (lf 15369715802))) (node (node (lf 11208351879) (lf 26941189365777) (lf 53332287332377) (lf 13825605648)) (node (lf 12013756563) (lf 3691397142) (lf 1876195) (lf 16241279006)) (node (lf 981870491076804746) (lf 125358554317000) (lf 8855504637150434525356) (lf 12483076154)) (node (lf 127005338427527) (lf 53331750395921) (lf 3187075) (lf 16107044965))) (node (node (lf 5033385995) (lf 132503030849705) (lf 51133398278171) (lf 102264782405656)) (node (lf 30238650327059) (lf 16711606425) (lf 1044962122311188646) (lf 786467)) (node (lf 17044242358287) (lf 7047028807) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 15637749897) (lf 63228026200147) (lf 3260709) (lf 15637749897))) (node (node (lf 25840603766799) (lf 63225610018867) (lf 53332555817037) (lf 10940022812)) (node (lf 963870386017198214) (lf 32439015923739) (lf 136905372803241) (lf 11677491246)) (node (lf 811043) (lf 12175328511995280900106) (lf 133605831098546) (lf 15436726374)) (node (lf 6862972516324592599178) (lf 7852466261) (lf 3342663) (lf 6862972516324592599178)))) (node (node (node (lf 89070240874630) (lf 26391433494542) (lf 14564384979) (lf 3342709)) (node (lf 1543675923) (lf 8929061901273685835922) (lf 63229100089443) (lf 12482723870)) (node (lf 50031738740763) (lf 12953452704) (lf 62129722712109) (lf 15369420854)) (node (lf 56628540203047) (lf 15906611405) (lf 136905641238745) (lf 133055537627226))) (node (node (lf 13356032135) (lf 35737416622097) (lf 136903762043093) (lf 15369109520)) (node (lf 10182981059645553156114) (lf 12282388631) (lf 1892455) (lf 12214255651)) (node (lf 1286173) (lf 12027664485213765386246) (lf 62129454063665) (lf 131953878499386)) (node (lf 8486322021408760414342) (lf 12396716465226405969936) (lf 3293443) (lf 16643981413))) (node (node (lf 11476787339) (lf 106114751766673) (lf 50583642390554) (lf 117657945423896)) (node (lf 47832447049751) (lf 12953395353) (lf 66528037642343) (lf 15436374118)) (node (lf 17044175241230) (lf 14027399367) (lf 63779392733266) (lf 14362001475)) (node (lf 32438747488267) (lf 63228026183699) (lf 3309863) (lf 32438747488267))) (node (node (lf 96216999387275) (lf 63225610002451) (lf 12839352759550854397980) (lf 105563585773596)) (node (lf 48380189523976) (lf 32438948806682) (lf 8855486620552901755048) (lf 11677728814)) (node (lf 1859747) (lf 129206509461643) (lf 13724904574675183108148) (lf 16644685944)) (node (lf 7315234859) (lf 14832804051) (lf 3342667) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 972895731106496662) (lf 83572547584016)) (node (lf 5570224147) (lf 4094074901) (lf 133606435250403) (lf 14362001438)) (node (lf 85232590957989897410068490) (lf 811075) (lf 132507057873101) (lf 133053121708086)) (node (lf 100617059377319) (lf 14027448519) (lf 136905574121688) (lf 15435874400))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 136903762043033) (lf 133050571571216)) (node (lf 954862087519248530) (lf 12953510069) (lf 57181517430822) (lf 12885426211)) (node (lf 121506840682651) (lf 118210990497927) (lf 62129386946608) (lf 13825998912)) (node (lf 7046832169) (lf 114912858284177) (lf 3178773) (lf 133056342933606))) (node (node (lf 13624500363) (lf 132504104607913) (lf 14832853147) (lf 15369175064)) (node (lf 100615582834823) (lf 864791196094234776) (lf 108807456308923179341512744) (lf 16107462768)) (node (lf 106113677861009) (lf 15638077641) (lf 134706483716307) (lf 16107044931)) (node (lf 96218878664843) (lf 133605092909203) (lf 3350935) (lf 96218878664843))) (node (node (lf 113811198713999) (lf 100617462112403) (lf 14832803997) (lf 119857237147676)) (node (lf 7969714099905612644488) (lf 12550750362) (lf 59380809351242) (lf 128654538260526)) (node (lf 1482915) (lf 1679437) (lf 136905641320629) (lf 15369683030)) (node (lf 11879686315) (lf 16443449557) (lf 3293523) (lf 11879686315)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 66526963769431) (lf 95667175669776)) (node (lf 12013707411) (lf 1482901) (lf 827491) (lf 1875998)) (node (lf 120407060603019) (lf 1876169) (lf 16175177933) (lf 13825949754)) (node (lf 127005875314855) (lf 13893165199) (lf 1999068) (lf 16643981408))) (node (node (lf 1812062219) (lf 97318524526737) (lf 1117012018962530456) (lf 10200834072)) (node (lf 30238650343447) (lf 12953510041) (lf 128108608413863) (lf 14362001443)) (node (lf 990879889489084564) (lf 963883583378350214) (lf 132506990739664) (lf 12885729344)) (node (lf 1450153) (lf 941365585509941392) (lf 3244315) (lf 136355146301546))) (node (node (lf 918828892453707914) (lf 8855234388183685070992) (lf 14698504347) (lf 133051108442136)) (node (lf 118209782145159) (lf 1531963) (lf 132506789404841) (lf 16644333688)) (node (lf 105563922038928) (lf 1663051) (lf 134156727894194) (lf 14631419994)) (node (lf 102816082649227) (lf 5973385299) (lf 3293509) (lf 102816082649227))) (node (node (lf 1187857) (lf 102816619585683) (lf 1794255) (lf 128653330300956)) (node (lf 32437673631771) (lf 35738222026781) (lf 130307900334283) (lf 102266795671606)) (node (lf 1876141) (lf 7315529805) (lf 16712114357) (lf 133055269191766)) (node (lf 15906218125) (lf 1761367) (lf 3162467) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e119823b0dc9 0x1f1c30f82310c49 0x1f261aa83268f8f 0x1f2e3cb84cf0f3d) (w 0x1f0c3cd842d0cb9 0x1f3e08781488f9b 0x1f463c886a90e66 0xbd23e9c0a105e9)) (q (w 0x43c39247d581f2 0x1f6624b84c28faf 0x186a3edc435064d 0x17223eec6a5075a) (w 0xc640b885df0bfa 0x1f860de84f28fbf 0xc9a3f1c31b06e9 0x52a3f2c3b3076e))) (q (q (w 0x184430347e7821e 0x144618c85110bba 0xbda303c1e10441 0x1fae07c87e98392) (w 0xbca3f6c5570a09 0x8c418547ef8502 0x1e3423486808fe3 0x1fd606787ce8fe7)) (q (w 0x122a3fbc2ff0d01 0x74410647f9875a 0x5b4142800e8ff7 0x171430985d08ffb) (w 0x13c2139c17104e6 0x14ca25fc353097e 0x1422116c22d09aa 0x90428c821d00a2)))) (q (q (q (w 0x1f540a545d183b2 0x200605f814c8fff 0x1672401c29b050d 0x145429f480583f2) (w 0x20260d284c4900f 0x1412405c5730ac1 0xb240c1480d8a2a 0x2046360800e901f)) (q (w 0x3a362c6c5001d 0x1b2400746b98d72 0x1ad635a800e8d93 0x204e2d081fd061d) (w 0x1f6a407c2cf101d 0x69410c44318862 0x2056256859c8fb7 0x2409448178956))) (q (q (w 0x1b2c00741298256 0x12b42cd412b864e 0x28407446cb8956 0x1ac6358800e9033) (w 0xad240dc23d061d 0x11cc193481d834a 0x1a6c20f86a8903f 0x1c1c20f87189043)) (q (w 0x1b040c148238e16 0x176418c46c18eee 0x5ac0b682f2904b 0x209c40b880e904f) (w 0x5c42d985ca901f 0x172e02682208b67 0xbca413c12505ed 0x862414c2f500a6))))) (q (q (q (q (w 0x784284482b83c2 0x20be2b9855e905b 0x159a418c4970a0d 0xf242264833892e) (w 0x20de2b98596906b 0x20e60cd84df0991 0x132241dc251061d 0x694110483d834a)) (q (w 0x21061e48788907f 0x172c17b48438f6e 0x1ab400745cb83be 0xfec09c80b68d5b) (w 0x1af400740b7813a 0x1af624786a287f7 0x123c3cc48458d4e 0x19e40808782908f))) (q (q (w 0x129c256855c9093 0x1e40ef821c9097 0x6b60b481ac909b 0x150c2a0835709e1) (w 0xd541ac8544909f 0x1bac20f86fc90a3 0xed426e835c90a7 0x5e40be82da90ab)) (q (w 0x2166117830a90af 0xbca42dc1c5109d 0x217e0e4885d84c6 0x1b02430c29b05e9) (w 0x184c2d24863837e 0x5c400085c510cb 0x7360e681d310cf 0x162a0e9c4cd0b11)))) (q (q (q (w 0x16940004869885a 0x7dc0f545a58b4e 0x1ccc0e886fc8b4f 0x21b61da832690d7) (w 0x126e0b784a70935 0x21be02780510a15 0x882438c5150a0d 0xfe423d48738392)) (q (w 0x21de2b4859e90eb 0x155243cc5150b35 0x11c440f487b84da 0x21f60dc821c903f) (w 0x167243fc26d05d5 0x14342d048818ad2 0x221626e853e9107 0x1682443c2230a89))) (q (q (w 0x184c2fa488987f2 0x184c2f445f58bb2 0x222e2be859e8bd3 0x8c437c822f0c69) (w 0x704278488d8402 0xb72278c53f0a86 0xfbc193488f82f2 0x224e14d82d69123)) (q (w 0x13be2cb81c509dd 0x14ca44ac5690b11 0x6ec0d644b18962 0x3a44bc2b5035b) (w 0x21942ec46418c82 0x219a2ecc3190002 0x3a432c26504d6 0x6fc16d417382e6)))))) (q (q (q (q (q (w 0xa0415a4899861e 0x227614082f89137 0x1de244fc3f70b35 0x129c24c48a1831e) (w 0x228e14082f48933 0x165a452c3f90ab9 0x165a275c4eb0866 0x19c31048a7838a)) (q (w 0xe4404348a98dc2 0x3040a44391871a 0x22b614085669157 0x22be1ab834f0991) (w 0x113a458c4db0a89 0xf0c2ec48b3821e 0x13342a248b58796 0xc2c2c68223116f))) (q (q (w 0x22ee14e82f29173 0x163245ec0ff0291 0xea45fc4cf085a 0x8604680890042) (w 0x17ba43ec87d0441 0x41b385b10bae 0x230e28d85049183 0xa042af436986d2)) (q (w 0x231e17a86e2918b 0x522464c469090d 0x137c26248cb819e 0x118c2cf48cd833e) (w 0xc62468c487119f 0x14e42cb45e18bc2 0x2356067840a91a7 0xc9a46bc10f05dd)))) (q (q (q (w 0x133c25948d98a36 0x23760dd84c491b7 0x67c26248df89c6 0xc62471c4e311c3) (w 0xbc19f45dd8bba 0x132a472c4c3098a 0x1f8426548e78676 0x136c2cb47e18986)) (q (w 0x23ae2b9855c91d3 0x121a476c5730b35 0x23c623188ef8832 0xc62479c5730b39) (w 0x118c2cd45df8bbe 0x7ce0f9851091eb 0xa9a288c5f50631 0x11c42cd45f5819e))) (q (q (w 0x141402b837288e3 0x118c24348f78a0e 0x23ee231848891f3 0x14fa47ec3870b41) (w 0x5bc24c48ff89b6 0xa360b6828c8933 0x160a0d5c1690355 0x5bc24e4583895a)) (q (w 0xa2e0b6828a893b 0x7aa0f3c16b03cd 0x5ac0f441eb82d6 0x6be0b481ae83d3) (w 0x12fa147c16d051d 0x5b414444bf8952 0xa1e0b682868513 0x13b2293c4ab0a4d))))) (q (q (q (q (w 0x12a427944ed8952 0x200e0b6880289e7 0x135a2d3c16b0b4d 0x12942b744d78942) (w 0xd9e18983668adf 0x13621b2c31306c9 0x12942b844d98942 0x9c60b282708ae3)) (q (w 0x144a0c9c1610325 0xc541e845138946 0xf4e18a83d287a3 0xcc20b0c1610329) (w 0xc4419741958622 0xcc60b38492865f 0x1252248c1670921 0xccc42a416782ce))) (q (q (w 0x9ce0b282728927 0x73224ac3131181 0xc5445a416382c6 0x16be2d78000839b) (w 0x22d8c5b10001 0x16ac00045a98b52 0x62d680008b57 0x5c22d6c5c502e1)) (q (w 0x17240b845c58b8e 0xc662ed831882e3 0x178a2e3c6130bfd 0x184c2dc45c98c26) (w 0x173630985cc8b73 0xc622d4c6150b51 0x18442d543198c2a 0x176e30885dc8b57)))) (q (q (q (w 0x22eec60b0bd9 0x182c2e240018c16 0x16f62fe85bc8b8b 0x16ba2f1c5fd0bed) (w 0x17f42ef45af8bfa 0x170e2eb85c28bbf 0x3a2d8c5d70b61 0x5dc007416982d2)) (q (w 0x5be0b7800e82ef 0x3a0b5c16b001d 0x5d4007416d82da 0x175e344800e82eb) (w 0x3a2f6c6cf001d 0x1b5c00745f78db6 0x17fe333800e8bfb 0x3a305c6df001d))) (q (q (w 0x187400746118da6 0x1e0038182801f 0x60a005c00b0305 0xc5c198400d801a) (w 0xcc618b84908307 0x60a0b3c31702cd 0x127c1984183893e 0x59e24f81668663)) (q (w 0x12fa248c4a70939 0xabc401449d837a 0x2c003816c897f 0x185617f83068c27) (w 0x1f7a30ec38f0a85 0x7a2333c4d109a6 0x29444b468980a6 0x14c09346cf800a))))))) (q (q (q (q (q (q (w 0x1b5e05482f48da7 0x13c236dc1011195 0xfbc45244f18a3e 0x157c1f885668dbf) (w 0x33406485b090ab 0x2ac1ed48a5829a 0x60c2d88602916b 0x2406111830a9183)) (q (w 0x1c35649038a86 0xb72482c00b001a 0x532483c89b033e 0xb444824909819e) (w 0x5a2485c6f30596 0x15a42a7490d804e 0x108c0608408921f 0x244e28a88f69223))) (q (q (w 0x65248ac8770b15 0x15022f3c5b10bce 0x2ac36749178a32 0x246613182f48d9f) (w 0xe1c282491b81f2 0x247e23185a0923b 0x2412490c51f0b41 0x15e42cf49058de6)) (q (w 0x1672492c3271247 0x14441e949278a3e 0x11dc23c832687a7 0x1822494c5a10a23) (w 0xfd444f492b8b66 0xcd426e84c2913f 0x24be14e82f4925b 0x24c61a9834f0a7d)))) (q (q (q (w 0x24ce2a183570a81 0x141249ac30b0dc9 0xf542ae4937892e 0x15ec2af49398af2) (w 0x130a49ec2791277 0x17ec237493f8652 0x14542d0446f8bb6 0x14dc1c181f28bf7)) (q (w 0x250626781f38a62 0x250e26583530989 0x21e24a2c3a30a7d 0x23da3f6c5150fda) (w 0x251e24b8937070e 0x25261aa8359100d 0x252e2bd827d0abd 0x16224a6c11d05ed))) (q (q (w 0x2ac36b494f8a56 0x25460ee82f68daf 0x6aa26cc1b709b1 0x254e26284c3005e) (w 0x255615a829b0519 0x255e1e680c90819 0xc9a4acc4e5064d 0x130a4adc433085e)) (q (w 0x10e4193495d89c2 0xe343e4443b8876 0x14742d047c987ea 0x15fc16a890492bf) (w 0x190c0f984cd0b2e 0x122c1f28421083a 0x7ce37386f10912 0x16824b0c8830a61))))) (q (q (q (q (w 0xdac46149638a4a 0x230e2bf859e86d7 0xa2a4b2c51b0b41 0xbcc4b3c2f7014e) (w 0x25ae13f82b492d3 0xbd24b6c3c1082d 0x6fc2a0496f84ea 0x24124b8c51509ce)) (q (w 0x143448f49738afe 0x257a4bbc4f712eb 0x237c4a9497988c6 0x25f61ec856692f7) (w 0x5224bfc50d0b39 0xe341934981817e 0x15dc13e85609307 0x261e290859c930b))) (q (q (w 0x23b24c4c5150b39 0x157a4c5c3270a3e 0x16ba45ac55d116a 0x147c21d498d8126) (w 0x26460fc81e6931f 0x13ba0d9c1b30fbd 0x1ab23efc31d0afa 0xd9a356c07500e2)) (q (w 0x15c21b3c8250bd2 0x17a62a78555052a 0x24d24c9c57d064d 0x14742ce493585a6) (w 0x14641298542932b 0x25ee163897a932f 0x165a4ccc88b064d 0x1084243499b8b32)))) (q (q (q (w 0x267e05182f4933b 0x26860a580fd1149 0x1024203801d0329 0x269618c85e49347) (w 0x16ca4d3c31d08f5 0x12d24d4c2350472 0x52a0c5c4d30316 0x26b634589ab81f2)) (q (w 0xa9c15280d102c1 0x17842d985cf0526 0xe9411c83070bbe 0x1bc44bf84890a66) (w 0x165c26686ab0dce 0xb4c372841b083a 0x24140f682c70dc2 0x229c2108643059a))) (q (q (w 0xec4436497f8832 0x252444f832690db 0x8dc139489f8a2a 0x2526429848684e7) (w 0x9c24d7c10d06cd 0x136c4bd42718ba6 0x11341bc89ae8ba7 0x107420d84890896)) (q (w 0x1b9c37884f5090e 0x6c20649af8792 0x178445285b1028e 0x11341d283630212) (w 0x107420d84890896 0x1b9c37886f7090e 0x26bc37c83c90d56 0x88c49a49af8dd6)))))) (q (q (q (q (q (w 0x145424483a30a86 0x121c210864310a6 0x177c30649358dd6 0x123c22585e906c2) (w 0x108432185d30dea 0x107c429841d0836 0x24d437b8491090e 0x1bc437d83c9135e)) (q (w 0x1a2c24086eb0dce 0x174e374847f0dda 0x229c16689951209 0x214c21085730c86) (w 0x120437584870832 0x24d637785d30dd2 0xa9c24c82630abd 0x25fc37084af019e))) (q (q (w 0x10842b98643058e 0x1be449a848710a6 0x1ba434584810dd6 0x23ca4bfc6ef0ba6) (w 0x98c2fa49af8a2a 0xb1c2af86e11363 0x108447486430932 0x26ce2b984870832)) (q (w 0x231e07c810f118d 0x25fc49a89b31291 0x120437586ef0ba6 0x239a2e9c6e90d16) (w 0xcec26449358352 0x9fc46349498352 0x1f9c40086e30dc2 0xe242d046e18296)))) (q (q (q (w 0x231e0dc84c88dc7 0x190c0588151027d 0x1b86030868b0dc2 0x1baa48fc515123d) (w 0x1f824bfc6e90902 0x268a4d9c4c306b2 0x1b824dac8250b92 0x1ab603086ad135a)) (q (w 0x233c370c5690aa5 0x122c1d489b4935b 0x24c08685b0936f 0xe841af84510d16) (w 0x7419485e10d5a 0x101c1d183a90c3e 0x1be424587f90812 0x1aac37386f1123e))) (q (q (w 0x119423384630dd2 0x1bbc2e984690cd2 0x1bb437d897f0792 0x1bc44db86f88c3f) (w 0xe8c24546698dce 0x160429089048d5b 0x137446783270b42 0x26de23186f309be)) (q (w 0xc9c46785811209 0x131419981b903fa 0x26dc26185450a7e 0x12bc33486ad1242) (w 0x119c23186e90de6 0xf2437785d308ca 0x124437686fb12fe 0xd8c2d846698c3e))))) (q (q (q (q (w 0xcac04a85e112ee 0x10242038555003a 0x1bdc33486f5091e 0x1aac37386f10c3e) (w 0x1bbc2e9846508ce 0x1bb437d897f0792 0x25e44b988ce8c3f 0x118c4b086f88cd3)) (q (w 0x25ec26d84cd0ba6 0x174c16a86690922 0x247c0f986f88cd3 0x174c37784f512f2) (w 0x1bdc24785e883e7 0x183433486f503e6 0x107421085df0c86 0x1064242841f10a6))) (q (q (w 0x25fc1ff83c90c3e 0x1bc4376846708ca 0x1bec2e986ef0dce 0x187e199895c83e7) (w 0x7ce374847f03e5 0x1bf2321c0630b49 0x233c2b485730b16 0x233a334c5d303e6)) (q (w 0x120442946ab8ae6 0x19a42e981f30d56 0x149a0f9c6e90dde 0x14bc18545d38642) (w 0x1622297c48b0b1a 0x15cc2cf46698532 0x1b9e1e484088d57 0xbd2376c3c9080d)))) (q (q (q (w 0x30437346ef8ffa 0x1bce2c7859e8de3 0x1bd62cf851f1325 0x242a37bc57f0b39) (w 0x1f242cb46f984a2 0x214e05f82a68dfb 0x14fa48fc57b0b3d 0x257628f859b0b1e)) (q (w 0x13e24b0c1fd0b39 0xe2c02e49738392 0x25de082844c8717 0xbe24bcc1df05ed) (w 0x125c285497b83c2 0x264e0e4821c92ff 0x26de112822b0b59 0x26e6084810d0b5d))) (q (q (w 0xc1a4ddc37f0a25 0x8ac0b849bd85f6 0x2c35849bf844a 0x11324e0c70f001a) (w 0x1c4e049c388d2 0xfdc1f6855c9383 0xfde039821e87db 0xfb24e2c1e105ed)) (q (w 0x90410e49c7892e 0x21f40d782209393 0x273602184949397 0x169e10f85a70441) (w 0x13124e7c0c10299 0x9f417949d18336 0x141c1c4837293a7 0xc7422049d58a16)))))))) (q (q (q (q (q (q (q (w 0x1c3c4e0443f887e 0x1c3e127830e8883 0x4fa4e0c28505e9 0x2740a249d78232) (w 0xd6c010409d8282 0x1682010c08d038e 0x6f40d749d983fa 0x1d403886b093b7)) (q (w 0x9f42bb855e8d63 0x277e0cd821893bb 0x278617b80a705e5 0x13e24f1c1010295) (w 0x90442749e58a1a 0xe141df49e782f2 0x27ae051816c93d3 0x159c2ae829d050d))) (q (q (w 0x5ac0b4822093db 0x132c0de81aa93df 0xee431549f18986 0x27ce118822f0f1a) (w 0x264628589910a09 0x132a4fac3590991 0xe3c23d49f78672 0x154a4fcc59f0b3a)) (q (w 0x269419749fb84da 0x9b4152432f8622 0x27fe14e859c93fb 0x280601380290995) (w 0x1f02501c4cd0a65 0x63c3cb4a05875a 0x28262478550940f 0x14fa462c5731189)))) (q (q (q (w 0x146c2ce4a0b89ca 0x22d4229859e941b 0x15cc2ae8a0d12b6 0x12ac4794a0d87da) (w 0x26543094a0d941a 0x229c2cb829b0952 0x157c2ae80ab141a 0xe242854a0d8ae6)) (q (w 0x19c31343898a0e 0x281c3854a0f8d2a 0x28460678408940f 0x1c7c34a80ff0ce5) (w 0x285628c85069427 0x285e31b82490e91 0x1eb400580070bed 0x90c11e80069433))) (q (q (w 0x2c00386b49437 0x5a410c4a1d8e52 0x287e005800702d6 0x1a510c69f0015) (w 0x28842eb4a238d3e 0x1344864a219446 0x2872486c21d0432 0x27844864a1d801a)) (q (w 0x287e0068a1e9447 0x754511ca2305ed 0x1a7c0068a20944b 0x16741fc85829443) (w 0x1ae2514c5a1144f 0x77c0038a2b801a 0x28aa516c74103aa 0x28ae3a080070016))))) (q (q (q (q (w 0x28be0d180d70569 0xcfa518c33b0061 0x125c2654a339286 0x28de24b84c4946b) (w 0x86251cc0a90ac1 0x257a51dc1bf0376 0x132a513c51d144e 0xfbc1ed4a3d8652)) (q (w 0x22264448582947f 0x169a520c80503f2 0x166a521c22103b2 0xc8c19284ab08f6) (w 0x14844f34a45895a 0x292628e8506948f 0x75417b4a4b83b2 0x293e14d82f2949b))) (q (q (w 0xad2528c3ad0ed5 0x10b43284a5382d2 0x11a43364a558f22 0x14542a04a578e4a) (w 0x296e301818294b3 0xbd252ec1a30569 0x76c17b4a5f8516 0x297e4308a5e94c3)) (q (w 0x2582531c04f05ed 0x123c3884a658ae6 0x29a60fb82f694cf 0x784535c38f0a4d) (w 0x293c536c59f0b3a 0x7844ea4a6f8542 0x29ce210873c94e3 0x239253ac1e10a15)))) (q (q (q (w 0x270253bc31f0952 0x29ac2cf4a399472 0x29e61508a6b8b3a 0x1fe253dc459147d) (w 0x69c10f4a7d885a 0x6641fb4a7f9402 0x1cc03781689503 0x94015821e9507)) (q (w 0x91c1208a20950b 0x260e1fc8982950f 0x2a260fc85a1100a 0x862545c1d91429) (w 0x7aa546c1f903fa 0x28ec547c21f009e 0x2a460df81bb02f2 0x2a4e11884cf0a65))) (q (q (w 0x3da54ac5590935 0x6e45104a97806e 0x2a6629f85450a42 0x260e2ce89830b41) (w 0x1a5254dc4db0a81 0x148434f8983076a 0x7c41bc81b2953b 0xc1c24484b509ee)) (q (w 0x18f4243842b0616 0x211416582cd0d22 0x1a74349868713ba 0x165c26686a30522) (w 0xfd447486a10932 0x118c222847b07ba 0x1a2443041b3825e 0x198c0d9869a87bb)))))) (q (q (q (q (q (w 0x139440f85110d32 0xe3c2bf869f0a8a 0x1bdc28a850d1186 0x1a7c29c86fc8367) (w 0x15fc47785968dfb 0x6cc29d869b08c6 0x15fc46186f70dfa 0x1bf61d184888367)) (q (w 0x229c2cc81bf0a8e 0x2a7e34d846309ce 0x2a8627381bf0a89 0x2a7e54f869f0f92) (w 0x167a551c8450aa1 0x1a5254fca9f0b26 0x15f40df854510da 0x28842738a9f114e))) (q (q (w 0x2a8a0d9c69f0366 0x131434686a104da 0x25c424881bb058a 0x15cc353856909ce) (w 0x2a7e45381b30d1e 0x198a551c57f0b2d 0x1a442cf85110c2a 0x13942bf869f0596)) (q (w 0x1a3c54f8a211546 0x249c1934a9f8366 0x13942c786f307ea 0x1a6a2c7ca9f0d3e) (w 0x2a7c2318419090e 0x249e0e884f88de7 0x2a1c350868b108a 0x151454c84c50a1a)))) (q (q (q (w 0x167c2b984910a7e 0x211634788070d46 0x14f41aa869f1305 0x1bd42a0453d908a) (w 0x21141aa869f0a7a 0x1bcc2c78a9f0366 0xd562bf859a8367 0x6ce37988c30365)) (q (w 0xc9a29ec3b902b1 0xd64279458f877a 0x1f6234fc595038a 0x28321acc35906a2) (w 0x138c26246f3892e 0x1bd654e854289c7 0x12e23ecc5110b45 0xd5c2794845891e))) (q (q (w 0x107c2118652950f 0x1984210879e9533 0x10b43274a9d9532 0x10b431e4a9f8ee6) (w 0x2a9653987389547 0xa742ad80ab0519 0x2a7454f8780954f 0x1934210875c953b)) (q (w 0x1e64210865a9553 0x197c210879c9557 0x13e0278218955b 0x87a557c41f0e95) (w 0xe4c02e404f809e 0x95c1288a209563 0x7040de821e9567 0x2ade11d8534956b))))) (q (q (q (q (w 0x287a55cc27b05e9 0x2aee25384990336 0xc94254843d0b2d 0x27aa18fc31f095a) (w 0x27ae17a82f703be 0x2af612b82510881 0x2afe2f080690b61 0xc22560c581064d)) (q (w 0xc8421e4ac385fe 0x12c1c54ac58636 0xe2e54c8a9e8097 0x184a238c57908e1) (w 0xed45054613801a 0x291e0bf8a469533 0x297254fc1d91391 0x5f45134a5d81be))) (q (q (w 0xf4e18a83d2944f 0xd9a192c3250fbd 0x5f453743678626 0x1f660bf87d88fbf) (w 0x39a333c4a10ccd 0x28e2072c0e5000a 0x5fc4f340e7850a 0x1be612586f893cf)) (q (w 0x1b251cc1f90a4d 0x2872036c5ab0b6a 0x68c4aa45b58e52 0x2876124830e8e53) (w 0x64a563c48f0969 0x7e40f54193803e 0x59a564c219009e 0xe141b94acb8c06)))) (q (q (q (w 0x2b3e25588f6959b 0x2b4625383238646 0x2b4e15e82b71209 0x2b5625484ab0a81) (w 0x2b5e0d28197109d 0xa0c51581d702e9 0x250c2794ad984f2 0xca441e4adb898a)) (q (w 0x11fc34c4add899a 0x15c0fb81e695bf 0x166a49bc831126e 0xcac0e64ae18ab2) (w 0x1ec03c85d695c7 0x1edc26787c495cb 0x27be00689ee8f6f 0x8f41218a1b0016))) (q (q (w 0x2c006860a9437 0x2ba63d88ae7800e 0x1dca519ca330995 0x2bae3ce87830dce) (w 0x49a37ac5210de9 0xd6c01d4aed8142 0xe4e1c9805e95df 0xbd2578c077010d)) (q (w 0x76c09346898d12 0x158417a82f30dae 0x14842d046d78502 0x2bd61e4854e95e7) (w 0x2bde2908889130d 0x5ba57cc1f905e5 0x129c003800b001a 0x2bf613a861295f7))))))) (q (q (q (q (q (q (w 0x175257fc00d02d1 0x15409345c58b8a 0x16222eac9e105ee 0x7845114b01899e) (w 0x2c1626083a09607 0x3ee07e80fb0b61 0x87207ec0bd0b61 0x1cc1104b07849a)) (q (w 0x2c2e4d485e09613 0x160a586c17d14f1 0x174e5358a290ba6 0x2c3e24c833d0991) (w 0x2c462e981fd1451 0xaa2589c2330c35 0x9b41534b15818a 0xb441658afa962f))) (q (q (w 0xaec1628afa9633 0x2c00686409637 0x190632b80070cae 0x3400580070c21) (w 0x7544f046578f4a 0x34003816a8f4b 0x11f4240875e963b 0x2c00383fa963f)) (q (w 0x1c12590c765001a 0x150a591c767031e 0x3fc33b4b259306 0x2ca60a587e7164f) (w 0xc9a595c4db12a5 0x43c5934b2d8776 0x287c493890a964f 0x17b424782f30b6a)))) (q (q (q (w 0x5ac286853b09b6 0x1c2fb85150cae 0x184c417800b001a 0xb442908afb0956) (w 0x1be410c490b8596 0x1c0b58169120a 0x12ac290800d0016 0x249a0b4c2d10596)) (q (w 0xbcc2da46f9891e 0x8044a985ed0df2 0x17dc0b5890b02d2 0x340038657105e) (w 0x148457d800b0c26 0xb2c255850d0a2a 0x27f20b4c2d10582 0x286417985b5031e))) (q (q (w 0x5b40b585ed105e 0xb4457d82c10882 0x205400345f78596 0x5a416882cb0bee) (w 0x17dc40a800a8bef 0x17de16582d102d2 0x5a42fb88150019 0x80459582d10596)) (q (w 0xb2c1688afb0582 0x92c56a8a1e8bef 0xb4416585f7120a 0x20562c889868bef) (w 0x5a42fb82510a82 0x33c05f864e82d3 0x242e21684868bef 0x1b12597c79d0cbe))))) (q (q (q (q (w 0x1c2ff86c908d2 0x1b222ffc00b001a 0x2cc6005800d000e 0x51409f804900b9) (w 0x9c0f5821c9667 0x43c3314b358006 0x4043364b37820a 0x191406087069673)) (q (w 0x2c00745f78bee 0x1e563ca8b30801f 0x2c00680070bd9 0x3450c47a18f42) (w 0x1c640c787b89433 0x2cee03387fa9663 0x1e2c391862b0d32 0x18dc59d86a6967b))) (q (q (w 0xee42a24b3b8f7a 0x2d0606782a8967f 0x29225a1c0ff1301 0x7743f74a4983ba) (w 0x2d1e0e4820a968b 0x1d825a4c2310611 0x1f3c3c14b4b8902 0x2d3e033814c969b)) (q (w 0x167a4fdc3c913f5 0x2d463b8867508ea 0x2d4e25684a90b2d 0x1f1e44687c70e8d) (w 0xbcc446c2ad0431 0xb3416a8b2096ab 0x2d66140856096af 0x3b2447c17d111d)))) (q (q (q (w 0x41c2d285b7015e 0x3ba057c0ff0216 0x102c1f080af002a 0x1b0c06084870812) (w 0x1e0c4de810f0ea2 0x3ac1c5810f0ee2 0x2be2318914802b 0xe2c3b985b7890e)) (q (w 0x5600a88ab01d6 0x2a325adc5f70291 0x7f40444b5d834a 0x144433a4b5f83fe) (w 0x87a5b0c7771586 0x19c0a541998332 0x19c34b4b63821e 0xdb61b6875c96cb))) (q (q (w 0x17841d289410911 0x177a4a0c4250852 0x183a5b3c4250852 0xa642b78b699352) (w 0xc1c2c68589084a 0x8fc12286c096d7 0x2dbe1b8850a96db 0x2042473c1a711cd)) (q (w 0x4644084b7186e2 0x2dd623f875c96e7 0x12d25bbc10f07a1 0x64e26788db0326) (w 0x28ca46dc1e30439 0x1ec2d34b799402 0x135e0c784d696f7 0x138a5bec10b0b49)))))) (q (q (q (q (q (w 0x90436044e38336 0x2dd43b84b7f848e 0x159c42a83da9703 0x2e160c282aa9707) (w 0x52c17680611325 0x2e1e16786c09327 0xc3a5c4c061043d 0x2a3c4ef4b8b82a6)) (q (w 0x90c11e86c0971b 0x122a5c7cb8b0592 0x162a5c8c773153a 0x32c2d24b93953a) (w 0x2e5e1a485d8972b 0x29625ccc3d30899 0x24cc2884b9b89be 0x132a5cec5210b42))) (q (q (w 0x1ce25cfc21f073e 0x15a40e94ba19202 0x1514436875c83a7 0xc9c3608ba389d2) (w 0x16842bc857b0a3e 0x120a5d2c7770b3e 0x5ec0d780f30926 0x2e9e54886c08927)) (q (w 0x14545648b350926 0x11d428888511266 0x2e843bb8b9d174a 0x214611d830a8927) (w 0x54431484930efa 0x14545d344938e72 0x2e742cf85a10af6 0x21b42a24ba58eee)))) (q (q (q (w 0x2e9e3bb84dd0906 0x2e9c4ed86fd0a89 0x1dcc28a8ac9166a 0x11d423b85111266) (w 0x1ddc5ce8ba508c6 0x50404e890c966b 0x250a5d2c1f903fe 0x2e9e3bc819b092e)) (q (w 0x1ddc28d83271602 0x2e9436085791522 0x16842b485730f02 0x2e962cf857b0efa) (w 0xbec585c3a51615 0xc2c1838489084a 0x16743c085690b16 0x1afc3ba874f11e6))) (q (q (w 0x10942f04ba98e72 0x122424389a9074a 0xa4416687810616 0x2eae35f87750e9e) (w 0x2eb610e80610fcd 0x2daa5d7c6c1100a 0x1e045d3830b099e 0x2ebc0bc82d50a4e)) (q (w 0x1dcc5d485991756 0x144423c87710682 0x1df45d2846308ea 0x1dd42498ba1166a) (w 0x1ce439086bf0eee 0x2b0a249c5490d2e 0x124c33a87390446 0xbfc4c94b358e42))))) (q (q (q (q (w 0x24cc40f499381fe 0x276e01389da974b 0x1c8433a89930e71 0x124e59a86970926) (w 0x15a42b98b930f01 0x11d43e787709327 0x1c844c9859f166b 0xb8c15349938bee)) (q (w 0x1a5a5d4c149174f 0x19d24c9c4931326 0x124c32789931686 0x124e34b87070e42) (w 0xc1a4c9c1b70b11 0x11a44bb4b439752 0x15c61f185709757 0x1ce22e6c5cd0b59))) (q (q (w 0x7245d64baf860e 0x9b45c0810f05de 0x2e8439087070efe 0x1b02249c4930d2e) (w 0x5445584ba18a42 0xa7409f81430b46 0x24053809f02fa 0x2ac2144c28f0512)) (q (w 0x4fc0a1815103fe 0x27b400480a7013e 0x167c2d08559154e 0x2c409f42898512) (w 0x2ac608982ee851f 0x1df45c78a9d0ff1 0x1dcc12486290496 0x2ec6150859e975b)))) (q (q (q (w 0x2ece0e28a591521 0x1e045c788771725 0x2ecc5d04b938926 0x52c32188249743) (w 0x109406380cb08da 0x122c0a484890852 0xb6c0ab8629075a 0x1c1c35f87750e9e)) (q (w 0x190e07f87810ee6 0x190c16789810c9d 0x1c1c2d08ba10efa 0x2e4c33a80ff1762) (w 0x2e4e249830f0e42 0x2ed62318a9d090d 0x24cc5924bb78ee6 0x2eee3bb85211773))) (q (q (w 0x1b045dd86430ef9 0x2e3c16482cf0cea 0x1222321c30f176e 0x1d7423f877108d2) (w 0x1dcc1d68bad0cea 0x92c3be82490c52 0x2e4e34b84931726 0x1df43b983ad11f5)) (q (w 0x190c12486290496 0x1a5c39084931726 0x2e4e46186c08c87 0x2c5a5d6c3ad0911) (w 0x1aac169877f0bee 0x190c39087070d2e 0x2eb43144bb78926 0x2cd659a86969777))))))))) (q (q (q (q (q (q (q (q (w 0x2cd433a80ff16b5 0x190c39082d30bee 0x124e5db86970926 0x84425c81d102cd) (w 0x16e40698017003a 0x99413589b70b8e 0x63c15282a913fa 0x12e612d8b3e82cf)) (q (w 0xaaa321c1870549 0x2df259ac211028e 0x31c5ca4b5b820e 0x6340c3886496fb) (w 0xba25cac1cb039e 0x2b2c0c54bb783a2 0x62e13588650b62 0x2eda565c0b90551))) (q (q (w 0x1df25dec77b04c6 0x15f44364bbf94b2 0x15442b885549783 0x171c30783310ae3) (w 0x15ba5e1c5ad0b66 0x10b4434848707d6 0x16cc034860f02ce 0x82c00b822b10ca)) (q (w 0xaa44fe82e10422 0xbec17e818f054a 0x10b41dc88b882cf 0x16e403480d30eba) (w 0x26dc432877d0c52 0x5c118822f0456 0x9ac17082110416 0x1dd43a782a50552)))) (q (q (q (w 0x16e617d82fd0d7e 0x125c2af81d30989 0x144c11887fa83a7 0x13f427c837b0086) (w 0xb8443281d30ef6 0x16cc304874f04c6 0xbec35f82fd0eea 0x16341448a9c936f)) (q (w 0x13144a184cd0a22 0x19d43bb849703a6 0x1ce43908baf05fe 0x11c4c642898f02) (w 0x1dec0e884fd05de 0x60c4db82a70512 0x61c0b885ad0b8e 0x15242dc8185031a))) (q (q (w 0x59c3bc82fb05fa 0x1dcc39c8baf0f02 0x1c8438384930dd6 0xa263a787750d7e) (w 0xf442d781cf1561 0x15442aa856b012e 0x26ec27d43d18bc6 0x3ac0238b910fe2)) (q (w 0x2d6c04980d30b5e 0xf4419881d105de 0x16cc2de85c70c12 0x190c0c681710b5a) (w 0x1dfc13682a713fa 0x1dd43a781670512 0x124c37587070d7e 0x2ebc17d82fd0ee6))))) (q (q (q (q (w 0x59e3c087390e42 0x1454144c7f10ef9 0x11dc23a88b50932 0x12bc2b988f30d56) (w 0x178e4fe877e8b73 0xbfc33a818f0b72 0x125c493877a8b73 0x11dc23a88b5091a)) (q (w 0x15cc47986ab0a1a 0x11d4441498d8ef2 0x44c023877109f6 0x26c3708b509107) (w 0xbbc44185af0222 0x183c2b8833103a2 0x5c42d685b30b8e 0x9b44fe818d030e))) (q (q (w 0x1d3c2dc898d0efe 0xbec17e86bf0eea 0x59c2c282ff0cea 0x1c1c3908739175e) (w 0x1a5a0b3c4930dd6 0x3fc34b45b9828e 0x16e415446e18cea 0x63c4dbc2ed0422)) (q (w 0x13342678bbe9377 0x7410784b70446 0x72c0c582a9002e 0x1d3c3bd89bb039e) (w 0x760c786bf0eea 0xa920c5c1d1136d 0x9b400e44b7831e 0x760c7818b096e)))) (q (q (q (w 0x1dc40d083d916e1 0xc9c36084511286 0x25fc1c4851d06be 0x26dc0e482e71062) (w 0x24ec2b388550782 0x1dec24b877704c6 0xa9400e87790316 0x144445788848317)) (q (w 0x143428785a10efa 0x21943008183124e 0x1dec37088830b5e 0x9ac5ca81d305da) (w 0x1ddc3ba874f04c6 0x6143bc85490d7e 0x1df20d0c187031a 0x21c428684cd0a66))) (q (q (w 0xb9e24b8831098a 0xba43bd81c90406 0x62c0c281a1176e 0x15420c5c01d0ef2) (w 0x18040b883310ada 0x16bc08386968343 0x72c4fe818d0342 0x2edc1748643039e)) (q (w 0x62c3bf826d10fe 0x1afc3ba874f003a 0x124c37587070e42 0x11c4596401d8f02) (w 0x18a428a85431266 0x1ddc11482270efa 0x1a434b41078446 0x62c00b88648317)))))) (q (q (q (q (q (w 0x1afc3ba874f0552 0x27c4199875c844f 0xdb44c842298022 0x41c1148865007a) (w 0x1afc3ba874f0416 0x124c37587070e42 0xdac1318855064e 0x1262083c777092e)) (q (w 0x98c479882f0a3a 0xb2c16882a50d82 0x178c383818f095e 0x23ca114c707031e) (w 0xcce24689270a1a 0xc7419086df1331 0x1c843798bbc863b 0x20ba1b6c4930dd6))) (q (q (w 0x1bcc3bd836d0666 0x1bac0b382290ef2 0xdb600e87210926 0x15a42ce851d1631) (w 0xf663bd848d0aa2 0x141c262850d1405 0x27f40c2820307b2 0x2edc3bd82e90392)) (q (w 0x1de41b6877f04da 0x1bac38387210452 0x740b4877d0926 0x1a42d7401d82ce) (w 0x72c105422980d6 0x10942b742e983e2 0x16bc2c4858d0c1a 0x5c113818b036e)))) (q (q (q (w 0xb84108820b0552 0x1afc3a7826504d6 0xba43b987810a92 0x62e0c782a5031e) (w 0x147416582d10d81 0xa1e0558286844f 0x149c417855d02fa 0xe3c113849906db)) (q (w 0x5a42b988f30d56 0x740b387210316 0x124c3758707095e 0x1c1c390818f0bc6) (w 0x11420c5c4930dd6 0x41c43287710086 0x15a41e08589036e 0x1d3c24b855f0ace))) (q (q (w 0x82c13186bf0eea 0x84438382a9002e 0x41e39084930dd6 0x167443285691325) (w 0x249c27e850d0086 0x8a443480d2844f 0x157c30085690b7a 0x1dec113848d0306)) (q (w 0x82c1548017020e 0x9ac17182e10422 0x1afc3ba874f04c6 0x27f43bf878105d2) (w 0x1dcc00e818b0ef2 0x1c8438384930dd6 0x2302083c707054a 0x1fec27d89270086))))) (q (q (q (q (w 0x253a113c1f103ea 0x167428987fb0ad2 0x13f4286837b0086 0x171c3048183124e) (w 0x89c43285ad0b66 0x9ac17081d30ef6 0x1dd43a7826304ca 0x6340c287790d7e)) (q (w 0x24920c1c549030e 0x43c3b8836b103e 0x1ddc24b89430d2e 0x1624295851283a7) (w 0x16742d885690c12 0x13f4286837b008e 0x220c33a4265924e 0x296c13241038206))) (q (q (w 0x24c3fd82270b62 0x1afc3a782a70b72 0xbbc0e9877b0206 0x1dea0e9c5490ef2) (w 0x7240e8820305ce 0x6143bc818303a6 0xa644344183831a 0x42c30180d30b66)) (q (w 0x16f41e885af0662 0x24c10681f10342 0x1afc3ba874f0b72 0x13d45d3826d05de) (w 0x34a085c26d05de 0x154c434842516ee 0x16ec2d682990b16 0x42d281f10bf2)))) (q (q (q (w 0x16e404987fb0b62 0x1afc3ba874f162e 0x42c3bd810304da 0x24e3bf826d05de) (w 0x154c301856d0b65 0x6841e880970662 0x34c0a7869681a7 0xb9410481a10b5e)) (q (w 0x24c0e881cf0396 0x61c0c1877f04da 0x1d3c3c08107031a 0x1c1c39086bf0eea) (w 0x743b984930dd6 0xccc3bd40938316 0x9b43bf86f3105e 0xdb2069c70704c6))) (q (q (w 0x1aac3bd838f0666 0x1c84379857311e6 0x59c0b484930dd6 0x40e0c587790126) (w 0x2e9c34b82d30bed 0x1de4069870705de 0x16c404b8b16820f 0x15442a983310c06)) (q (w 0x73c0e58bc30532 0x6340c3810703a2 0x34c081877f054a 0x1c8435f87750e9e) (w 0x16143bc801d0e0e 0x24c24986eb0316 0x14542a1401d82ce 0x34e2fb86968127))))))) (q (q (q (q (q (q (w 0x1b02081c4971465 0x1b02083c2bb058a 0x7f4284410b89ce 0x148c4ac416783ee) (w 0x163a0c1c5430a8a 0x60e0c181878776 0x62e12c82530d81 0x87a0c6c05b0111)) (q (w 0x91c5d941a18736 0x73e150859c8397 0x2a740e9c6ad1171 0x1f62104c7730f02) (w 0x150449984cd112a 0x82415c86c11742 0xbfc18586750446 0x7439081cb060e))) (q (q (w 0x123c2aa42278f02 0x89e113877c84cb 0x1ce2135c9331305 0x185433a4227844e) (w 0x150449985910fb2 0xaec0838b7f1742 0x24a171c01d0e42 0xb8c3be426b84d6)) (q (w 0x167a113c739044e 0x7415082b9176a 0x2dac18542e38ee6 0xbec2d9894085cb) (w 0xc1c2c68239046a 0x1d3c3bc84cf0616 0x1dcc39086bf0eea 0x52173c78109ea)))) (q (q (q (w 0x1b04161864f16ea 0x69410c81d905c6 0x1e04480872105ce 0x204200ac697003a) (w 0xad451782e381aa 0x1244447859d0ab2 0x8645648adb03d6 0x7454881a5009e)) (q (w 0xbec2e6819285cf 0xc1c2478239046a 0x1de426782e50616 0x7415186bf0eea) (w 0xb9a0c9c7210f02 0x543bd81931202 0x89c29487730e72 0x147447940158dd6))) (q (q (w 0x20fc1ce875c8327 0x141c28481930936 0x74083851d03b2 0x20bc402888c85cb) (w 0x23ec2d042e78ae6 0x13e4286852d05d3 0x26a4307857105c2 0x123c1858307137a)) (q (w 0x1afc3ba82e70efe 0x7408389010b0a 0x1dec3bc84990e42 0x18a411d8b6085c3) (w 0x164451985a300ee 0x124440489431402 0x240410f8ac911e6 0x7439082e1034a))))) (q (q (q (q (w 0x5f42bf8a6a85c3 0x5417282e085cf 0x1ce43b986eb044e 0x240442d8a58802b) (w 0x1b02113c5150eee 0x73c0df893715ee 0x1454113826b0a2a 0x2382113c2010eee)) (q (w 0x89c14442e1838a 0xba2113c0150e72 0xcce40382e58746 0x15ba1b5c2c30039) (w 0xdb62c4858d07ce 0x18a21b5c36b0d81 0x94c3fd83d196ca 0x5e4290884f0446))) (q (q (w 0xdaa1ecc7210eee 0x144a1b5c01d127a 0xee43ae43e79256 0x88c11785430c52) (w 0x123c493850d0616 0x8241ec836b0efe 0x126414487210ef2 0xdec289436b8ef6)) (q (w 0x249a1ecc92709fa 0x1504262850d091a 0x1512249c4df033e 0x22421dec4dd077a) (w 0x15842ce859f0a3e 0x124c36082790af6 0xef400e87210eee 0x12dc2908b24896f)))) (q (q (q (w 0x1c8225bc3bd0eee 0x2cc09f450f8dc2 0x143c28881510a27 0x124c17686c101f2) (w 0x1c840e8801d0eee 0xae400e4523877a 0x14440a881408a4f 0x148c07c850f00b6)) (q (w 0x1c840e8877705da 0xff42c1450f877a 0x148402d87d9028a 0x14440a885270d82) (w 0x233428782ff0cea 0xef425b84910412 0xc2c111822f0c52 0x1c843bd801d0eee))) (q (q (w 0x1ce4113828906d6 0x7dc5ce4209802a 0x15c17f81e70cea 0x126c43885050612) (w 0x14543908777135e 0x79c111826a83cf 0x79e10087770a2a 0x41e2b98987020d)) (q (w 0x82c1bd818907cd 0x1dfc247892709fa 0xc2417e82fb020e 0x14a400e86bf0eea) (w 0xf62113c72103a2 0x41c304877f091e 0x89418382fb0b66 0x1dec0e882270456)))))) (q (q (q (q (q (w 0x1afc3ba877903ce 0x41e294801d0e42 0x41c26d85150665 0x148424986c083cf) (w 0x1c8418482231536 0x89e3bd801d0576 0x24c44728bc10fb1 0x130c360852111fe)) (q (w 0x19d44c6849111c6 0xaec0f3822705fe 0x1ddc08384af09b6 0xa2400e87730e42) (w 0xc9c288888a820f 0x1ce4083820883cf 0x123c27e4015802a 0x8260e28540820f))) (q (q (w 0x25f2113c229137d 0xc7445a426b8506 0xcce2238a10863b 0x1e441b5c47f0edd) (w 0xf664848694877b 0x154a1fec0671211 0x77c4a644938792 0x1c0058a52896f)) (q (w 0x1dba287cafd001a 0x137c59f4523883e 0x14ae23f87048a4f 0x14b62d585bf0229) (w 0xbda1dec6db0779 0x1ec10f453383f2 0x110427387148ae3 0x163e29587088b07)))) (q (q (q (w 0x168e18883150819 0x614103821f03e5 0x18aa2dcc22300c2 0x16ee0338a0f08fe) (w 0xc2a2dec3290741 0x17141814237846e 0x16fe4d281948607 0x2c222e2c07910f9)) (q (w 0x1ec11045c783c2 0x178e1318b848b9b 0x189a2fcc5bb1211 0x4040a4460394a2) (w 0x19c117820c8c13 0x16e448446438392 0x1b8609b82f48d5b 0xee427382590a89))) (q (q (w 0x75411f821c8fb3 0x17dc062863c90b7 0x77450a487f87fe 0x221620085529107) (w 0x87a445c09b0a59 0x87a446c245032e 0x2c72448c197037e 0x1aac14548958016)) (q (w 0x22be08c81371186 0x1a642fcc5f90e11 0x124c31b48c183e6 0x15a42b9814d00ce) (w 0x184a466c1f3100a 0x98c46688e185aa 0x238e37e8086919b 0x118c079861303fa))))) (q (q (q (q (w 0x23cc0388049114e 0x57409385730d56 0x29c45788170516 0x832024c2cd08fe) (w 0x190c310420d8392 0xb340f988cd019e 0x50c28d805c8c87 0x7e400480b103d2)) (q (w 0x17635585a10516 0x7dc37a8bad0d49 0x190c30d82d50c26 0xbdc460805d08c6) (w 0x1761668151102e 0x5342f0806b01f5 0x168423d83770292 0x7cc40281f90afa))) (q (q (w 0x19dc3a886c30f0a 0x11fc38480cf08fe 0x1a0c0e6855281f7 0x434035867b0cca) (w 0x146e0a4814d0202 0x33c20085530e2d 0x15a40f980fb0a36 0x168423d83770ae6)) (q (w 0x20142be847f03f2 0xa9c44286a686ef 0x15a42b983770d1a 0x205c17b8613100a) (w 0xff4312437784c6 0x174348851b8e02 0x7cc23f8151115e 0xb54024837680bb)))) (q (q (q (w 0xb3420d841d00ba 0x2324335405d8832 0x27e2321c70906ef 0x1a6437686a70ae6) (w 0xe8419486431196 0x10e4038843b0766 0x49c40b815d0baa 0xbc405388af0092)) (q (w 0x22d2024c47f01f2 0x23e42d044398ae6 0xb34470464383f2 0x12417b88170c86) (w 0x2324331404980ba 0x18b2442c69900bb 0x2306385815107fa 0x2304466c6db0cf1))) (q (q (w 0x12434d87830e16 0x2252024c1f308fe 0x230c2d081f905aa 0x230637082f3102e) (w 0x118c470c4010899 0x3ec0fc85a10292 0xbcc07c82d5112a 0x10645a982cd05ea)) (q (w 0x49a07dc41b083a 0x1a9a472c00d0016 0x22544028573106a 0xbd417980f905aa) (w 0x11a434c8b53059a 0x11fc07d86990cc6 0x233438540fb8832 0x23e634d8783119b)))))))) (q (q (q (q (q (q (q (w 0xbca07dc47f01f6 0x232c38548fb900a 0xb5444a8643124b 0x3e440b82f3059a) (w 0x221434d464385ea 0x230407d847f0c86 0x175428440498092 0x3ee23f81dd0a3a)) (q (w 0xc9a024c2c70091 0x221628886439242 0xbda495c18f041d 0x8bc457820d841a) (w 0x54431482c700ce 0x2df441248af83e6 0x278c1ef837900d2 0x121c1a4844d089e))) (q (q (w 0x40423481490912 0x1afc3ba874f1263 0x11fc3b88773126f 0x120438386750d2e) (w 0xde40358abe9277 0x113c4f183cf07be 0x12242438349089a 0x1dfc49ec10108d2)) (q (w 0x22bc33a893b0502 0x1afc3ba874f03e6 0x1ce434b847f0ee2 0x22be24080490ee6) (w 0x1c1c0f989370d2d 0x19d423f84810ee2 0x230624087731182 0x230249dc8291021)))) (q (q (q (w 0x12602488af058e 0x22be34c85f50e11 0x7cc2fa88590c41 0x146e0f9851b04c6) (w 0x1a44460c8590c35 0x146e0f981510a36 0x250612982590c25 0x12044d8882306ed)) (q (w 0x19bc36d8700929b 0x198c20f88c8929f 0x25344bec6a912b3 0x12423f88af0a36) (w 0x2164315451b84c6 0x14543df48af83e6 0x216431c494d8f86 0x26362b4858a92ff))) (q (q (w 0x25fc4c9c41f0b6d 0x26b4243497f83e6 0x1d2c3a4841f0792 0x25fe0a8897f0e76) (w 0xc643f885f1075d 0x167c2b485870696 0x122c231846b08da 0x1d443c28319890e)) (q (w 0x1fc23f8791083e 0x17c623f867703e6 0x1b74342893d0f89 0x24f24d2c75b0f5e) (w 0x19fc3d187550da2 0xb0c57e467f8f7a 0x1b462558281144e 0x15541a1848f1369))))) (q (q (q (q (w 0x19ec34183c90dda 0x11a423384650ce2 0x19c633f84870916 0x107c33886d11451) (w 0x98c0f985f1134a 0x1d222f8c28104ea 0x1cd439d866f127a 0x7cc2f8873f0d6e)) (q (w 0x146c140897f02ba 0x17c623f804904c6 0x17c435489590d31 0x98c28d828112fe) (w 0x1fe228dc04908fe 0x1d2c3128747083e 0x7a428a87c70616 0x1684179882903f2))) (q (q (w 0x17c60f981510dc2 0x19c618585b90299 0x2d0433fc6ad0615 0x1a64384873b0d5b) (w 0x1aa449886848da3 0x1d6c3d786dd0e32 0xa5418147a383e6 0xc1c2fa822b044a)) (q (w 0x199433d830b0b16 0x107c1bb841f0db6 0xb7c3d1841f00ba 0x253c348437783e6) (w 0x11fc2f886d106ee 0x22ba332c51b0092 0xc640f9467b82a2 0x143a18cc7510f0a)))) (q (q (q (w 0x19da3d1c2c30572 0x57403f847f0632 0x1e4439d841f0cf6 0x162a18cc04908fe) (w 0x23840a4467b883e 0x22be23487c7890e 0x1aa434288e18202 0x256608087c6929f)) (q (w 0x121c0a484470811 0x107c02e841f088f 0x12ac57c87a30172 0x107c4c6859c80bb) (w 0x17c44a7805d12ff 0x12428d86650632 0x17642c862c8093 0x26fa18cc1f302a2))) (q (q (w 0x8a418583070602 0x146e0a480c913c6 0xc642f8c6791092 0x1d4c34d873d0f06) (w 0x11fc02487930d8e 0x2164314404983e6 0x1762332c7390633 0x24c433a494f874a)) (q (w 0x1c1c3328151134b 0x1a5c35f87750e9e 0x1243b9847f0ee2 0x19924d6c48103e6) (w 0x199624081f30092 0x120406b80d51275 0xe4403082109277 0x15e40e481f708f6)))))) (q (q (q (q (q (w 0x3cc0c285a10fde 0x1e8c44d8af90dae 0x24f43bf82811276 0x26b433281510cea) (w 0x1afc3b987710d2e 0x1243a787750eee 0x126240847f03e6 0x7e42cf845705ed)) (q (w 0x5f40fc89668ccb 0x1a2634482f29277 0x259e2d0845705e9 0x141a4d6c7ad1431) (w 0x1222283cafb112a 0x12424149b18c06 0x19c415449b587fe 0x26de35687048ce3))) (q (q (w 0xef434249bb8d2a 0xa9a1dec7190d52 0x280e38c8a0184c6 0x1cda50ac4e90a89) (w 0xb1c50cc0491376 0xa042998a2894a3 0x294e40b82f50c26 0x1d9a52dc2c30572)) (q (w 0x1cdc3b7876b1526 0x2afe4c987c29563 0xab42488adb1561 0x14340fc8af90fde) (w 0x115c2d08af312be 0xae440b8a530a1e 0x26d407882c31563 0x1240f98a1914a2)))) (q (q (q (w 0x28660bc8a52936b 0x1aec3b189310ce5 0x294634a87050e9a 0xe341df4b09963e) (w 0x49a58cc9330a86 0x21643134b1d809a 0x1240f98737164b 0x2c260a88b08965b)) (q (w 0xeee2a183bb08f5 0x2d4644a88e505f1 0x2c263b08b090eb9 0x17825adcba50b41) (w 0xeea235c46d08d6 0x261c2908af307f2 0x2c2459643bb84a6 0x11b64da804903e6))) (q (q (w 0x26d64da80490eb9 0x226c0e481850421 0x2c940f94b098fde 0x2d8606d8b08964b) (w 0x21d25b2caf90f45 0x167403081f70722 0x3cc5b087ef0b42 0x1db41408b650f46)) (q (w 0x2c7c34a8673127a 0x1d843a686bb0ec6 0x54452280db03e6 0x5f457b40f388fa) (w 0x26d402480f290eb 0x1f1a024cb2d08da 0x11fc2fc40f3821e 0x33c3e7862288db))))) (q (q (q (q (w 0x17e60f988a900ce 0x17e43f389090dfd 0x17e600a81f308da 0x22a60f988c10092) (w 0x1c9c39189310cd9 0x26d637f86b30e3a 0x19dc596c0cf1179 0x232c3354b618e12)) (q (w 0x2d84079810f08d2 0x26d623f81f3136a 0x1c2c3c187f50e49 0x26d623f8015136a) (w 0x2d8633186150d1d 0x1244548151136a 0x1c1450789089153 0x22a434a801516cb))) (q (q (w 0x522454c04903e6 0x2dc60678b6b9426 0x8c435286f50365 0xbfc18486f58446) (w 0x1c7c3828b710cc6 0x1f3c36d866c96ef 0x2e16067847f0da2 0x22ba5c8c7f50f05)) (q (w 0x19ac38488af821e 0x545c2870b0dfe 0x525b0cb6108fe 0x22a40a88b611376) (w 0xff434848a98092 0x5431281f30e02 0x24c21fec0491152 0x26ee39a86b70e7e)))) (q (q (q (w 0x2d8639d847f0e6d 0x19bc34887011376 0x22a439e83fd02a2 0x295c4ac43fd83e6) (w 0x256623188c29153 0x52a4ddcac30ce5 0x25d42444ac39426 0x19ca4bac3ad156e)) (q (w 0xff2082c75f020a 0x216431143fd858e 0x22a43364ab783e6 0x543918ab702a2) (w 0x1e42454c47f0092 0x2d8c31c4ab79326 0x118c2cf85690cf6 0xbb255bcab701e6))) (q (q (w 0x150c28a878b03a2 0x27cc3c682ff01fe 0x8c4111847f0cee 0x2cfc266858c93e7) (w 0x11a43428681083e 0x88c11889f301e6 0x22a455b81510616 0xff4024801503e6)) (q (w 0x146c33c48a988fe 0x2d8c31681510a37 0x1d4c3928783021e 0x11fc45487930d8e) (w 0x22a6024801503e6 0x167c2b4867b0edd 0x120c00a815d08ea 0x57602483fd1152))))))) (q (q (q (q (q (q (w 0x27ce17f89930d09 0x2e161028a1305d9 0x128625284a10b0d 0x26ec4f98b851585) (w 0x7cc38f815d02a2 0x22a41fe8049002a 0x23020aec8a90ec2 0x121c234866302a2)) (q (w 0x11fc34c86a9083e 0xff4024801503e6 0x1a6c0ae869502ba 0x6e42a0415d82ba) (w 0x1cec5b1862487fb 0x22bc33748a988fe 0x11fc39d88a902a2 0x1cf400a81f30e6e))) (q (q (w 0x1a44024815d0e36 0x24cc4f4415d82ba 0x22a628a85090126 0x2c7a457c4810e3d) (w 0x22bc2408a0f0fce 0x23060ae804903e6 0xfa40478381172d 0x4d43e78489090e)) (q (w 0x19cc17f84690266 0x1aec3b18b1f020a 0x120403580690e9a 0x7cc38f8b2908fa) (w 0x57423e84810092 0x12043b088c102a2 0x120434a404982ba 0x1cdc0ae8049011f)))) (q (q (q (w 0x1c22024c15d0902 0x832082c771019e 0x8bc106413381f2 0x4d6033814b01f2) (w 0x52407c8a0105e9 0x18a431080cf02bb 0x4d616381f3026a 0x216431489930c71)) (q (w 0x1c1209ac1f3026a 0x21640f9420d9212 0xbcc57c88948703 0xfa449d861287d3) (w 0x1fac1054621902e 0x222c50847eb8292 0x63c11887ea9117 0x2641028b349183))) (q (q (w 0xb7c0a487eb0a5a 0x4140c7806900d6 0x1b0c3a8870903e6 0x10324ddc12f08fe) (w 0x14b404d83a50b7e 0x1e1409781490912 0x2bea296c7510d86 0xee459588ff16be)) (q (w 0x1e2416a852d0f1a 0x107420d82cd1376 0x1840358069090e 0x11fc08282df03e6) (w 0x14b623f87091212 0xb542d086ab0c41 0x222c0a445bf859a 0x14b423185be8c43))))) (q (q (q (q (w 0x1224084894e8a5b 0x16fe20d841d0f8e 0x121c38186af0e1a 0x222e034806b1182) (w 0xf243f584b10a9d 0x167c38b850d0ad2 0x118c46086ab0b42 0x12c60a682311116)) (q (w 0x1fae20e83a90915 0x1f1c23384650bc2 0x32403481470b62 0x1c0c357870d019a) (w 0x4cc0a5488b819e 0x12c611884b11116 0xaaa0c6c2530319 0x222e0a480f91232))) (q (q (w 0xb3422048c1831e 0xee43ec8919831a 0x12c403088c10e2a 0xee448c48c1829a) (w 0xa4429985829233 0x88c4df8543167e 0x1c3406681331372 0x1c541dc87030d5e)) (q (w 0x1ac408c814b019e 0x1c543ec891900c2 0x4ce25888c1019e 0x222a258c7f103e5) (w 0xb3457d45838cfe 0xee43ec8b2b031a 0x12c42c187150e22 0x7cc296813300c2)))) (q (q (q (w 0xee445844b1829a 0xc2c11182310e2a 0x4cc25880cf0e22 0x1a22099c52d03e6) (w 0xb3436044b184fa 0x1df41dc87d9031a 0x14b60f980610fe2 0x62c36085330a85)) (q (w 0x1df416683b90fb2 0x14b40a587f101f2 0x19aa099c1f30266 0x11fc356870911c2) (w 0x62e09a80490266 0x11fc3b889370ce9 0x124099818b0e0e 0x1882099c13503e6))) (q (q (w 0x1b0c3a88791083e 0x33c097847f05be 0x3e450182f48317 0x14b620f80cf0292) (w 0x33c0a48333090d 0x1ac034818b0a5a 0x62e067814d03e6 0x7342d880c90811)) (q (w 0x15a42c3834b0bc2 0x118c23384650b3e 0x1a4199c4870916 0x7cc2c1c06b0a5b) (w 0x1c2438186af0e1a 0x434199462188fe 0xcce0a680cd0296 0x1c2441187190c42)))))) (q (q (q (q (w 0x62c38686af0e06 0x113a0c5c13308fe 0x1886233848906f2 0xc0a33fc9b90295) (w 0x2cfc26683070cd2 0x8c4112822b0efa 0x1afc3c0830b0446 0x7cc097818b0eea)) (q (w 0x62e099813505be 0xdde23f83770da1 0x1afc3b889a50e0d 0x62c1bb874f0eea) (w 0x4ce0f9847f0266 0x4ce09989b70eb9 0x6a4518418b858e 0xdde01980d700ea))) (q (q (w 0x1262334c11d16e5 0xae41bb8007168a 0x2e0c253816f0586 0x46408e847f0502) (w 0x2bdc3f88abe8d63 0xae451483e915fa 0xa22368c8170586 0x35c3d1817d15ee)) (q (w 0x1ac440b86d10cd2 0x1ac602d81408513 0xa260f9828914b5 0x1b460018005024d) (w 0xecc1c380611609 0x11ec58481ad115a 0x168406a896b0152 0x20a457c8579024e)))) (q (q (q (w 0x1b440f982810dae 0x11fc52282b911ca 0x1fc43f946d78586 0x1c404483a30912) (w 0x2be40ff827f024e 0xeec36b8a291622 0xb0c15c88e501f6 0xa2423f81f3148a)) (q (w 0x12409a81330316 0x1d4657e82f48daf 0x2864445c61316a1 0x1b5c52282c30572) (w 0x4d423f818b0512 0xb1c55841358266 0xfea0c5c0d70586 0x2c82144c1250246))) (q (q (w 0xb1c16182b91432 0x4d4241818b0512 0x3a099c1f30266 0x4b2007c007001a) (w 0x63209ac003000a 0x2c096418b8772 0x43c37f418d801a 0x1c448080888513)) (q (w 0x2a5a038c47f025a 0x27423c85110876 0x22602d817f0162 0x1c41db83b303cd) (w 0x17e4044805b02fe 0x1c623f81351032 0x1c423f82d50319 0x38c817059a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,8412526040113757683728),(10,117660630597718),(14,117660227911766),(16,70427603630808318149271692),(36,105564794527897),(37,111611974123661),(39,96768768655499),(46,79171280183343),(54,163421989087055435124835434502),(56,22747005692484124496635724307313589955599490621471),(71,1761310),(73,132506923434160),(87,8120934488),(91,121508115734677),(105,963870386016665623),(114,117659959230615),(115,134156727574675),(121,3579082731498989117471),(125,1058459724436316316),(126,1012654900665982928595003260938),(129,73450914551752541345202310),(130,8043744286519219970071),(131,517972787932512298),(133,75264524651110567131840598),(148,119859250954395),(149,7822338331537795268742),(153,529896372153350253878895452191),(174,102808028438550),(176,10847144907794660253702),(177,2170465435547780508135207559380998),(179,129206173704365),(180,16712081601),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(193,75264524628591469214933137),(195,1085492868750647441),(197,72845418363038630533013646),(201,136905507037357),(202,1468229558448218118),(204,792729753027199111),(208,941366133386502310),(213,819750800968704134),(214,126455515504774),(215,1035927981128999046),(217,136905372303390),(229,132503634829481),(230,2028466291749516060052333485178886),(231,1933493),(233,1085434037160050753),(244,1053937981860438154),(245,1053944578930204810),(249,1425454),(260,132506990280873),(262,927841584635174926),(275,16616688747293212372292601788047179791),(276,122406174417886809864421391),(278,544997684566941737),(283,4362412049),(306,517972787932577842),(309,1094498968963309715),(312,14757656497436332810258),(313,18943527341843943880276972752645275665),(323,950361788171845811),(324,6863008500583537827867),(325,1089971177462849682),(326,1089973376486105234),(327,8117288054694580789395),(368,127008761110697),(369,64684283546847403920375894),(370,15839404129),(371,136905305702581),(372,15838486608),(385,247606446115881701997610811420),(396,963849490866380847),(398,75264635376618705331634390),(399,136904567341208),(401,1058471821681836238),(402,1121528264047395029),(407,30226318708690562383929350),(408,194620672491619),(409,20106601917395091675491289082651467790),(426,136905037152437),(428,1094503917571219657),(434,1486237360156401674),(435,32040223946946570214768650),(436,129207784562893),(437,16644792440),(438,1675405589486567476),(443,8523328107792261324935),(448,11677474833),(452,129207784546474),(453,117657945710681),(456,8154384215269987958920),(457,1067447680156934282),(477,1085487368574828689),(478,1116992773615976535),(488,963849490866233359),(489,282280555275775397087943393298),(492,113255536582670),(494,8633918499143869104299),(499,277331515718200797126260490274),(500,8744783614469786189992),(502,133605831155925),(507,792729752825897095),(509,113259496685702),(510,1085497268139008167),(536,1026940026482163865),(540,9187573047676253159636),(541,1121521666105114777),(543,136354006220952),(544,819754099772031030),(547,3579078226250094075926),(565,123314123386407213708361757),(566,62568626428467720271290399),(567,247616118703174372530829410332),(568,133606502260949),(584,16242262243),(585,522480784801194034),(586,32039338462675541940060166),(588,15705358563),(589,16242229475),(590,136355079839911),(592,8121000024),(600,8966171564952132108460),(603,102816082534539),(604,1085495067438227601),(607,102266595106962),(619,891350682082563552436161937447),(620,13282196222757367775281),(625,1121523315976298665),(629,1121530462063894697),(630,1117024664621465768),(631,75264635363109006095352008),(632,74962293182703809416765640),(633,1117024664621220008),(643,8707921674059747000488),(647,68915671624575129729958038),(648,125359158263965),(649,8117382631936224346265),(653,212352814255949565983839192130375427285018),(657,1117005963795832919),(659,8892371088853192482961),(661,14698332214),(662,1349331213576606441518077052290890556883722246),(663,544997683829080129),(665,130304678666394),(670,8892272009660383592600),(695,1675403390463148084),(696,932341891634348167),(705,164713282907300591005624640172227851182095),(711,12214550582),(721,5839020054),(722,14351864145614343323654),(723,8633913992245169733770),(724,14499438098204019736582),(725,14647012050793696149510),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,837768498281513018),(731,8120967256),(732,3288653839),(733,648567827518971919),(734,936862535503691847),(735,1260128232782504238789783304341629510814351366),(737,3350811),(738,932341341543014539),(739,8670811983992216232071),(740,3187015),(741,102816082608267),(742,932341341542989959),(744,1085496714558021771),(745,9150675063626861543596),(746,981896331747737756),(747,80273610948638),(748,2028448957264014187361744988487686),(749,14647165200672710262850),(750,3285323),(751,14942313105852063088706),(752,15052993570294320398402),(753,98417498316822),(755,252561531298705554139634548742),(756,13724918086023686815826),(758,1035908187906162790),(760,296752145929454818358566544300634982858783),(762,47832447205407),(763,963870386016215063),(764,529900905809695308619011194911),(765,16175161564),(766,1080944184179867760),(767,68916815309192502525001821),(769,1080977169931051089),(771,1058448728514674830),(772,50029859676182),(773,1116972981198831736),(776,1053922586415644778),(777,1026919683100868776),(778,4362559517),(782,1085489020191482032),(783,1121523315976560841),(784,53332421484570),(800,810742502202212376),(801,1085492869287542984),(811,1053941280395296874),(818,1099008615904665773),(819,2454431560583041301546289728946210),(820,7896048723000072126550),(824,35737819144214),(829,66528238903383),(831,122407096840658888262008838),(836,1053945129088696492),(847,16108036313),(853,16712098012),(854,47833118335007),(856,8117346603139205382289),(858,837749804301860922),(860,864771402066083904),(862,1053905541636317214),(864,963869287847886934),(866,981864992377716826),(868,80273610948704),(869,1876188),(871,1035943925054292115),(872,119857237680263),(873,981878737481195666),(877,409875398537764893),(879,133605831188693),(880,995398333932773533),(881,14765629643),(883,517963990832963606),(886,517963990832963654),(887,1094477524124123270),(888,4243161012903637934105),(889,136905507037415),(890,1121432044631875614),(891,16712040629),(892,4243237584543737667631),(894,14026547292),(903,106114483224721),(916,73146875099735434166681735),(936,8412557571358731862170),(970,98967590600800),(976,1035926881885814886),(977,8412557571358731739286),(978,102816082665619),(987,9150675058121249792105),(995,3579082731498988888090),(996,125359158403281),(997,1117019159009239136),(998,1117024659184681049),(999,50031738740758),(1000,1117012566838542358),(1001,102816283811987),(1002,12550815771),(1003,837722313356206107),(1004,1121528812259319953),(1005,1040432131049119914),(1006,1080943081916342302),(1007,131953946173615),(1008,74962256293719262832951494),(1009,1053962173196869770),(1010,1026937277300465809),(1011,50031738740750),(1012,12550619179),(1013,62128917241929),(1014,8966203116540420317386),(1015,133603213631658),(1016,7583834159),(1017,8855419025868775497821),(1018,409875398806396959),(1019,8855139778499468304443),(1020,62128917250065),(1021,481917598943272974),(1022,1094477525801844870),(1023,102816282828814),(1024,30238650343438),(1025,102266796662930),(1026,16375980203),(1027,132506923630800),(1028,1044962122311065775),(1029,136905506832562),(1030,132506923581642),(1031,106115422847129),(1032,963850593868234838),(1033,120959232483488),(1034,136905372803245),(1035,229),(1037,106114617548960),(1038,1040432131183337622),(1039,125359158419656),(1040,136345415245854),(1041,1117010367546597430),(1042,14315123807345938333762),(1043,120409073991819),(1044,12550815883),(1045,1058448728581857446),(1046,1062978718233223343),(1047,136905506963634),(1048,1094504467595583658),(1049,1094503917571162290),(1050,517964540790104090),(1051,136905507012824),(1052,1085494517078286505),(1053,132504104575136),(1054,1044962120432017583),(1055,1040432130981970062),(1056,8486484121853924925523),(1057,8929260079443331440723),(1058,517972787932479526),(1059,1053905541636317280),(1060,981870487116439579),(1061,16309330130),(1062,932347939015483531),(1063,74962293209726508034556072),(1064,7583834129),(1065,30239925461017),(1066,133605831123122),(1067,136351657074840),(1068,4362461201),(1069,842269349196734606),(1070,12550750259),(1071,12549775403),(1072,12550840474),(1073,963869288183464022),(1074,16616688732438838669006218255830958086),(1075,2028404384168011861222355525255174),(1076,66528238903321),(1077,9150422825756194070571),(1078,1085492868750647503),(1079,129207784038539),(1080,132506923581610),(1081,96218408665131),(1082,136355684163757),(1083,1802357),(1084,134156593750236),(1085,517967838720778295),(1086,96218677321870),(1087,819738700904062999),(1088,1933429),(1089,1085496717980688557),(1090,1085492868750573725),(1091,132506722107441),(1092,1117027414004564148),(1093,68916815340722098231640220),(1094,824254950418817166),(1095,136352328163480),(1096,100617059377294),(1097,864791196027125912),(1098,1026919682631098536),(1099,8486326530506415587462),(1100,9150454355355659141272),(1101,1094477526070509718),(1102,1094477526070542490),(1103,1085496718115152076),(1104,8486466091509342396455),(1105,133603213631642),(1106,123615875086320927760302090),(1107,136905573990569),(1108,8892389102701946159248),(1109,47830836396057),(1110,1094498968359362743),(1111,14429929530),(1112,1121528813870252208),(1113,414381198463688735),(1114,9003105606939157643476),(1115,132505111232617),(1116,1085481867526471745),(1117,134702725243050),(1118,32437673631766),(1119,544997684231807001),(1121,16711909557),(1122,1121529913046163639),(1123,1044962120431968425),(1124,53332421574685),(1125,47832447049754),(1126,6715317457154812338207),(1127,1998941),(1128,16375357528),(1129,9187577559523492823249),(1130,396364600662482975),(1131,409860005039521823),(1132,1067482319605629128),(1133,1058442681200525451),(1134,127558852821161),(1135,136904701657257),(1136,436899197472727069),(1137,53198086258413181485195356),(1139,1040455772629491847),(1140,1121530463808970968),(1141,136905506963666),(1142,136905507045596),(1143,14563418204),(1144,14832836705),(1145,16712098028),(1146,16376496221),(1147,8707921672962785788108),(1148,981884784794665047),(1149,134152969404589),(1150,15839371467),(1151,1121528814205984976),(1152,1450049),(1153,132506990542913),(1154,810743601982406702),(1155,5030639290387257434695406313472150),(1156,47832447049742),(1157,66526963793945),(1158,792729753094414482),(1159,134697892724818),(1160,544983389170819097),(1161,8892389113699881304268),(1162,14764941400),(1163,1085496718383251629),(1165,12549775387),(1166,1062978719844114637),(1167,16309256373),(1168,16175038669),(1169,16309256405),(1170,819707914578288666),(1171,486447590205251631),(1172,129757674537117),(1173,463901001410535438),(1174,1085494518957662409),(1175,134702725243034),(1176,2028481148238286020342419254665245),(1177,132506990485680),(1178,1040455772629557383),(1180,133605831139541),(1181,8929291587603662266541),(1182,2332724721747607905148502559416349),(1183,127558852821063),(1184,8892357563211104788625),(1185,127008761258150),(1186,132506990739537),(1187,73450951463264434129682638),(1188,1044962121035997319),(1189,133605830910133),(1190,1117023007769755754),(1192,129205167038618),(1193,8560329705972183711912),(1194,8929061901822569136274),(1195,517961790601289747),(1196,16711589981),(1197,1121521666105204940),(1198,9187564037178396377293),(1199,15772385453),(1200,16376012973),(1201,14765629613),(1202,15772385485),(1203,129757070450866),(1204,1089973926376145066),(1205,842273746773524627),(1206,972895730300797011),(1207,102816619602074),(1208,136905372819625),(1209,94015492808802),(1210,62128917061649),(1211,414381199000559645),(1212,102816082509963),(1213,1058448728716075162),(1214,9150287675434228965406),(1215,129750493044823),(1216,30238650351641),(1217,129757674610888),(1218,1121529911972421813),(1219,16376537261),(1220,16376537323),(1221,75264598474123358255087816),(1222,16442663000),(1223,9187564046524983484569),(1224,8670987639222433071242),(1225,8120967255),(1226,16376488109),(1227,1085496716772614289),(1228,1121521666306441416),(1229,1121526614914212056),(1230,53332488675353),(1231,102814673199251),(1232,123615875086320927760424974),(1233,12027736551604970209352),(1235,995415378108162204),(1236,123616834470152191827386402),(1237,10402127886),(1238,1089970077414260850),(1239,136905507086571),(1240,1080977169931051100),(1241,74962256293719262833090758),(1242,529900905809695308619011293215),(1243,927841584635453471),(1244,122407096840658888262115334),(1246,4362559541),(1247,122105197422654854925770786),(1248,133603213394067),(1249,436899197137166362),(1250,129205167055002),(1251,1094503917571219669),(1252,1085463729074946190),(1253,8486322025257252274310),(1254,32039338462675541940101126),(1255,47830836387854),(1256,1044962122311000233),(1257,133603213615274),(1258,8670987648019868237962),(1259,8117409653533988520083),(1260,14765400237),(1261,1049465169229701263),(1262,1121529913046163637),(1263,1040428282691272873),(1264,12550750355),(1265,50029859676174),(1266,130299309342762),(1267,9150670557827942441133),(1269,842269347921715334),(1270,8966135548799832473746),(1271,564555066033151200969620537478),(1272,8523413684433464967302),(1274,1040450824424702118),(1275,1040455773166624934),(1276,134155050057884),(1277,4280162589091381600311),(1278,63225878470694),(1279,15839174835),(1280,12012937238),(1282,8929305058264664907793),(1283,1035927976296177703),(1284,522480785875066930),(1285,1121528814205796553),(1286,136905507037410),(1287,113259361722383),(1288,396364601467789343),(1289,113262181187611),(1290,1085481872895901865),(1291,8929021365024385925136),(1292,9150427334307650838682),(1293,8412584591307564245134),(1294,106114617442449),(1295,8412526042313250930856),(1296,98967590600734),(1297,102816149790890),(1298,102816149790893),(1299,136355684114605),(1300,136355684122804),(1301,864790096045736000),(1302,58035339234529919429312576),(1303,824256600088977543),(1305,8523413693231168536710),(1306,1094503917571063974),(1307,1094503917638443174),(1308,1080994218401956011),(1309,11745444009),(1310,127008760971335),(1311,995415378779332754),(1312,1117025760575856811),(1313,6862977020473640075402),(1314,15369715868),(1315,1117025214175502509),(1316,129207784399021),(1317,129207784300717),(1318,102816082665626),(1319,12550840490),(1320,7600878299268933967919),(1321,9150427334307650797722),(1322,9150566928848098377817),(1323,837755298839748666),(1324,132506923630768),(1326,968374537145409671),(1327,1089973926375932050),(1328,102815948292235),(1329,102814673133707),(1330,136905506562221),(1331,8486321992267675230262),(1332,102816216883354),(1333,134156526633132),(1334,9003092074696912765099),(1335,1080966727054254252),(1336,71032730812578761746538634),(1337,864740062561566745),(1338,1058470170803527855),(1339,1040457423172321486),(1340,131957100290220),(1341,995413179554291858),(1342,544997683828563985),(1343,1040455770549117063),(1344,792729753027223687),(1345,788221753809838223),(1346,96768768532615),(1347,1117024664621293736),(1348,1026935627428765867),(1349,1085496717980590253),(1350,130303873360038),(1351,70729023428980979902275750),(1352,128655344132265),(1353,4464621031976145002543),(1354,134705611301043),(1356,1121528814205788361),(1357,1121528814205984944),(1358,136353804386393),(1359,1085496714558021774),(1360,136905372598441),(1361,684613670324084766),(1362,963875879346765849),(1363,134704335896755),(1364,963883580156289113),(1365,1053925882802675799),(1366,1089954680358510679),(1367,9150449805020680085568),(1369,1085473625149415454),(1370,128104850071694),(1371,614084151255816803864908521503),(1372,102816485163155),(1373,70730536080009972552138919),(1374,8892199938323725557814),(1376,1103507266723184821),(1378,119311374590104),(1379,517972787999858726),(1380,8744810635517526139046),(1381,10133889062),(1382,981899631557959818),(1383,8671001163217602461900),(1384,129207985979598),(1385,869295345074798638),(1386,16175112368),(1387,614091105974070521880817033383),(1388,4929100957977402469016370397888576),(1389,9150666051479267508390),(1390,1040432130981437511),(1391,13892272158),(1392,1094504467058622643),(1393,17115838912022541379696567684838801414),(1394,932341339932188702),(1395,9150611980242568675448),(1396,1116991675178483832),(1397,8929206034048377094166),(1398,981870491076845706),(1399,1049431082355728518),(1400,62871780364736984255660168),(1401,16175038637),(1402,522480785270988887),(1403,1117025764669554861),(1404,130304678707373),(1405,124806650757288),(1406,8412557571359201657000),(1407,68915413320611904489603206),(1408,66528239034471),(1409,129205167063215),(1411,1085463728873414798),(1413,153824247165813226898073070772647151149090),(1414,16108044469),(1415,8634121186418619629703),(1416,9150675063626861543601),(1417,648580472037040158),(1418,47832447107097),(1419,63225878470678),(1420,8892393614549924053136),(1421,136904432869548),(1422,981870491076804751),(1423,1761370),(1424,113261778665640),(1425,1035941176207073319),(1426,113261375782977),(1427,981870484633411611),(1428,981870484633411598),(1430,391845606865494045),(1431,1089954680828477532),(1432,9150620988537844391975),(1433,66498447125093785481150608),(1434,16624574905800796888358939),(1435,85768014356507),(1436,6862891406993494630427),(1437,73148645811492583603830831),(1438,70730204065620645653119023),(1440,47832447107103),(1441,292766415063343126),(1442,1094503914618151085),(1443,94011465785382),(1444,62126769537071),(1445,1761376),(1446,981837499284578326),(1447,25840603807761),(1449,16711983320),(1450,842273747444818090),(1451,136903023493273),(1452,1099011913835569335),(1453,1085497267870982320),(1454,1067480117562171565),(1456,12885639232),(1457,409860004838105105),(1458,7600878292671192752159),(1459,122408203798460336674799682),(1460,112736502093620529255030818),(1461,927843788288942102),(1462,7896017208799139078230),(1463,1058470171944239243),(1464,7600896313666772066335),(1466,14698594390),(1467,616556406106838066622141833263),(1468,8523413693231168536719),(1469,70729798237268071574225031),(1470,117570471175457090184601610),(1471,8892294512816187367510),(1472,14362034262),(1473,8966135553199758000274),(1475,7896075757243361075286),(1476,96768768655375),(1477,106114684526745),(1478,579425760714622238660811366566),(1479,7896075754493575372886),(1480,8043212809534307754015),(1481,9187469458284666486870),(1484,18943527408703889820046173562302840850),(1485,1085496718316142761),(1486,1085492866334433437),(1487,8523413689380864647334),(1489,596756015603432663545757900886),(1492,274752016553861142),(1493,436899197137412125),(1494,62128917282833),(1496,1802421),(1500,132506990706864),(1501,7895855044022946725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc01b89010119 0x5fc02d81410a22 0x11040678b428113 0x22416682d50b6a) (w 0x1c600a85f900e2 0x2d5a044c0f90291 0x2d9406780890d62 0x1c4241870508ea)) (q (w 0x4cc00a81f30092 0x23623c896280e3 0x26d4038c2c700e1 0x540f98b770266) (w 0x1c616380710266 0x168c3c286c310c9 0x81c102810f166a 0x5340a4806b00d2))) (q (q (w 0x2761158225019e 0xc2a096c6ad0dfd 0x14b40a5409d813a 0x1c240878149019a) (w 0x1abc38188230e32 0x11fc096809d0e1a 0x544db801503e6 0x176c2f983ae813b)) (q (w 0x26fc1148332825b 0x150c29085b50522 0x1cbc31183b90586 0xc2c1118231045e) (w 0x1ccc20f84470192 0x1acc38e87270e46 0x1f9a09ac1f308fe 0xbb406482fb044e)))) (q (q (q (w 0x2534435810f0292 0x8c43e183b90a86 0x1b743c8830b0446 0x11fc55b875b0f5e) (w 0x5409a899303e6 0x2760998071013a 0x1c404e89930edd 0x2c82038c133002a)) (q (w 0x19cc16682d5173a 0x88c118876b1262 0x2d4c0f987050616 0x2c7c3b186bb0e9a) (w 0xb1c0388481086e 0xa9442f8210813b 0x19c4065867e8267 0x636240876e826b))) (q (q (w 0xa9204ec09d00e2 0x81c0f3c3030526 0x8ac1128931060e 0x10a426b42058616) (w 0xa4c2db8589054a 0x4d430289bf0532 0xc1c118822b040a 0x1d8c35d874d0616)) (q (w 0x2e741dd413585be 0x4d438287650f46 0x189c118876b0446 0x1c1406d830b045e) (w 0x11f42408b1f026a 0x4d6038809d03e6 0x16da102c2c70edd 0xc2c4df862116ce))))) (q (q (q (q (w 0x12043a686bb0ec6 0xbec0f98b1f021e 0x1c409a809d115e 0x11fc3b04071860e) (w 0x4d612c8526813b 0x81e03886ad0e15 0x89e038805d03e5 0x150c03089ab0a65)) (q (w 0xc2c3ca82230316 0xae424183b90586 0x17c40f987f10f36 0x1243c18207044e) (w 0x1d4c363879303e6 0x1c404e80710ee6 0x47408c86c8840f 0x1c9423f8b90844f))) (q (q (w 0x1c43b9870b040e 0xb0c15c87948453 0x1843f8879b0316 0x1245b187e70c5a) (w 0x1c9423f878303e6 0x146c1148071040e 0x1d4c363879303e6 0x11fc3c1810f0ee6)) (q (w 0x1d8403882070e4a 0x1260388b4b00e2 0x1a52038c1c511b9 0x27fc514418b95be) (w 0x8a6222818a840f 0x1e8a117c1cf1451 0x264c35443af968a 0xc2c34b86f50767)))) (q (q (q (w 0x260a1dbc0490d16 0x2964049851506ae 0x12404783b686af 0xeee16a8a20876f) (w 0x2c003800d0bf9 0x146e1e4855489af 0x107c243452784da 0xe8c45b85868a5b)) (q (w 0x118c2cf848b0ad2 0x2ac4014587890e 0x157a055c55d0abe 0x11ea143c55d050e) (w 0x168449983f90a22 0x44c2d745f18b3a 0x23dc47e85048227 0x17e61d78a268be7))) (q (q (w 0x12602483b70d35 0x1d22088c1110225 0x2d0434841138de6 0x120439b43b7831e) (w 0x1b941db87390ce3 0xede02487010e86 0x179a33fc0490e6d 0xa9c206841d04de)) (q (w 0xc72137c3c90dce 0x1a413787490ae6 0x1cd435b874100d6 0x1ce406786e5095e) (w 0x11fc39d87010902 0x33c1db873d029a 0x120438086910e72 0xaaa18ec0490cfe)))))) (q (q (q (q (q (w 0x178c2b3468b84c6 0xca41e087490996 0x107c46a84090dce 0xedc39e831d0e96) (w 0x1c043488739019e 0x19fc240847f0e76 0x263c29f431d8092 0x178e26d83b911d2)) (q (w 0x1d1c46785bf090d 0x1cfc3a085730bc6 0x1cec39c87350d6e 0x1ac248848108fe) (w 0x534033862500d2 0x1a4439c80cf0e7a 0x16322dfc4810e02 0x16a42f28195068e))) (q (q (w 0xbe22f1c06b00d2 0x1c6c27e81c91402 0x53c07c810f0892 0x235420483cb0bc6) (w 0x12342df874b083e 0x1ce439d80cf063a 0x1d1433f848108fe 0x1b9439e87350d6e)) (q (w 0x12bc02486910e02 0xf04230431d876e 0x16fe0c28a3c8893 0x1c0439a86b704dd) (w 0x1cec2408739095e 0x178a089c11308fe 0x33c46a84090796 0x44c3a5826f883e)))) (q (q (q (w 0x1cec25787350d6e 0x120439c80cf08fe 0x1a44034806b0e02 0x242439c41138dca) (w 0x1a4408987010902 0x1cf41db831d0cfe 0xf142ec41138092 0x16c431085e0863b)) (q (w 0xede034806b028e 0x163410884d302c5 0xad40c283b7065a 0x1b9c19580b90192) (w 0x1d2c20f856b0dda 0x15541318295058e 0x1cfc24783c90a9e 0x1d0c37287350d6e))) (q (q (w 0xede0e888d68423 0xf1613182810e36 0xf142b386cf1705 0x1cec34882110e92) (w 0x19fc240847f0e72 0x44c39e87450932 0x1682108c0490dca 0x115628283cb88aa)) (q (w 0xd9c24a832b12ad 0x1134228846508ce 0xb1c55743678792 0x1ac1b381470dce) (w 0x13d435b873f00d2 0xd9c01e8990892b 0x53c22880cd06be 0xf2427a82df021e))))) (q (q (q (q (w 0xb0c2fc8a2a86cf 0x1d2c20f86e70172 0xd9c38d82b9058e 0x1d043a4849b092a) (w 0x1cec37286b70e7e 0x120439c869108fe 0x2b8c20543678e86 0x13442c644958812)) (q (w 0x121c2d884650bc2 0x1ac03484950192 0x119c2434495883e 0xb1c3a5841f092a) (w 0x1b9439a86b70e7e 0x12563a187390e76 0x28aa268c7e70d21 0x1c6c15c82c3168a))) (q (q (w 0xd9c24a873b09a2 0x19fc240847f0d22 0x12439e81130422 0xd9e479849a8423) (w 0x131224ac2c70225 0x16342af84cd055a 0x1bb2268c58b0ad2 0x134e3a48491127e)) (q (w 0x15ae086836308a1 0x3242b583470bcd 0xf042048407019a 0x133426983c50ac2) (w 0x107c2c5858d0ad2 0x11fc39c873b0d22 0x1adc3a2867f0902 0x44c372873d0e6a)))) (q (q (q (w 0x12543a58211095e 0x289c51543478092 0x17ca1e2c2c30572 0xf141a3445588aa) (w 0xf1602484950226 0x120439c841f09a1 0xd1c33f83c5092e 0x44c10884950e96)) (q (w 0x2252024c0490e7a 0x8460e0811383ee 0x163a1a3c18f158d 0xedc34a43c587b2) (w 0x7cc3b4871f04da 0x33c58b43b78e0a 0x1c7c382818b003a 0x2c421dbc3b7163e))) (q (q (w 0xb4c164880f15ee 0x24ec40743d9861e 0x1a5224ac2f5040e 0x125407c84d18296) (w 0xf640ab8a0f05a6 0x1db41db81f30092 0xc3c1288b20876f 0x18ca1ecc2cf0592)) (q (w 0x125639686a316c6 0x1c7c34a8b630c4d 0x1aa2269c3d902ae 0x19ec59887191682) (w 0x163c58f801c8b1f 0xb4c24c80ab0ad2 0x11f41e2801c8bc7 0x178a1e2ca0f0ebe))))))) (q (q (q (q (q (q (w 0x2c043df44d389a6 0x1cca2f1c7b30f76 0x17ce395872f1602 0x17cc0e88b230415) (w 0xc3c2b482230bc6 0x7cc1648153050e 0x62a2f1c49905a6 0x11f400e870516e2)) (q (w 0x134c2f18a510ebe 0x134e02481f3076e 0xc3c167825115d1 0x19ea2f1c2c902a6) (w 0x14ec49445f38ad2 0xb3c256895309ba 0xb240a98287061e 0xf661ec80488bf3))) (q (q (w 0x189638f8b290d29 0x55c50783c5088a 0x7cc2fc83d9078b 0xf6602484d3076e) (w 0xb3c164883b15f5 0xf160a983c48bf3 0x7cc02483d90bf2 0x93c507820e87b3)) (q (w 0x12b40c281ab000e 0xb24055822315b6 0x12418782d3059e 0xf6426983b703e6) (w 0x18ce23189b089a7 0xb2457d8813049e 0xf14269830f059e 0xf1602481f307b2)))) (q (q (q (w 0xf663828b230549 0x6ac1ad802b01ed 0x254c56d869f09e6 0x2dc131855907b2) (w 0x7f417b82f30b3a 0x203c41d881303ee 0xc3c16982cf0592 0x184c344402b83e6)) (q (w 0x944258825704a2 0x148458c8af2816f 0x2de40b80b7101e 0x3e4119814b0c35) (w 0x168428685330a6a 0x283c24484630fe6 0x19ec3bc41ab8c06 0x167c598818f0ad2))) (q (q (w 0x122c23188230266 0xfa44b341338912 0x2c4c352435b902e 0x6ac23e813287b3) (w 0x19ca099c603141e 0x2c7c0d5c69513c6 0x19942ce43e98906 0x83c0a583d88963)) (q (w 0x614174853301f2 0xd6c258855915b6 0xb24407813307d2 0x2dc30182d3059e) (w 0xac0a98157141e 0x1241e283b703e6 0x2de0ab830e8057 0x1b02099c6131705))))) (q (q (q (q (w 0x105a107c88b08fa 0xac3b042e98832 0x1152015c049057e 0x2a221dbc5150bf2) (w 0x2bec45480931266 0x11540ab830d094e 0xb241678515076e 0x1221dbc0490056)) (q (w 0x26c43b040b7816e 0x2c8428e85a108c6 0xedc16482cf0056 0x2c82015c0b70092) (w 0x18cc40940b7849e 0xac05b825f061a 0xedc02482cf0592 0xc8c44a402b8ec2))) (q (q (w 0x59a05bcafb13aa 0x2bf212fc1fd0796 0xdc40b94323902e 0xede0a6869486e3) (w 0x17c41d8c3b10a85 0x2b5423f8ae70a42 0xf160b482c91326 0x1fec143826f0f1d)) (q (w 0x5941368311031e 0xa9c46a820b0ad2 0x107c06781d10b16 0x2af42da865715f6) (w 0x5a416485e31566 0x19f2137c2510446 0x295c59d84690df2 0x124459e8953092a)))) (q (q (q (w 0x167c286853b0af6 0x121c23185ff0b42 0x740f983bd083e 0x11fc52282230902) (w 0xf1412d825104de 0x5a423f801d03e6 0x96e01584810092 0x1c2c3928b910d35)) (q (w 0x120400e825b04df 0x25fa12dc02b08fe 0xf1651086a903fa 0xf6653585f315d1) (w 0x19ec39980f30f21 0x204c2ce84630ad2 0xb4c1e283d903fa 0x741648153061e))) (q (q (w 0xb4c4c983bc87b3 0xf641f4c049077b 0x11fc240801d0092 0x74137825b0056) (w 0x96e015847f0902 0x24c12882c90a0d 0x16741fc84ad10da 0xac02485150b42)) (q (w 0x1edc3da43d984b6 0x15a456d83c10aca 0x6140c7858d1422 0x107c33d8b1704c6) (w 0x2ba406782a71682 0x115622085b515f6 0x15a444488310b1d 0x11540fb81fd0b3a)))))) (q (q (q (q (q (w 0x22ca22ac30f078a 0x59c409835f08c6 0x1c9434d87830f2a 0xc3c00e847f08aa) (w 0xb240a982d30902 0x96c02481f30056 0xef400e425b87b2 0x124015825b0902)) (q (w 0x120400e847f11f2 0x22f212dc02b04b6 0xf663918677020a 0x11560a9883b101d) (w 0xef6024825b077a 0x1d3c3ba89310ee1 0x19d434b87070d7e 0x7cc23f83bd092b))) (q (q (w 0x96c22a802b0902 0x212446543bd8092 0x1dcc34d870b08fe 0x96c2408455077a) (w 0x11b21dec02b0092 0x1df21e2c3c50f8e 0x3e424083c51776 0x93c40982f708c6)) (q (w 0xb4c5c5880f03ee 0x12521e2c2c902a6 0xf14240847f07d2 0x12412d802b03e6) (w 0x15ec53543bd877a 0x217415343c582fa 0xb245c5879503ee 0xfa4424814887d3)))) (q (q (q (w 0x1c2c34d8773019e 0xac23f8481077a 0x198a015c25b0092 0x1a6a12dcadf08d2) (w 0xb3c01543bd9196 0x20a4093402b8092 0x2ce43e343e985ea 0xafc015445581e6)) (q (w 0x1f3c323402b8092 0x30422340498ca2 0x192439c84478842 0x804015873b0d22) (w 0x532236c48108fe 0x2d3c31444958b76 0x3457d81328963 0x125606084948267))) (q (q (w 0x3400580070d89 0x93c12a82b709a7 0x1e1c24a8155061e 0x16dc3c0424f888e) (w 0xac54e824f092b 0x160c199424f8402 0x193c32586510cc2 0x2a7412786550c7e)) (q (w 0x11fc100802b0582 0x16dc354424f8902 0x1a5c31e84210582 0x1204100802b049e) (w 0x19dc45e8722849f 0x1152024c049088e 0x30431d865108d2 0x23243b840498092))))) (q (q (q (q (w 0x12654e80490cea 0x1982199c08914a5 0x30424a44558b6e 0xadc15e833308aa) (w 0xac1608a9d0092 0x11fc12784810402 0x18f412d899c8093 0x80401580490d2e)) (q (w 0x135a024c24f0902 0x124236424f8f52 0x19340608b6a8093 0xcce2908b5a84b7) (w 0x1dba22ac5b70edd 0xbca236c64d085a 0x135e3098495912a 0x804015846d08a9))) (q (q (w 0x1e1c26944558582 0x141e216873289a7 0x1cda2b2c46d090d 0x1252024c04908aa) (w 0x3a22ac81715fa 0x1204360400f8c5e 0x22bc39045839642 0x141e28386468b1f)) (q (w 0x29522ddcb1f0eb9 0x1d9a2f1ca9d08fa 0x19343b7876b117e 0x17ce309882e8be3) (w 0x5ba267c4cf0b19 0x17822fcc0dd01be 0x17fe1d283a9084e 0x184a317c4a90985)))) (q (q (q (w 0x1c44b4633902e 0x1c57f46658c26 0x43c3af467b8016 0x1a7e0a4867f8e3e) (w 0xa32356c96114d5 0x295c39146b1853a 0x199615e86648d9f 0x1c8a36bc8170a21)) (q (w 0x19da336c66d0202 0x131233bc8bd0f9e 0x1be60cf86f58382 0x1df2380c3050091) (w 0x1dea38ec65d0842 0x1084390473f9556 0x108433a47878c8e 0x71c577463b8c76))) (q (q (w 0xe4e0ff8392838f 0x29823e3c2a310fd 0x5a443a47fb823a 0x20660be8a189007) (w 0xf9a41dcad5109d 0x59443243e78946 0x60e0bf81828947 0x60a424c17f1739)) (q (w 0x11a430c418384a6 0x7e444a46198c56 0x167c4908ac0909f 0x217e0c0881f10bb) (w 0x188a332c8170cc9 0x7dc22a4865969e 0x115615b87ef061e 0x5b2415c1971055)))))))) (q (q (q (q (q (q (q (w 0x69456d486b84fe 0x1c8420f872490eb 0x600082708e43 0x7e25a801f065d) (w 0x157a138c5f10ec1 0x167457d84ab0c26 0x2a3c10c432f932a 0x2ba420f87948be3)) (q (w 0x18c2d8487f8d82 0x100c259489788d6 0x96e12d86948807 0x1f0c3be841f0f35) (w 0x22be39087329153 0x199a45bc4690f21 0x2c9c34c46678ada 0x219434748bf966e))) (q (q (w 0x115615e845490cb 0x13a460c1d51129 0x1bc46d48c9832e 0x21c02c815a919f) (w 0x6b444d40598116 0x16f61d185bc91af 0x1d420d6c1ad12d5 0x5aa0edc2f703b6)) (q (w 0x1d4617b82f504fe 0xdb2171c0db05c5 0x78c5b7436d96d2 0xf561ea856091b7) (w 0xf4a01bc0370109 0x7244f248dd812e 0x23e60378b0691cb 0xc9a132c3c904c9)))) (q (q (q (w 0x91c46444f189e2 0x91c0cb82189193 0x246628c89e691fb 0x11ba490c9790ea1) (w 0x57c599446f81fe 0x24c602987ee9253 0x24de05380a90acd 0x2dea18ec3cd0639)) (q (w 0x6fc46043cd8346 0x293a49dc21f0442 0x77c17c493f83d2 0xf562bc83d4929b) (w 0xa0c4a7c3d70acd 0x12a4255853e92af 0x18be31789b292c3 0x157a069c7c701a5))) (q (q (w 0x158a3e3c8a71126 0x272a2b1c3ef07f2 0x2b242a1489383be 0x25e6087844c92cf) (w 0x1f3a2b2c5650ec1 0x129c567497f817e 0x18761c6861c931f 0x12fa4c8c9790d29)) (q (w 0x2d4c27744bf8146 0x165c25d855c89df 0x206c1678afa8977 0x22f24c9c1530592) (w 0x19cc34a83d3012e 0x18841a483df0ec6 0x1d844c88489090e 0xffc2a48463166e))))) (q (q (q (q (w 0x15645ae859c87a7 0x69443a8afb056a 0xac15c80db0586 0x109446e8990917b) (w 0xd0434f84870c42 0x1dbc34a8511021e 0xffc3b087630eca 0xf4c16f854908c6)) (q (w 0x212c20884c287a7 0x1d7a425c4a70952 0x145449943d387a6 0xe3c49c847a91bb) (w 0x269a4a3c947092e 0x25b44bc49918636 0x27e24b6c7cf0172 0x24e44fc49a587de))) (q (q (w 0x12fc40549a78932 0x12ec20b44bf8826 0x12fc2b989a50977 0x12fe2b989a705be) (w 0x1244d2c7f10ed5 0x1ab410c81f30ec2 0xab414d8613100a 0x138424c855f0156)) (q (w 0xb7c25f851109ca 0x15cc2cb88a716a6 0x26bc27744bf87a6 0x269e2b98991128e) (w 0xd4c3af896d0d29 0x165c25f89a70a22 0x118c1e9857316a6 0xf4e015856486a7)))) (q (q (q (w 0xd4a25fc7f70e8d 0x184a1a9c76111e2 0x1bba3fbc27d03aa 0x1fdc17a48f1896e) (w 0x23c454087f785ee 0xfde0d383f692db 0x269e0d480df1135 0x228c029811902d5)) (q (w 0x4640b749ab8fde 0xcf40d384ca935f 0x4640b582f29363 0x23c625b88f10ffa) (w 0xfea4d7c11d135d 0x26aa08cc11d0232 0x1fec005411d934e 0x26ce09b830e8ff7))) (q (q (w 0x20b24dac2231445 0x2d62416c38f070e 0x2d1a4dbc3ef07f2 0x63c38a49bb8446) (w 0x229c16b49bf8f6a 0x27561f783f9130a 0x2e621a9c3530e3d 0x18841a48425018e)) (q (w 0x279624484870292 0x1dbc33986950202 0xffc3b087630ebe 0x1ff24f3c4630a92) (w 0x279c38249e9809e 0x26d64da830a93cf 0x1fdc4b684e90c05 0x88c1d180f906ba)))))) (q (q (q (q (q (w 0x12244f28435006a 0x1c1434a85650616 0x1d843b1875f0ede 0x23c419b854907fe) (w 0xd4c4f388170a22 0x1cdc23183d308c6 0xf5c2ad83e8806b 0xf4e2318564866f)) (q (w 0x10d61258a25101d 0x54c015881b101d 0xd41a989e707a6 0xf4e280859c806b) (w 0x11ec1c3838f0a09 0x90c30945659272 0x7841798a2304fa 0x14040e7496d902e))) (q (q (w 0xfd44ea49e59296 0x2bec2f949d593f2 0x27562b989d48be7 0x75447981fd1445) (w 0xb3401588a71116 0xd4c52289d5086e 0x38221bc0350ae6 0x13bc1f784bb0da2)) (q (w 0xbdc4f0899113f2 0x229c16582d3109e 0x167440b838f12b6 0x15cc1a9843702d2) (w 0x288c0154437806a 0x1ab451c84990f8e 0x256c2cb84e109ca 0x2bea25dc573102e)))) (q (q (q (w 0x283428e8501149e 0x15cc23c84eb0976 0xbda25dc8170a22 0xcbc42786ad1366) (w 0x165c27284bb0596 0x205c288895b09d6 0x15cc21b847911e6 0x1fba01ac353006a)) (q (w 0xcbe4ab88a30da6 0x83a21bc9311145 0xb7225dc241039e 0x137c25d802b039e) (w 0xffc30e84f10a7e 0xe361c7838d136e 0x1bbc48380dd024d 0x269c45e81cf086e))) (q (q (w 0x12ee4db847b071e 0xe3425d8499065d 0x26dc522899108f6 0x223a197c03506a6) (w 0x29740f4838d8056 0xcbc4d587ef086e 0xcbe01a83530502 0x17e444d819d11ad)) (q (w 0x14240e781e5041e 0x11ec1c78387105a 0xffc5228565128e 0x79601a8b45136e) (w 0xebc0ce89e505b9 0x26ac3f780df1136 0xd4c0f28479131e 0x105a0cec035065e))))) (q (q (q (q (w 0xafc24c84c10886 0xcdc06e895712d6 0xa044fc899107d2 0x1b8422a432f936e) (w 0xd4c140819d065e 0x37c332432f806a 0x79408e89ab056e 0xbcc1978b4503c2)) (q (w 0xd40ce83530502 0x269c21b816e81bf 0x15cc5ac83d7118a 0x12645a28b1a823b) (w 0x37c1a988c5023a 0x2e41744035806a 0x86a06fc2a70b16 0xaa41118061030a))) (q (q (w 0x5aa08ec30b029a 0x37615a8a5d01ba 0x67651d8a4f0a1d 0x1a320f2c6cb1315) (w 0x229a069c5f701a6 0x17d434a421b8aea 0x6ba174c75d0e0a 0xb2c50f432f804e)) (q (w 0x276c10e433785a2 0x1f3c59c43538432 0x24ac3bc43af8292 0x25a222ac707086f) (w 0x205c46044798596 0x11e616884790596 0x12ee0f085d50a15 0x1782277c57d11d1)))) (q (q (q (w 0x26b2278c4270856 0x16c0ad450f8a42 0xe0c29a4087810e 0x52a1c1c3a50912) (w 0x2ec2d8456581fe 0xf8404d85d88aeb 0x21e043808a87c3 0x22e47f81fd1161)) (q (w 0x5222eac2531359 0x24605d80ed0122 0x4e407b87c90109 0xb244d641398276) (w 0x4ec04245f5859e 0x4ee15c89ac810b 0x2ab420f82cd0f89 0x68c30345f78f3a))) (q (q (w 0x1876150893a8bf3 0x5b2332c6e70e75 0x76a365c5cd00f2 0x69426546d3809a) (w 0x20b643082dc8ddf 0x120a458c0490e79 0x16fc20648bd8246 0x25cc4b445bf8556)) (q (w 0x23161e484509183 0xdca46bc1b30d51 0x1c4f74373870e 0x24ae54f89078016) (w 0x24c616a82cd1129 0x260a4a3ca4f12d1 0x9b439745398a72 0x2a64272899a92e7))))))) (q (q (q (q (q (q (w 0xbb24c5cb53103e 0xaaa0f7c1f503de 0x266c2a341f584da 0x237c4b884908a8f) (w 0x1ba24b8c4e7106e 0x2a6c313824110b2 0x1cdc59085210306 0x23a42bf897109de)) (q (w 0x147c30f812a931f 0x2bec006800b000e 0x263c436808b11fe 0x13bc4b884ad0afe) (w 0x2404515408b91d2 0x165c2908aa10afe 0xc2a095c5450a7e 0x241425a84f90406))) (q (q (w 0x20bc4d6848f143e 0x184c32b8a2b0f42 0x148428a853b15f6 0x139c26689610a1a) (w 0xc2c51542038256 0x150c111812b09ce 0x80e09588150406 0x13be00286d114bd)) (q (w 0x6cc06980610299 0x6bc2408689043e 0x27e424c856309de 0x262c28885150a76) (w 0x13944b088c30dee 0xb340be812b09ce 0x80c2bf82bb0536 0x5dc02c862289df)))) (q (q (q (w 0x2b40308067164e 0x7cc094814d0292 0x34c072851107de 0x11fc46189670366) (w 0x139c0d781c70902 0xa7c14d82cd02fa 0xc9c29d82030576 0x258409584e50a3e)) (q (w 0x219202cc4ef0a2a 0x17c0a48021164e 0x34c28881f302b6 0x11fc46183530366) (w 0xb3409584e512c2 0x5f427781eb0576 0x14ec02c80030406 0x12040e7851f0a2a))) (q (q (w 0x86045812b0406 0x21b42be88d31305 0x1c8a02cc3b516a6 0x8202fc677075e) (w 0xe1447b402180b2 0x261c59040598a0a 0x2c92056c2c50576 0x82a072ca8b0306)) (q (w 0xdec1f3822b0312 0x4a60e8892709fa 0x90442486150ce5 0x154413481290dd2) (w 0x14a40728769091e 0x2892072c1ed0d76 0x16442a341298482 0x21643138253030e))))) (q (q (q (q (w 0x1ba429085a10eca 0x1db4072871f0252 0x15a42be85730936 0xaec5908767015a) (w 0x840458737058a 0x101420b875c815b 0x12cc15383290172 0x15a41e08597099a)) (q (w 0x1d9c13685510aaa 0x8404580ad0e0a 0xe8c443830a81cb 0x207c27287610912) (w 0x8439b876508c6 0x16644a284888257 0x1434460415b88c6 0x15fc072871f0b42))) (q (q (w 0x626010876d015a 0x160c3b084e702b5 0x105a0adc57f0252 0x2c8c42283291596) (w 0x1d9c3ae815b0dd2 0x153c1e080e50e3e 0x2b4382808b0ad2 0x56e0c480210eda)) (q (w 0x6ce50586fd0ec1 0x56c1e4875f103e 0x1db42b4854f0eca 0x6242cc84630042) (w 0x26d4472859c82b7 0x133425a8b230dd2 0x39438f815b0b2e 0x2b439b87670eda)))) (q (q (q (w 0x2d5a072c0210116 0x2b42b987c7130e 0x123c072415b8042 0x13d424c815b0eda) (w 0x39604580210ece 0x15c43c812b06e5 0x1da443885150a0a 0xc9a095c02101ca)) (q (w 0x1d9423183870366 0x1414095857d0b42 0x8407287690a2a 0x3943b4851506ce) (w 0x2252045c08b0042 0x2ad426240e583b2 0x87a095cadb16f2 0x1f54455415b9436))) (q (q (w 0x6ce08089808313 0x1b020e3c3b90a85 0x8644ef84bd122e 0x2ae20e8c1e116fe) (w 0x1d720f6c8110cd2 0xa8416c420380ea 0x6ec10f420b8b26 0x9a60bd802b16da)) (q (w 0x54423a89d71021 0x1cc40880b1003a 0x9a403b848300de 0x137c2a242698056) (w 0x224430801c853f 0x7442d86c10d2e 0x167a1b3c0b904d2 0x3dc430820b0272)))))) (q (q (q (q (q (w 0x2cc1b381ed0066 0x1ddc25b885b0d82 0x741348151143a 0x267c07440b38056) (w 0x2cc00e80250cd2 0x20447780f681d3 0x54409f813d08c6 0x20607480b30ee6)) (q (w 0x48433480750905 0x2042074c0b3003a 0x204058820314c6 0x20600e80b301d2) (w 0x7543d28a651219 0x75411e8a228167 0x3de014833e81d3 0x29aa09cc47f0ee1))) (q (q (w 0x125c2bb817d0a52 0x29aa09ec01d13ba 0x125c46f413f8ae6 0x7b60bc8529027e) (w 0x193c38389810d2d 0x201417b82d301f2 0x7b4360801d0ae6 0x1fc439c4203827a)) (q (w 0x1fda101c6eb0406 0x7b436082030166 0x2ce00e8777027a 0x203c34b80d30299) (w 0x1b040cd815b00c2 0x743bb80e9078a 0x98c42b8688827b 0x74383864f10a6)))) (q (q (q (w 0x2cc09e86970056 0x66c10f413d8a52 0x75403b8081041e 0x8ec4da8629078a) (w 0x1ddc015830b0446 0x4f439c8529003a 0x80e2dc82a883db 0x14ba0f6c1ed0eb9)) (q (w 0x1ce43c08773153a 0x2ce0f680b3027a 0x29244a580710d81 0x11741ed413d892e) (w 0xbd42b388550152 0x1fc437541ed84fa 0x7409e80b28417 0x66c37a89de8167))) (q (q (w 0x25b44da8738827b 0x2c02107c01d03c2 0x9a653587810ad2 0x83c1348179027d) (w 0x2cc3bc852902f2 0x83e0ea89b4827f 0x4fc36080e90e72 0x86209fc01d03da)) (q (w 0x2652134c21d065e 0x12640f082f3152a 0x7844e9432f803a 0xcbc360433f803a) (w 0x12640f0833f1476 0x4fe00e80b3027e 0x1c3a197c5ff0911 0x218219fc80f02ae))))) (q (q (q (q (w 0x1b040a4836781f2 0x34c187870f04aa 0x741058739067e 0x554304867484ab) (w 0x7419f80d304aa 0x1baa12ac20b0e72 0x29044a3433f8962 0xdcc059843686e7)) (q (w 0x34c16982c9101e 0x18a41e88233067e 0x1ce4375870704aa 0x82e5c0801d0416) (w 0x7dc0fe88f3128d 0x82e10586968467 0x26d212ac2c9170d 0x4fc3bf433f83c2))) (q (q (w 0x11a409c43738416 0x1fe431480810cea 0x10643b9875d090e 0xe162348b808273) (w 0xc2c0f8823903cd 0x1afc3ba812f060e 0xf1c2ef412f85be 0x1884244844d0752)) (q (w 0xfdc3bc41e788d2 0x52c5be8043020e 0x1afc09188110d2e 0x1dca091c0f90e9e) (w 0x724091877103ce 0xbd417980f900a6 0x18a415282a904c6 0x8ec3bd81710b5a)))) (q (q (q (w 0x7c418082230472 0x1dd4183830b067e 0x4bc33a874f0d7e 0x1c1c105873906e6) (w 0x69c2e64123803a 0x79e0ab8a1c825f 0x34c17981d5101d 0x7415282a904c6)) (q (w 0x48e091820b0e0e 0xc3c40d87df10c5 0x18a41c28bac86e7 0x19d43b9837302ae) (w 0x1a5c0a480d3171e 0x3e400e820b0a52 0x954429864e86e7 0x75417a82630e0e))) (q (q (w 0x74105837305ee 0xb4444a42558d2e 0x754535829d0ba6 0x75416a86c0853b) (w 0xb9c00e820b12d2 0x1fda173c52909ea 0xb5407383db08b2 0x15cc24c855d064a)) (q (w 0x4e417380b30d56 0x13d410585290eee 0xe9424440b3803a 0x5c42d985df08d6) (w 0x8d421284290602 0xc2c29783070472 0x1d3c35f87750f02 0x121a09cc2550e72))))))))) (q (q (q (q (q (q (q (q (w 0x10ac24542e7865e 0x16cc173846b0752 0xc1c11c82350602 0x4e4059864f0616) (w 0x1ce43a786bf0eea 0x34c15340b384aa 0x8e411a83030526 0x19d4040830b060e)) (q (w 0x1c1c35f87750166 0x95439c801d05be 0x2044ba86288103 0x2063b982550e72) (w 0x5ec0be85c704c1 0x27844b4804d1022 0x181c12a8529138a 0x61400e81e10432))) (q (q (w 0x82c040877b0246 0x1672026c20b027e 0x78443840819176 0x1dcc1c585868167) (w 0x1ce4091c24b086a 0x74026877d0616 0x134091877c8273 0xe5c2a24123803a)) (q (w 0x854511413f893a 0x150c28f83750742 0x4fc26184dd0a72 0x2cc3bb847f173e) (w 0x1343be8585109a 0x4fe09c8223003a 0x87c263834f01ed 0x3de26f819b053e)))) (q (q (q (w 0x2ee209fc13f0eb9 0x26d40e484f90a1a 0x1ce409f8779091e 0x1ddc09c82230246) (w 0x1df4059877b0efe 0x1502091c01d009a 0x13e428686f70216 0x7451181c903aa)) (q (w 0x123c480804d0efa 0x5a439c877b0ef2 0x10f2085c04d0efa 0x23a4166835107ea) (w 0x130c5c986c10afe 0x42c27184db0252 0x1dfc05981230f02 0x2ce026877d003a))) (q (q (w 0x7440f085150101 0x7405984910936 0x25a2059c04d0efa 0x124428a801d0102) (w 0x2372085c04d0efa 0x240c4c1818704ba 0x16841fc87390eee 0x1343be85150b3a)) (q (w 0x28a43e489708247 0x201c0bd85150b42 0x1ddc248849b09be 0x1343be80b30246) (w 0x124400e810b03ba 0x42c0b4822e8217 0x1343be84910a2a 0x200c4078a9c8217))))) (q (q (q (q (w 0x18a442c873902d2 0x1bac00e848b0772 0x1d743b983a30166 0xb6a09cc04d0efa) (w 0x203c4a381c507ba 0x4fe40181690a8a 0x1bac4a983d108a9 0x12e412b810b0166)) (q (w 0x1343be85450446 0x744185873883a3 0x1df42a282230eba 0x1a5a0e8c139009a) (w 0x14443b98675127a 0x217c2c087710b3e 0x1afc3ba85210d82 0x1bac3bf87770e9e))) (q (q (w 0x4e405987391206 0x1df40e884dd09be 0x145409f420b809a 0x1343be801d0a86) (w 0x167209fc1390166 0x16243c042558b02 0x14ec12a86c084af 0x137c105813f04a2)) (q (w 0x82e026877d03a2 0x4fc29d888104ad 0x1df40e884db099a 0x147c481413f809a) (w 0x82c193813f0e72 0x1343be877709ba 0x1dea09fc1d10272 0x21c2105c77f068e)))) (q (q (q (w 0x63c10580931376 0x744266813f0ef2 0x1343be87070272 0x2ce08580b30dd6) (w 0xb3c3b98a9d0b6d 0x1df40b487810d82 0xac42b410b809a 0x1df40b4801d0252)) (q (w 0x39c53d4139809a 0x4fe17a859f0ac2 0x42c13e81d18af6 0x42e00e80b30272) (w 0x9f43fb8a7b0ac1 0x1d7209cc0e702f6 0x77c408819900f6 0x4e43608b7f1446))) (q (q (w 0x82e3bb859f01ce 0x1ddc28f8ba3064d 0x2ee42bd8b7f0af2 0x82c2bd86c116fe) (w 0x1df400e80b30eee 0x61c18c420b809a 0x1512128c7771206 0xc2c3148223030e)) (q (w 0x95619384e910b2 0x1ddc2bc82510a3e 0x1ce4059804d0efa 0x95e10586eb0216) (w 0x167c1c7877704a9 0x228212ac6eb0b3a 0xe8c11182a5053e 0x158413184890616)))))) (q (q (q (q (q (w 0x118c12a83ef0ee6 0x1df405986eb0b3e 0x42c39c8707009a 0x95610586c104ae) (w 0x5ec13e81230d11 0x42c00e80b304aa 0x94437541238416 0x14844c381290af2)) (q (w 0x2cc026877d0246 0x760858739003a 0xfbc22c80a907b5 0xbcc0f08498809b) (w 0xf7c02185d88167 0x18844bb88b3012e 0x3fc0a4814b002e 0x25e24484870692))) (q (q (w 0x42e20d841d0bc1 0x44a091c6e70e11 0x219a105c30f037e 0x6d400981f1052e) (w 0x3bc185809101da 0x7342034013829a 0x15a43568a228123 0x142c3dd848f0aa2)) (q (w 0x98c3e0849b00aa 0x278417987ef0bfa 0x68c49081a50f6a 0x3b6247854e80ab) (w 0x2252077c4230b15 0x1540f081d514f2 0x1b4a02ac1970f52 0x77c3d482211476)))) (q (q (q (w 0x1ec3b541b580aa 0x1ea413a80551276 0x6d60da827f0bfa 0x73615c82c3049d) (w 0xad2128cb0d0ba5 0xc1a02ac055036a 0x52401f80138026 0x1b543ab86a5029a)) (q (w 0x3720dac7470f4e 0x1843be821703be 0x1a940da814d0846 0x15415782b10172) (w 0x19743e182bd037e 0x98210bc1cd049e 0x1be027822100de 0x6d212ac1df149d))) (q (q (w 0x293c06e877d0846 0x1f0c10b82b704aa 0x15415782b10172 0x93a0e6c1cd0cba) (w 0x7360e682bb058a 0xabc0e681d505e5 0x41434c405580aa 0x1a420e6c6ed0816)) (q (w 0x9b417742178616 0x95e12389de84ab 0x97611e81d516a9 0xc4c18b84f70ea9) (w 0xa7e240877e852f 0xbec2d642af819e 0xa9c0a38b7d05d6 0x78c28542b18946))))) (q (q (q (q (w 0x70440342e786de 0x6e430342eb8126 0xb8a0dcc1e1043a 0x29c58e42e381ae) (w 0x21609b8084814f 0xdd2180c2410c25 0x211c3cb43138dc6 0x207c2888126862f)) (q (w 0x1ce218cc95f12a2 0xd1e3a4832f8cca 0xd263c78a090f15 0xd221b7c71d0f35) (w 0x1d821a4c5530792 0x120407143738c06 0xc7e163831e870b 0x162427c856d02c5))) (q (q (w 0x52405e80bb045a 0x1e6c3cc83170f96 0x1a6c3c9879d0ca6 0x7cc38087530f3e) (w 0x143424880f915b6 0xb041178a271032 0x9740158179055a 0x184a0b1c2811006)) (q (w 0x58c13a8817057a 0x8b6060877282c7 0xaf415b825d0929 0x1e543808ad284bb) (w 0x532156c2bd056e 0x18420b822d845a 0x226c0d683910982 0x110c01d80a9126e)))) (q (q (q (w 0xfa457681590da2 0x15e4370899108f6 0xd6c2ce8a290b42 0x194c0fb81f91052) (w 0xbd4105869b057e 0xab417982bd056e 0xb040b1881704ba 0x205c12e81f30e02)) (q (w 0x120401a416382c6 0x2a744c641ad88fa 0x73c44482bf035a 0x22d212ec59d0b42) (w 0xab636f855d08a6 0x93c0078a7d0c81 0x287c1258249057e 0x926373878c801f))) (q (q (w 0xaf425582b7001d 0x1f9c31e400f84ba 0x122c21685070bc6 0x148403c8603049f) (w 0x8f40fc821d00c2 0xd74288891486b7 0xe6c1cf843f153a 0x5641ad807d0902)) (q (w 0x148427684ab0072 0x206c11e81f9043a 0xd2c1f5846e8073 0x12842c587e70296) (w 0x121c1be8695052e 0x1c7c127846d0b1a 0x874030803900ee 0x14740fc82bf0346))))))) (q (q (q (q (q (q (w 0x3c11e8a8d16ba 0x58c12e850d057a 0x1e442238780801f 0x1aa43b7847f0902) (w 0x3e00782bf0cc2 0x3a01cc0c10f9d 0x273c328400f8582 0x11fc2408adf0ee2)) (q (w 0x8740fc8ad6849f 0x2d2c1c5425d82b6 0xa5e3cf87cb0b1a 0x1f9c3c1847d0459) (w 0x6940ad80610d36 0x1e6c15f8653052e 0x3c392817f02fa 0x972116c2c102c6))) (q (q (w 0x97611e817f02fa 0x8b411e817f0665 0xafe3f38724852f 0x1e0c12e806102c6) (w 0x3c160822d052e 0x1dca116c00f0d36 0x2743c1425d8902 0xaf415b8794852f)) (q (w 0x972007c00f045a 0x8b63e787610182 0x225212ec1bd14b1 0x17c215bc1bb10c2) (w 0x1ab215eca1f032e 0x8b43c142c18ae6 0x1d84329847f0d36 0x7cc01587010e4a)))) (q (q (q (w 0x226a007c163001e 0x1cea0b1c02f005a 0x1d0c39c874904ca 0x5f44b443338e8a) (w 0xd6e27385448697 0x22a1aec4ab109d 0x6b4156408b82d2 0xe1e40b8982855b)) (q (w 0x7321c8c31507c1 0x91c07b41cd87fe 0xc7618a831c81ef 0xa720bfc17f0631) (w 0x1ec0cc429d83c2 0x63e0c78b148333 0x1682092c1251299 0x88c5c4431986ba))) (q (q (w 0xb240a9820a872f 0x1eb401a859a8417 0x135a01ac4ad0956 0x2b4400543af902e) (w 0xc5c25a40b7816e 0x210a1dac7970f3a 0x18921a4c5530692 0x6e21e2c47d0902)) (q (w 0x27421e3ca7110de 0x2b3428443d189be 0x7642e882410a86 0xf5419343dd8a32) (w 0x2b24027851f0ffa 0x66c2a08335067a 0xf5626f82471072 0x1642a182110a7d))))) (q (q (q (q (w 0x16648983890a2e 0x24ea108c8530ca5 0x36420b8029005e 0x846108869a8713) (w 0x27a20a9c1531035 0xf7e0cd89d10382 0x184c26f83fd0989 0x105a1f0caf30a3e)) (q (w 0xc9c2ad83350c5e 0xf9e42581ad0b3e 0xfe632688690edd 0x1f84208855d0ad2) (w 0x212c24083e70636 0xc6e142828101c2 0xc6c49683e1064d 0xc6e4258939035a))) (q (q (w 0x184c4f880e905ad 0xf86140884b11be 0xc6c1f0841111d5 0x16840fe8a248637) (w 0x212c309802b035a 0xc6c01583df0636 0x1a2a18dc4810ec2 0x1c142658185017e)) (q (w 0xcf432682810902 0x120418d89b10056 0xf7c152868c87bf 0xc6c19e84cb030a) (w 0x168218dc2630502 0x6f433d833d95f2 0x159c20884c30996 0xc6e42581ad0636)))) (q (q (q (w 0x1dba1efc67f0d29 0x104426184cd0b12 0x157c2b4882f0902 0x2a9c2cf43e18ace) (w 0xff61f0831b035a 0x149456d82b307cd 0x15cc2d081790a42 0x1c430942b3835a)) (q (w 0xf8442589390566 0x1c2a038c3fd0aba 0x184a108c3f90422 0x131419381c512c6) (w 0x212c49c81ad1286 0x24b432142b387c2 0x66c0158210886b 0x184c4b183e68423))) (q (q (w 0x15cc15984350422 0x212c49c81ad0902 0x28c2ae856904c6 0xc6c1fe807113da) (w 0x25fc392407187c2 0x1a6c3c1870b0ca6 0x8460ec82688147 0xa142b342b3816e)) (q (w 0x5141e2428587ae 0x94c0f9815f141e 0x6b4240824103f6 0x90401580b5001e) (w 0x169c0eb822082bf 0x14004807c83af 0x2d404f894e83f7 0x2d6548802a813f)))))) (q (q (q (q (q (w 0x12043b788690c9a 0x15cc2408b210ec2 0xc6e0d68af3050e 0x14840af88ed1075) (w 0x1c449c81ad02f2 0x71441d415f92ae 0x61c50a43d78a82 0x3c16e43e1864e)) (q (w 0x283c49483c487cf 0xac00781ad0902 0xf5c28f83e707c2 0xaf401581f3013e) (w 0x152401a80711272 0xc6c0af847d0902 0xf9c17182b4813f 0xf1633d86130016))) (q (q (w 0xd41ff809f037e 0x57c240847d0a92 0x13ac309409f8636 0x27c417857303ca) (w 0x24e40d6831b02be 0x120423e8549006a 0x167a04fc1ad10ee 0x2694458415f835a)) (q (w 0x3c0df82bd03e6 0x12042a4803502f2 0x1d7a0f2c09f08fa 0x120423e86950fce) (w 0xaf624080610e3e 0x3c15e821d0719 0xf142d081fd06ba 0xd40f281ad0d56)))) (q (q (q (w 0xffc240847d0a92 0x1d9c580876e83cb 0x1c42b484810ed6 0x7941438573057b) (w 0x11a404b409f813e 0x79615e8286812f 0x1e0c392822d0ca5 0x2a4c3b5422d8d36)) (q (w 0x18444881f31162 0x133a15ec00f0fce 0x1d7c15e872f0a0e 0x1dbc11687670d2a) (w 0x143428e80b70586 0x120423e805911ee 0x1c40d681e512ca 0x152401a809f00b2))) (q (q (w 0x6b4355848108fa 0x7960d686aa813f 0x70c018806109a1 0x20a407c81730376) (w 0x27c142848105ea 0x57c2ad84110826 0x61c1a783be82bf 0x8b62a085450a3e)) (q (w 0xd4015838913d1 0x27c240847d0a92 0x79403882710ace 0xd449c822d0902) (w 0x8b6240847d0a92 0x794038848104e1 0x1a3406f86a884e3 0xbdc50780f90296))))) (q (q (q (q (w 0x1642a281e9030e 0x36454281f304e2 0x11f42a480351272 0x15a42b382630902) (w 0x15740f2809f115a 0x12041fd822d082e 0x38202cc09f050a 0x16400185cb0056)) (q (w 0x6ec0e2822d082e 0x22b40bc8285037e 0x1cda02cc09f02be 0x162c3b740d98616) (w 0x12040f285690832 0x16602c840f0aba 0x190206fc28105b5 0x15a43ca8ae910d2))) (q (q (w 0xac06f855f067a 0x16840fe826881bf 0x135c19e81d50502 0x27c0f2805901be) (w 0x12042a48071006a 0x167a01ac1ad08fa 0xd40d680598ab2 0xd457d81ad067a)) (q (w 0x27e24b82b280e3 0x3d419a80f1082d 0x15e424c832705b6 0x1aac28e85250aae) (w 0x3c40985a10b3e 0xd457d84a7035a 0x18405c83b681bf 0x10c410e84c1082e)))) (q (q (q (w 0x14941ae8a8d0aae 0x129c24085a10b3e 0xd457d84990056 0x2bec0d689d9035a) (w 0x276404f40e1806a 0x11f4240802b01c2 0x27e01a8afb035a 0x1932070c95f0931)) (q (w 0x1d7c382871f12fe 0x10b448a40f18d2a 0x3c624080f081eb 0x1c623e8071013e) (w 0x27e0d686ab111d 0x6b45ae8ae11039 0x186a06dc0db0056 0x3820afc6a50476))) (q (q (w 0x37c038809f01b6 0x1c601a81ad15f6 0x168204fc2451501 0xd40d682190a02) (w 0x1c40dd8071048a 0x1514280835281b7 0x10bc10d40df8a86 0x38427588d881c3)) (q (w 0x129c0d6857311da 0x1cba0f2c071006a 0xac438241e990a2 0x18c3a687630d76) (w 0x86e34f87e7002e 0xbf410d88510f19 0x18d20f4c73703d2 0x7a431c86311602)))))))) (q (q (q (q (q (q (w 0x14041798737060e 0x16842ac8569092e 0x11f424081e50b3e 0xd403881b1035a) (w 0x20aa0d8c0db011e 0x11b424541e9837e 0xdcc24081e50437 0x6c416187610902)) (q (w 0x6c606d80710902 0x91c47e85010411 0x10643f684168413 0x1e0a116c1ad0916) (w 0xa4116869b057e 0x140c03e8061150a 0x864027821f03c2 0x91c12e847d0902))) (q (q (w 0x36c01a80710362 0x91c10480df0746 0xd424b80710362 0x36e0d685fa8053) (w 0x1c543e680bf0369 0x1cdc34a87f10cba 0xac0f9848103ca 0x269206fc0db0052)) (q (w 0x1e6a0d8c8b10902 0x36c0d841b58fe2 0xa601481f301be 0x67c0d680590569) (w 0x1c401a80290932 0x36e0e284c880b3 0x1c40cf8059082a 0x16601a80290932)))) (q (q (q (w 0x2d402c847d01e1 0x1a5205ac02900e2 0x2c3c03087fd0ffe 0x6fc0e2893b009e) (w 0x66c05a84a70902 0xd4014849900e2 0x12043f88736816b 0x120405a81f30ed6)) (q (w 0x61c070821a816b 0x189c12c85450746 0x1c1432680bf169e 0xac0f986950ec2) (w 0x16405a84df07aa 0x129c24080290932 0x2e32014c071006a 0xd60bc84991576))) (q (q (w 0xa601482cf00e1 0x15a42b983f90ec1 0xa40d684810b3e 0xa40d6891e8053) (w 0xa8407383e88053 0x91c180405984fa 0x2d6365822080e3 0x37e282835d0a15)) (q (w 0x126c2aa82631039 0x1a82070c549091a 0x72073c711019e 0xaa00ac015001e) (w 0x91c1ad40f184d2 0x1a545088704835b 0x1be0f1806e8363 0x1d2a0f2c30b0e89))))) (q (q (q (q (w 0xc2c3a387431602 0xbdc05382f28413 0x8b6593866c8437 0x1c1211dc573114d) (w 0x9760a48259819e 0x1c22138c87713f5 0x8ec2f942858512 0xac61238b9a8513)) (q (w 0x1ed206dc19f01b5 0x1f043c687bb04ca 0x246c2a9419f8efa 0x12ca159c3c9106a) (w 0xc1c3a5401f803e 0x3c3a582ff001e 0x5215ec6850e66 0xaf438c88cb031a))) (q (q (w 0x3fe342873301fe 0x6361bc837f09ed 0xaf614180a11039 0x1c4a15fc4771245) (w 0x107c245430194ce 0xcd61de870a8637 0x25ea19ec2b91455 0x2474489434f8ffa)) (q (w 0xb4430943538a2a 0xd6e2b9813f13a6 0xc9a1bcc47f0e75 0x19221acc9c706b2) (w 0x223408982b9088e 0x7cc0d185cd043e 0x22c4348873d0e76 0x1d4007874108fe)))) (q (q (q (w 0xdfe00786b90e72 0x1a421c4c00f1161 0x44a1c6c00f021e 0x22ac32482c30572) (w 0x1ec10f800f0e82 0x3c35c81a30b9a 0xde21dbc00f0d22 0x1c6c1db800f071a)) (q (w 0xe240f94379801e 0x17e21bcc3790713 0xde435c838900f6 0x20d21c6c00f0e72) (w 0x13e404c850d11ea 0x1d0c08383630002 0x1d24248854b126a 0x1ce435b87350546))) (q (q (w 0x1cec3a282df0022 0x4614a8569001e 0xfcc02c83211251 0x28bc49d83db07de) (w 0x98c008805996b2 0x72403d800f0e82 0x15a40d185cd03aa 0x3c14080588023)) (q (w 0x68c2e681d500f6 0x124449a833280b3 0x1d042b4801100b2 0x3b43a14011801e) (w 0x1d143a48491126a 0x187402c40ed801e 0x3b202cc1a300f6 0x1643a483c90022)))))) (q (q (q (q (q (w 0x3c39c87410e76 0xde41c6838908fe 0x3c39c86b906fe 0x70c13a82dc8023) (w 0x3c01882b50066 0x1e6c454848a8063 0x1dfc455865e80b3 0x2bd43ba40ed8d4e)) (q (w 0x129424f87850f56 0x9d620f84068387 0x1a8434c82650d45 0xd7c07c88c485bb) (w 0x2baa199c50b05ee 0x111c316435f8916 0x18a4315861b0c2e 0xf9a1bcc02b0702))) (q (q (w 0xcec06d888f127e 0xdfe0158003001e 0xc00283790021 0x240410f437988fe) (w 0x205c3d143818346 0xde403d83808713 0xde600180050022 0x12a415a81c515f9)) (q (w 0xe8428187ee871b 0x6d20b1c16300ea 0x58c1d183b90916 0xac5c18a9d0932) (w 0xc00280110502 0x58e0f9837908fe 0xe8c1dc87f100b1 0xde400180050022)))) (q (q (q (w 0xfac333405983e6 0x1f043ab86d503e2 0x1fc4183830b0b16 0x122c243837d0b1a) (w 0xef622386a8876f 0xedc3c083bf8f22 0x11fc00180050022 0x1984297865c876f)) (q (w 0x1400881b5076e 0x1e5a0daca9d0006 0x6d43dc87b50a5e 0xc0028011153a) (w 0x198437886a8836b 0xede3c087c50f22 0x6d60b181b503e5 0xcac1be84650259))) (q (q (w 0x194c376848b090e 0x1964325865f153a 0x1fc328864f0caa 0x1fe294847f06f2) (w 0x140088a9d1171 0xef43cf412d8006 0x1fc09687810f22 0x58c23f8059036a)) (q (w 0x36c54340598056 0x16419d89490772 0x9243be407f86f2 0x22417b40db8f82) (w 0x265c5278006825b 0x28d43f880db026a 0xe841bf8503153a 0xc425480b900fe))))) (q (q (q (w 0xcec4a48377126a 0x440f980590352 0x1d423f8003000a 0xc2c008403186f2) (w 0x87c1118003000a 0xde403a80310346 0xcca02cc2c70063 0x1f043be878d03ba)) (q (w 0x126c13187f1033e 0xe8203fc1f30502 0xc841ba80870046 0xee40c188831282) (w 0x3c140849b00fe 0x11fc00180050022 0x1c1bc805900ea 0x8e01882c50576))) (q (q (w 0x1fe1298af9038d 0x19743be88ab0d49 0xbd407c830b0462 0x16400180050022) (w 0x1c011837900fe 0xc40f982c50576 0xa040bf84908047 0x13842c88b1b11f6)) (w 0x140118949126a 0x11c0310006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1581239),(8,7896138809285666750528),(9,2028458857761755522833502437556234),(10,14362820694),(14,14362787926),(15,257522661701004388670296916040),(16,1121528812863611072),(17,68916667856845350131581063),(20,1990871),(21,1425561),(24,9150548944692199219335),(26,70730536107033769406750889),(27,62871558931738411075223692),(28,409875398806200345),(36,100611824025647),(37,111611974123661),(38,121510397894811),(39,96768768655499),(42,1080966727188471920),(46,79171280183343),(47,981886983817388054),(54,163421989087055435124835434502),(55,594282250333222840224126910603),(56,8892357563211104788655),(64,129754922918058),(66,66800826086393288456257672),(68,10402127894),(69,16712081624),(70,13758734493),(71,1761310),(72,16617195864489124568339110882378334214),(73,132506923434160),(75,247617327665806401165731291165),(78,1794144),(79,96218610016391),(81,981886985563209824),(83,981883135527706767),(85,1099011914909302966),(86,1121528812863488183),(87,8120934488),(89,1035952721415782575),(90,7637758287067730985106),(91,8670951612624034693288),(105,117659959230487),(108,13825998896),(110,64986515114354248252702858),(111,1058470170803470504),(112,8375646064413279936594),(114,8670996634326321684648),(115,1035927976699158551),(116,106115422871725),(118,1089988767769313306),(119,66528238821401),(120,8486322025807008301209),(121,3579082731498989117471),(122,120954400022553),(123,72846304045474638944657577),(125,1058459724436316316),(126,1012654900665982928595003260938),(127,1116994972639232031),(129,73450914551752541345202310),(130,8043744286519219970071),(131,517972787932512298),(133,123314123386405015691821122),(136,122407096840672632358789126),(137,1026919682966642856),(140,927844338112880774),(142,6457126073472815194134),(145,65893172301802461796417558),(146,986391134678147211),(148,132503701938349),(149,614090803558139187331616596134),(150,102815745957910),(151,1040445325121503367),(153,73450656238788712510881960),(156,604188189827517873662635450543),(157,8929048384976507314290),(158,1040455770481967273),(159,1099011914104004786),(169,869290946961055897),(173,8412584591307429953678),(174,102808028438550),(175,1080943079768596510),(176,10847144907794660253702),(179,129206173704365),(180,16712081601),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(195,1085492868750647441),(196,842270992691879961),(197,737310),(198,58830449418317),(199,463918594066341913),(201,136905507037357),(202,1468229558448218118),(204,932341891634372743),(206,68915671624572380950904982),(207,599235523197413105073153507378),(208,941366133386502310),(213,113260167389198),(214,1121528812326477993),(215,1035927981128999046),(216,927841584702742610),(217,409857804741091353),(220,1058448728514699406),(225,133055538446437),(227,1085497266461343889),(229,132503634829481),(230,8043600134497370824774),(231,1933493),(232,1094492369746043058),(233,1085434037160050753),(235,8633913992245639692430),(237,8412557571358463312011),(242,128655746220080),(243,106114617385105),(244,1058448729051619497),(245,1053944578930204810),(246,1094498968627798197),(247,59927343505434),(249,1425454),(250,517946396431925270),(253,113259563843727),(257,30239858278415),(258,113261979836536),(259,136355684122803),(260,9150666050927229567024),(261,1026926829389455513),(262,927841584635174926),(263,102816082665537),(264,71032878224385271357874344),(267,12885295134),(269,981887534513750159),(275,842259452384034912),(276,1794078),(278,981886983817388059),(279,16644980972),(281,1121499123767713965),(283,4362412049),(285,136905506881705),(295,113809654759438),(296,1117025764602888364),(298,517946396431958042),(299,1085494515534741673),(300,927841584635174935),(301,927843788289933399),(302,927841584635174938),(303,129207314555053),(306,4243233078744281964594),(308,8486322025807343861928),(309,1094498968963309715),(311,981886985562751063),(312,8117085356422968336439),(313,18943527341843943880276972752645275665),(314,544988887064920134),(322,8043618185727237677083),(323,9003105606937009897652),(324,9187573048775630291116),(325,1089971177462849682),(326,1089973376486105234),(327,8117288054694580789395),(331,786522),(334,599235522975885525957647655083),(335,133054799429718),(342,134156727894237),(343,8929156439474142699543),(344,1085496718316134569),(345,6899604764352240640087),(347,8412557565311350792346),(350,8966158051953823932563),(351,16309199005),(352,1121529913986072753),(366,70730646931577659638300702),(368,127008761110697),(369,824242854582894678),(370,15839404129),(371,1058470171138973835),(372,117661570089010),(373,132506923434153),(384,8634112154473641828406),(385,247606446115881701997610811420),(393,1053963273715146890),(395,1053968764360220768),(396,120958360051880),(397,66526963753040),(398,2332724718724998253256490438705158),(399,136904567341239),(401,842273747646120104),(402,1121528264047395029),(407,65894353240215193989414934),(408,194620672491619),(410,100062001291290),(411,9187505475537081852076),(414,7084373977605552152640),(415,129205167054913),(419,73148055830977081713885206),(420,599233709661055631262449590322),(421,1089973926376087722),(423,73450914353572713774268550),(425,8892389113700082729166),(426,136905037152437),(427,132506923598000),(428,8966176092744169758924),(429,616567590220340139669362933930),(430,130304208887976),(431,8929206034047840157718),(434,1486237360156401674),(435,12550840347),(436,129207784562893),(437,16644792440),(438,2454453846526800965276600533131298),(439,1080981568514555993),(440,8670956114573656211590),(441,131955220938833),(444,963884131992862855),(448,824254948606795841),(449,62128917159984),(450,932328695884038278),(451,15839404232),(452,842273747176202390),(453,117657945710681),(454,8597025012095827361942),(456,2028471242300489109506482273075206),(457,130302598029450),(459,96218407903247),(471,102816418201768),(472,1085497266461581488),(473,136345952116766),(474,8929278100439044980774),(475,74962330022141060967235672),(477,1121495274805731358),(479,9150566911255912308761),(483,71032730812578761746538665),(485,15839486155),(486,70729798237272470224715911),(488,1085494518957334697),(489,134156191031467),(492,65894353213230434428338207),(494,8892389109301029232813),(495,119860593377307),(502,133605831155925),(507,1040428282691068039),(513,3837386691975249059863),(540,9187573047676253159636),(541,1121521666105114777),(544,819754099772031030),(547,436899197472727065),(548,990912328102002771),(566,1117005967486885977),(568,133606502260949),(572,9187568525932603293871),(584,16242262243),(585,522480784801194034),(588,15705358563),(589,16242229475),(592,8121000024),(603,102816082534539),(605,8670987648018593210524),(607,8855301932278463569979),(615,66528037625944),(616,13824638990),(617,981883686357368922),(620,13282196222757367775281),(632,123314123386405014953541657),(633,1117024664621220008),(647,8929309629489828135026),(649,8117382631936224346265),(653,517967839324987442),(657,1117005963795832919),(659,4243192539750297198647),(661,14698332214),(662,66526963794007),(663,544997683829080129),(665,130304678666394),(670,8892272009660383592600),(690,32437673631758),(693,481935193410887691),(695,1675403390463148084),(696,932341891634348167),(698,1012654900665982928595003195398),(711,12482953274),(721,5839020054),(722,14351864145614343323654),(723,8633913992245169733770),(724,14499438098204019736582),(725,14647012050793696149510),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,837768498281513018),(731,8120967256),(732,3288653839),(733,13825163350),(734,932356183070220359),(735,69823804402924402805981206),(737,3350811),(738,932341341543014539),(740,3187015),(741,102816082608267),(742,932341341542989959),(746,73148904228073844054827122),(747,80273610948638),(749,14647165200672710262850),(750,3285323),(751,14942313105852063088706),(752,15052993570294320398402),(755,252561531298705554139634548742),(756,13724918086023686815826),(758,1035908187906162790),(760,8633913992795529773222),(762,1089977224239718514),(763,1089970623277113431),(765,16175161564),(771,1058448728514674830),(773,1116972981198831736),(776,1053922586415644778),(778,4362559517),(780,8043483056850581823504),(784,53332421484570),(793,98968060395688),(797,7895909108658951888924),(800,810742502202212376),(820,7896048723000072126550),(824,14429978688),(829,1026919682631073959),(836,1053945129088696492),(837,98409981984790),(853,16712098012),(854,134156526633137),(856,1103514962096447634),(858,837749804301860922),(860,864771402066083904),(862,1053905541636317214),(864,963869287847886934),(866,981864992377716826),(868,80273610948704),(871,981886983817895994),(872,119857237680263),(875,14832697501),(877,409875398537764893),(879,133605831188693),(883,517963990832963606),(886,517963990832963654),(887,1040455772025577647),(889,136905507037415),(892,1040455771018895529),(903,106114483224721),(912,963872582959571002),(916,73146875099735434166681735),(927,1053959970750283865),(936,842273745968119942),(963,7896044216647773003834),(970,98967590600800),(977,8412557571358731739286),(978,102816082665619),(987,9150675058121249792105),(997,1117019159009239136),(999,50031738740758),(1000,1117012566838542358),(1001,102816283811987),(1002,12550815771),(1003,837722313356206107),(1004,1121528812259319953),(1005,1040432131049119914),(1006,1080943081916342302),(1007,131953946173615),(1009,1053962173196869770),(1010,1026937277300465809),(1011,50031738740750),(1012,12550619179),(1013,62128917241929),(1015,133603213631658),(1016,7583834159),(1017,8855419025868775497821),(1018,409875398806396959),(1019,8966144543353965183130),(1020,62128917250065),(1021,8412557569709195894923),(1022,1094477525801844870),(1024,30238650343438),(1025,133057081778349),(1026,16375980203),(1028,1044962122311065775),(1029,136905506832562),(1030,132506923581642),(1031,106115422847129),(1035,229),(1038,1040432131183337622),(1039,125359158419656),(1040,136345415245854),(1041,1117010367546597430),(1042,14315123807345938333762),(1043,120409073991819),(1044,12550815883),(1046,9150449854504005484696),(1048,1094504467595583658),(1049,1094503917571162290),(1050,517964540790104090),(1051,136905507012824),(1052,1085494517078286505),(1053,9150670557827942449320),(1054,1044962120432017583),(1055,1040432130981970062),(1056,8486484121853924925523),(1058,517972787932479526),(1060,132502963724445),(1064,7583834129),(1067,136351657074840),(1068,4362461201),(1069,842269349196734606),(1070,1085492869287444661),(1072,12550840474),(1076,66528238903321),(1077,842273747645841542),(1078,1085492868750647503),(1080,132506923581610),(1081,96218408665131),(1082,74962256293718160435437736),(1085,517967838720778295),(1086,96218677321870),(1087,9150548929847785488473),(1090,1085492868750573725),(1092,1117027414004564148),(1093,68916815340722098231640220),(1095,136352328163480),(1096,100617059377294),(1097,69520134529876093897367686),(1098,1026919682631098536),(1099,1115169304938632429110081844723050369817632774),(1100,9150454355355659141272),(1101,1094477526070509718),(1102,1094477526070542490),(1103,1085496718115152076),(1105,133603213631642),(1106,123615875086320927760302090),(1107,136905573990569),(1109,47830836396057),(1110,1094498968359362743),(1111,1117010367815032890),(1112,105565397712943),(1115,9150566911255912357917),(1116,1085481867526471745),(1117,134702725243050),(1118,963883582505574547),(1119,119857236893723),(1121,16711909557),(1122,517963990765748250),(1123,1044962120431968425),(1124,1085468127255666827),(1125,47832447049754),(1126,6715317457154812338207),(1127,1058442681200550027),(1128,16375357528),(1130,396364600662482975),(1131,132502694854686),(1133,1058470171944280203),(1136,436899197472727069),(1137,53198086258413181485195356),(1139,1040455772629491847),(1140,1121530463808970968),(1141,136905506963666),(1143,14563418204),(1144,1094477525533565062),(1145,16712098028),(1148,1085463728873414795),(1152,1450049),(1155,8412526041763293757582),(1156,47832447049742),(1157,66526963793945),(1158,792729753094414482),(1159,134697892724818),(1160,544983389170819097),(1162,14764941400),(1164,9150670557278186627245),(1165,12549775387),(1167,16309256373),(1170,819707914578288666),(1171,486447590205251631),(1173,72846451628415734097707150),(1174,1085494518957662409),(1175,134702725243034),(1176,1121521663084945561),(1177,132506990485680),(1179,133605830647955),(1181,8412557569709665730702),(1187,133053457809578),(1189,133605830910133),(1192,129205167038618),(1193,8560329705972183711912),(1194,8929061901822569136274),(1196,16711589981),(1197,1121521666105204940),(1198,9187564037178396377293),(1199,15772385453),(1200,16175112400),(1203,72846414644858892733243558),(1205,842273746773524627),(1207,102816619602074),(1209,8855274888140710928435),(1210,62128917061649),(1212,414381199000559647),(1213,1058448728716075162),(1214,9150287675434228965406),(1215,409860005374976025),(1216,30238650351641),(1218,1121529911972421813),(1220,16376537323),(1222,16442663000),(1224,121510666248348),(1225,1022423230030520473),(1228,1121521666306441416),(1230,53332488675353),(1232,123615875086320927760424974),(1233,12027736551604970209352),(1236,123616834470152191827386402),(1238,1089970077414260850),(1239,1022419930287661190),(1242,102816082640961),(1244,122407096840658888262115334),(1246,4362559541),(1247,8855473083357954695207),(1248,133603213394067),(1249,436899197137166362),(1250,129205167055002),(1252,1085463729074946190),(1253,8486322025257252274310),(1254,32039338462675541940101126),(1255,47830836387854),(1257,133603213615274),(1260,14765400237),(1264,12550750355),(1265,50029859676174),(1269,842269347921715334),(1270,8966135548799832473746),(1274,1040450824424702118),(1275,1040455773166624934),(1277,4280162589091381600311),(1278,63225878470694),(1280,12012937238),(1282,8929305058264664907793),(1283,1035927976296177703),(1284,522480785875066930),(1286,136905507037410),(1288,396364601467789343),(1289,113262181187611),(1291,8929021365024385925136),(1295,8412526042313250930856),(1296,98967590600734),(1297,102816149790890),(1298,102816149790893),(1300,136355684122804),(1301,864790096045736000),(1302,58035339234529919429312576),(1303,824256600088977543),(1305,8523413693231168536710),(1307,1094503917638443174),(1309,11745444009),(1311,995415378779332754),(1312,1117025760575856811),(1313,6862977020473640075402),(1315,1117025214175502509),(1316,129207784399021),(1317,129207784300717),(1318,102816082665626),(1323,837755298839748666),(1324,132506923630768),(1326,968374537145409671),(1327,1089973926375932050),(1332,102816216883354),(1333,134156526633132),(1334,9003092074696912765099),(1335,1080966727054254252),(1337,864740062561566745),(1338,1058470170803527855),(1339,1040457423172321486),(1343,1040455770549117063),(1345,788221753809838223),(1346,96768768532615),(1347,1117024664621293736),(1349,1085496717980590253),(1352,128655344132265),(1358,136353804386393),(1361,684613670324084766),(1362,963875879346765849),(1364,963883580156289113),(1365,1053925882802675799),(1370,128104850071694),(1378,119311374590104),(1380,8744810635517526139046),(1388,4929100957977402469016370397888576),(1389,9150666051479267508390),(1390,1040432130981437511),(1391,13892272158),(1394,932341339932188702),(1396,1116991675178483832),(1400,62871780364736984255660168),(1401,16175038637),(1402,522480785270988887),(1405,124806650757288),(1406,8412557571359201657000),(1409,129205167063215),(1413,153824247165813226898073070772647151149090),(1418,47832447107097),(1419,63225878470678),(1421,136904432869548),(1424,113261778665640),(1425,1035941176207073319),(1430,391845606865494045),(1431,1089954680828477532),(1440,47832447107103),(1441,292766415063343126),(1444,62126769537071),(1446,981837499284578326),(1451,136903023493273),(1452,1099011913835569335),(1454,1067480117562171565),(1456,12885639232),(1464,7600896313666772066335),(1466,14698594390),(1468,8523413693231168536719),(1469,70729798237268071574225031),(1473,8966135553199758000274),(1492,274752016553861142),(1493,436899197137412125),(1494,62128917282833),(1496,1802421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe04011831f0061 0x14008837900ea 0xc7c00340238006 0x68c00180231486) (w 0x68c10f81bf00f6 0xac018c2bb00f6 0x143f8801080b3 0x120401881f30006)) (q (w 0x1e3422386a480eb 0x16403a879b0cba 0x11fc2408023002a 0x1fe002872880eb) (w 0x8429085950a7d 0x3c15d82c5000e 0x216430b408792c2 0xe8c02e848b0842))) (q (q (w 0x1400880870772 0x7cc01180150006 0x1d424080590062 0x16600183cc8063) (w 0x22b45c180a91145 0x1e4449405d8502 0x90410c40758006 0x2b6a043c1a303aa)) (q (w 0x1fa06dc4c5038a 0x2c54329407f81ae 0x1e430541358e16 0x1c5c157814c82c7) (w 0x1bec3b68067001e 0x17d2033c6370d4e 0x22620abc1570e1e 0x1c3c00789ad05a2)))) (q (q (q (w 0x6cc23f878e82ff 0x3c38b865f0eda 0x55c0bf81550d06 0x19e353827b00ce) (w 0x3c033829b0515 0x5563ea814880cf 0x3c38b86a7017e 0x19e015865f00ce)) (q (w 0x55e38b82af0291 0x1a9c087876d001e 0x19e3c780670e62 0x19c0bfc47f0ed9) (w 0x1f1420c808a80cf 0x1f6428781c68307 0x1f14148876d0347 0x89411588690606))) (q (q (w 0x15a418583070446 0x1eac36c82df0b3e 0x1fc43e0846908c6 0x6a603387490df6) (w 0x6a4398897f0d4d 0x2cbc0c184868353 0x1d2437d87f10f82 0x197c3c781a900ce)) (q (w 0x17540d1418382fe 0x22e43e288c30fb2 0x1d241dc848708c6 0x1fc43e041a380ce) (w 0x19c3a486fb0346 0x1d243f886fa8347 0x2b43e041a980ce 0x106421687c50352))))) (q (q (q (q (w 0x1c5c033865f0346 0x8ac18540ad8306 0x2b6056876c8307 0x19c3a488590c6d) (w 0xac3ce80ad0df6 0x18dc4ba879c80cf 0x1eac36c836c815b 0x6a605f8ba88347)) (q (w 0x1a9a0d9c1e11175 0x1d220dac0610296 0x88c12581c78616 0xe1c2a1422580ce) (w 0x9cc036422b9266 0x232c06480cd06c6 0x1dfc3c781490fce 0x1db4240847f0d4e))) (q (q (w 0x8043d587590db2 0x14543de84fb00ce 0x89417e822b0a1a 0xc2c17782ed0526) (w 0x167c2318b2e844b 0x200c2fa89ad0542 0x1d240b487c50396 0x72e16f8067044a)) (q (w 0x6f60bc81bd0be1 0x1d22112c9010e91 0x13540b8422b92ea 0x7bc1aa85df0f8a) (w 0x14dc29a834d0a1a 0x12241c1846307ca 0x1b643ce83ad0916 0x72c3e087ab0eb2)))) (q (q (q (w 0xa441828a170446 0x894121823d135a 0x290410e41ef80ce 0x6d416985f50592) (w 0x1a9a0dac06703de 0x6d432f82ed0352 0x3b20d4c00f0e2e 0x55a075c0eb0902)) (q (w 0x68c18540ed858e 0x1a9c07687c50f6e 0xbb417d80eb0cbe 0x6a43a481cb0f82) (w 0x17dc14f40eb8eda 0x3b63ce84870eda 0x1c5c10f81a501d5 0x19c0a588cb00c2))) (q (q (w 0x1db2075c73103de 0x68e3bf81578902 0x1e8c38b40eb81d6 0x1dfc06080cf0cbe) (w 0x7540a480b902ae 0x19c3d681c901d6 0x216c05687c08353 0x3c0ce89c90e92)) (q (w 0x33c0a5871700c2 0x19c3d681490172 0x1f020cec1a30352 0x3c115813b15e6) (w 0x197c38b887d00da 0x33423180610082 0x1f9c22380cf0192 0x11fc3c7814901e6)))))) (q (q (q (q (q (w 0x3ac0ab877f0eda 0x1b640d4819d0e62 0x1e7403382010eb2 0x43c0bf878e8083) (w 0x33c0d140eb8e62 0x1c5c161813a82af 0x5fe0c282a88277 0x19c0a68061043e)) (q (w 0x71a09dc13b02ae 0x107c0d1415785a6 0x122c11181570f8a 0x16c20abc13b0f3a) (w 0x43408588a500ca 0x12043c7877f0212 0x18dc3b683a708fe 0x1043d587590db2))) (q (q (w 0x3b44d640658f3a 0x19c2428065048a 0x1960ab879d0276 0x1d2450b824b1409) (w 0x144c4d6419d80ce 0x68e033824502a2 0x26b4398892f0b3d 0x1f043c78247021e)) (q (w 0x18dc3b683ad08fe 0xc2409886830346 0x1942438463033a 0x19c09d822302ae) (w 0x1963ce804101f2 0x3d646180f50f89 0x197c07a846301d9 0x56a076c79d00ca)))) (q (q (q (w 0x1c5c0dd880100c2 0x3d603387ad001e 0x1e74597842d015d 0x80c18541318cbe) (w 0xb1438b80bf1002 0x3d43a481310f8a 0x3b44d680650cbe 0x19451280ea80cb)) (q (w 0x1d22020c04100ce 0x8f411f87c1015a 0x19c03280410482 0x8741ce850a8083) (w 0x19e14d881c80cb 0x13c2020c0410d4d 0x6944b540ad8aea 0x3b60e088c681d7))) (q (q (w 0x1cda07ac4231229 0x7840d2827f016a 0x2d60f082f3001e 0x20fc030814d0d21) (w 0x2074098c0b9001e 0x118c296873c8277 0x2c6c281874b08c2 0x1ce40ec847f1466)) (q (w 0x28405281a501ba 0x207409d81e30d72 0x3c5524157801e 0x56c419834682b7) (w 0x69406e80b902ae 0x1ae406a8649014a 0x3c40e813b03c6 0x1d2c211858c8277))))) (q (q (q (q (w 0x192439c84cd1636 0x297452184c90996 0xc016802501ae 0x694007881d0276) (w 0x3041a34025816a 0x1ce439b847f0d22 0x3c39c8a73001e 0x11fc28d873a8277)) (q (w 0xb1c06d848d0e6e 0x6943a0827700e2 0x1b94020802504c6 0x26240374157801e) (w 0x1ac4146816d02fa 0x940d281bf02ae 0x4ec324807f0e72 0x1be00786e5016a))) (q (q (w 0x86414d82c301c9 0x1d0409d864900de 0x3c3728025034a 0x29fc0e28ad880df) (w 0x2d60d2800f0432 0x44c51581fd1061 0x125c13c80b50382 0x6940078741146e)) (q (w 0x19c40374025804a 0x9600786e5004a 0x36c37783990a85 0x942488737034a) (w 0x1cda037c00f0dca 0x273c39c40b5801e 0x192405a89f70d22 0x69403780b5858e)))) (q (q (q (w 0x1b94012849100c2 0x6941098ac9001e 0x1be00786e5004a 0x11fc39d87cf0d21) (w 0x2554072c0b90e6e 0x1c6c03785a70012 0x3c3728025034a 0x27ac37c8a8480df)) (q (w 0x7541788afd071a 0x20240d2874100de 0x3c37280250922 0x28b43e9817680df) (w 0x223a09dc00f03be 0x3c0f5817501aa 0x4ec072871a82af 0x1bc40e802d05c2))) (q (q (w 0x1b9401284910dde 0x1b94098802d801e 0x2d406d406f801e 0x1bc40e829b00e2) (w 0xb441f821900c2 0x1b940d287410922 0x23ca016c00f004a 0x2e40a6406f86ba)) (q (w 0x1e435c8283103a 0x1b94348802d00f6 0x2b7420540b5801e 0x3c05a873681b7) (w 0x7dc0df8260816b 0x69405a821f107e 0xe12072c00f0dca 0x4c639b80090006))))))) (q (q (q (q (q (q (w 0x28ac13c881d0572 0x20fc0fb80e5048e 0xb40d280b5043e 0x244209dc00f0dca) (w 0x2d6434887390782 0x192409d85a701ba 0xaec15082b90e96 0x3941238a2b04f2)) (q (w 0x2d441f821f03ee 0xb401286e5034a 0x4439b40b5801e 0x226c49d88610142) (w 0x18400787410b4e 0x3c0df833c8023 0x87c0fb80e30143 0xb400880090006))) (q (q (w 0x2d4030883f034a 0x2600780250dca 0xb440e81bf15b1 0x1b940d2821f107e) (w 0x440018009001e 0x2d4030802d004a 0x2600786e5034a 0x70441e83390e6d)) (q (w 0x694030821f001e 0x207409880dc8023 0x4451582790572 0x20fc10f81f70012) (w 0x1b940d280b500c2 0x19c2004c02d001e 0x36c2c64011801e 0x1d2c00887390846)))) (q (q (q (w 0x2e405082bb0c92 0x9145158279103a 0xb400786e5047e 0x20b40ab40118012) (w 0xaec03740a1801e 0x35401282bd0142 0xb435c8283103a 0xfdc0d28219009e)) (q (w 0x3c37280090022 0x2d64211898c80df 0x1bc1628a910e96 0x29406a87390c92) (w 0x1ae4141881d01ba 0x4410c804f07ee 0x694012802d0012 0x1512004c00f0dca))) (q (q (w 0x119c4124011837a 0xec578402588ca 0x151443684d0805b 0xa842bc82db038a) (w 0xcdc0078029027e 0x3e4030881701d2 0x53a037ca2305e2 0x3c06980f900c2)) (q (w 0x28407786a88143 0x205c19b800f003a 0x2c0c0378a6b0ad2 0x53c31e406f81d2) (w 0x3c06980f900de 0xba2037c0610052 0xbd413187fd0ae2 0x288c0ef821500de))))) (q (q (q (q (w 0xeba037c029001e 0xadc0dd82f103a2 0x1bc10f40a1902e 0x3a451180290142) (w 0x29b2037c0e9101e 0x8f41d789d30af6 0x1be037824b0486 0x92c12187df075d)) (q (w 0x6ec0d085448143 0x14f401640b5838a 0x26441c981590da2 0xebc4308bb1026e) (w 0x203c187847f016a 0x78412881df045e 0x2840078479128e 0x115c241402d80de))) (q (q (w 0x297a05ac8611762 0x120c0ac81fb0242 0x6ec2a2821f0106 0xb405a8a1f038a) (w 0x251c40781e104a2 0x3c050830f08f2 0xd2a016c06f102e 0x3c037802d03aa)) (q (w 0x1d845548486805b 0xd24020406f88c6 0x254c23f800f003a 0x15a40ee849100de) (w 0xb4c40285910b42 0x98c0be81f91452 0xb4007834b05ea 0x267434d406f82f2)))) (q (q (q (w 0x34c041c1490c7a 0x1bc07c800f003a 0x28a416985a108c6 0x3c1a5817d03f2) (w 0x20142b9885680df 0x8cc44c40a1801e 0x2d60be800f061e 0x238a06dc02d0055)) (q (w 0x264436880a70076 0x23cc0ff8463061a 0xb6c355813702b2 0x2d417b817902fa) (w 0x1bc06d80a105e6 0xb6c3558457001e 0x28417b817902fa 0xcd4007806f01b6))) (q (q (w 0x36c05082f701f2 0xee007801d00de 0x29ac506850106b5 0xec40b857311e6) (w 0xb441d7406f82d2 0x1a82050c03b0596 0x29e31e868d031e 0x1c143268b231629)) (q (w 0x36e5038134816b 0x2d4071c47f0e11 0x98c1538645088e 0x7cc05380d301b6) (w 0x554007801d005a 0xb40f980d3014e 0x1c52053c00f003a 0x38a05ac65d018a)))))) (q (q (q (q (q (w 0x74322868d088e 0x3c385800f0e0a 0x38e500868881b7 0x140426383290815) (w 0x38c51b8947045e 0x38e00781bb038a 0x3e42cf84630105 0x38c1d788610542)) (q (w 0x29c06d8a9d01a6 0x74016803b0142 0xb6016802b001e 0x10201dc5670081) (w 0xb0402040838af6 0x29e1e084088143 0x10206dc80b0081 0x240410e40e3850e))) (q (q (w 0x182a072c00f0e96 0x1e4077c07b13c2 0x1a2c17940e581ca 0x3960c280e50e32) (w 0x3942e681630441 0x171407740e593c2 0x12043c040ef90fa 0x1c64072c0e5019e)) (q (w 0xbcc07787b115fa 0x1c643f7820681df 0xbcc07781fd01ca 0x1aa44f082f7121a) (w 0x3be014804081cb 0x486348815f042d 0x19bc34888e116c1 0x4c639e80290e72)))) (q (q (q (w 0x7f4512802b05ad 0xa40378afb0b3a 0xac03b84828053 0x91411f890680df) (w 0x4de0c281d6826b 0x10209dcaa30d51 0x1584020413f84fa 0x55624b8040829f)) (q (w 0x1020abc5490921 0x15cc02041598aae 0x57e2bc804082b7 0x1020b1c2810081) (w 0x152424d41698506 0x5de456804082eb 0x1020c7c89b0081 0x11c4020419d8dbe))) (q (q (w 0x68e1f680408343 0x1020d4c5491111 0x1fbc02041b59382 0x7064798040837b) (w 0x1020e2cb590081 0x27b402041c7930a 0x7464a580408397 0x1020eec6ab0081)) (q (w 0x2ac02041e38de6 0x7be13580408157 0x1020fbc9370081 0x1fdc02041fb91e2) (w 0x64e0c980408407 0x102103c89d0081 0x15244a341338266 0x85621c80408427))))) (q (q (q (q (w 0x102112c8eb0081 0x7b4020422b906e 0x8be51b804083db 0xa7209cc1390081) (w 0xab402042338a92 0x90e4518040847b 0xd2a124c5490769 0x15240cf42518a92)) (q (w 0x94e1448040833f 0x102135c91f0081 0xafc020423b8476 0x9de1ac804084e7) (w 0xeda0e1c5490385 0x152403f42798a92 0x9ee1a7804080ff 0xd7a02ec05d0081))) (q (q (w 0x40c020427d8a92 0x4c609880408207 0x1cba014c0290081 0x22dc3cf4041897e) (w 0x60442e427f8d0a 0xa0624784f88303 0x1e42141c7670ed2 0x412143c783083e)) (q (w 0x2c2a144c0b9103a 0xbec232828b8752 0xc2c183848b090e 0x1c943678486851b) (w 0x9460ea82508527 0x231214ec95d113d 0x1694086814b0086 0x122c2438343004a)))) (q (q (q (w 0xa7e37380c9019a 0x1122156c263029d 0x1c8414942af81f2 0x27f434742938e66) (w 0xc6c13f42b79682 0x754134427f8912 0x64c24c42bd82f2 0xb0628f83b0857f)) (q (w 0x1b1435a87e715c9 0x1f9c34642cb80c2 0x8aa16dc6ff0e12 0xb3c51042e189c2) (w 0xbb620f84ce85d3 0xab2177c35113e9 0xf244d142ad8ad2 0xc0e55a890685e3))) (q (q (w 0x2de4182c1d902ad 0x69450f821f0432 0xc360f081568613 0x19aa187c4a714ed) (w 0x118c52b846904e2 0x22c40044271906a 0xc2618783088013 0x87c0f0815716f1)) (q (w 0xc34473430f8432 0x107c297430d825e 0xfc451f859e863f 0x1204052847f07b6) (w 0x1ad4247887a814b 0x167a190c6110bda 0x54c50f415982b2 0x205c1934333902e)))))))) (q (q (q (q (q (q (q (w 0xcd640b881e864f 0x2a006c8170019 0x205c003400b902e 0xcde40b895a800f) (w 0x227a19cc8171331 0x205c21d433d902e 0xd2640b886c868f 0x222a1a5c817143d)) (q (w 0x205c44a434d902e 0x76e40b81da869f 0x1fea101c8170405 0x205c4954355902e) (w 0xd6e40b893086b3 0x241a0c3c817030d 0x205c099435f902e 0x44e40b81128267))) (q (q (w 0x4e21b6c8170fc9 0x205c1194139902e 0xdd640b867a8467 0x94a105c8170415) (w 0x205c4424253902e 0x1c640b807086ef 0x4d213bc81704ed 0x205c1ab4135902e)) (q (w 0xa7640b829c86af 0x36a181c8170605 0xa9c13184090782 0x249c0f94379818a) (w 0xd441bc870b107a 0x8541938653091a 0xcdc1fa83470ee6 0x1e640ad85970832)))) (q (q (q (w 0x7740e0838f0a1a 0xbfc5a481f2866f 0x1c94007873d1592 0x33c34d42ff8cf2) (w 0x98c17f870b054e 0x6741f784bd01b6 0x3bc36b83270ee6 0x136c270879b0142)) (q (w 0x7041c78725066e 0x126405540a183ba 0x54c16482e88157 0x15fc46b8a6a833b) (w 0xbdc0f0817d0b0a 0xba422b88c285d3 0x11341e081c685d3 0xbfe07c8959106a))) (q (q (w 0x1a4c3a780cf0819 0xc54188874d0902 0xb3c1648332866f 0x95c05b424b8496) (w 0xcce231826a84af 0x9d618a831104e9 0x292409e837515b5 0x5540f081e303a2)) (q (w 0x78e123821e827b 0x192c13a82c70eb5 0x12043a785a30182 0xcdc38186930ea6) (w 0xe5c0a642758e9a 0x7dc09343118616 0x9d405d80fc83ef 0xd942ee85c081fb))))) (q (q (q (q (w 0x13f41bd8047022a 0x66c0f141158502 0x61e0c3854283c7 0xc5632989810d35) (w 0x1cba19bc0ef0905 0x6e40d7405580aa 0x2d3439243518c0e 0x4ec2434379890e)) (q (w 0x5e4108413b88c6 0xdfe0ad88d08423 0xe0611d84190f06 0xce21c2c3910811) (w 0x2b14177843d07ea 0x3bc16a81bb0476 0x3bc0d1821485df 0x68c17784988347))) (q (q (w 0x2d415442ef8476 0x743f889bf0e2a 0x111c34840b581de 0x7405a873d0c92) (w 0xf4c51d40b581de 0x9dc16280b503e6 0x2b140d182ef067a 0xe04077823b02b6)) (q (w 0xf1a05ac2d105aa 0x292409981b9073a 0x68e07781ed14ea 0xfc084801b0bcd) (w 0x5340a4840d083a 0x7b613a83c90dce 0x70211dc3530bf5 0xd742a141c183fa)))) (q (q (q (w 0x84213bc2411392 0x12f411041c18382 0x56c030823d100a 0xaa60a6822b03ba) (w 0x126401083250429 0xaa40e0833701de 0x1a641c0810509a6 0x97c10841c181de)) (q (w 0x77422982248423 0xb340e082110932 0x94a0e0c4190056 0x70620c81c1059a) (w 0x14b210ac31b0edd 0x3340648565112e 0x1aec3b1847d002a 0x19cc38f84450316))) (q (q (w 0xeac0a4827508fe 0x189c50984450316 0x122c04e847f0ede 0x5423f876f083e) (w 0x1c12129c09d08fa 0x62c50988cb058e 0x11f400a847f088a 0x11fc12d425384a6)) (q (w 0x96e129847d002a 0x84a12fc4210915 0x3be00780ef0416 0x952105c47f0ed5) (w 0xdb401b42138392 0xde03b815100b6 0x16aa154c8cb0e29 0x9d42d742d184ea)))))) (q (q (q (q (q (w 0xc9613a85b085df 0x177a19cc2750bb5 0x9d4412433d84ea 0xdb613a85e086a7) (w 0x16a21c0c2750b49 0x9d44dc438784ea 0xe3e13a89a0871b 0x13c2088c2750221)) (q (w 0x9d4009439384ea 0x42e13a810a8027 0x1b204bc275012d 0x9d4145406d84ea) (w 0x613a80008517 0x2b2012c2750049 0x9d414f40ad84ea 0x9d613a828c853f))) (q (q (w 0xa362c582ad054d 0x9e01780270741 0x52017c2df0029 0x3c00442ad8cd2) (w 0xd60bd80348013 0x122c24484670725 0xa9c2a68408872f 0xe9e06283998b16)) (q (w 0xe461a1837d0721 0x97c243803f0036 0x31420488011196 0xeae1c085ac84bf) (w 0x37a02dc05b0289 0x434192414595f6 0x119c08580cd0192 0x1224245814d0296)))) (q (q (q (w 0xebe4b98714875b 0x75407489b50e6d 0xec65d88b2081d3 0x118c57983b5848e) (w 0xf441a543b78902 0x724141892d0302 0x14341db82839446 0x55c2318af30b42)) (q (w 0xede23e8481066e 0x120419b81570505 0x16842868af308fa 0xa0e5798481076a) (w 0xf3c1b683630649 0x1134310844f002e 0xd8e08089e30292 0x1514111824b01b1))) (q (q (w 0x123c0c6801f099a 0x19cc36b892d0ece 0x10a421283a306c6 0x1dbc243848908da) (w 0x16ec047847d066e 0x1d8435d876307fe 0x23bc045401f8902 0x55c3b08283003e)) (q (w 0x12043b4847d066e 0x20412b40d9876e 0x784438851502ea 0x11f419b80d907ba) (w 0x240439b40818902 0x19340e4824b043a 0x19c382897f04aa 0x25c33983df066e))))) (q (q (q (q (w 0x18435d87610ec6 0x11f43e780b90fce 0x1c7c04783ff0b76 0x78c05b84810102) (w 0x1f9c030823b02ea 0x16ec047833707ba 0x11f4040871f07fe 0x1b5c0c040b78902)) (q (w 0x7c219808a81b3 0x2c8406c83b108c6 0x1da423e833702ae 0x1d8c04b8673016e) (w 0xffc2dd86bb0ec2 0x1204040871f011e 0x8741098704803f 0x212205bc2471122))) (q (q (w 0x18405b801f0482 0xcdc04b87e70ce6 0x1d8c1ff85bb011e 0xf7c38f87610d76) (w 0x7e240847d0102 0x20615c82c30695 0x201432682c70351 0x26a410e839303f2)) (q (w 0x1f9c17d862100c2 0x289438f83df04ea 0xcdc18583070446 0xffc2dd808f08fa) (w 0x1dac3b086bb0ec6 0x12040078737003e 0x1f9c38f40b782fa 0x18403980dd10d6)))) (q (q (q (w 0x16ec10f8219009e 0x1dac428862707fe 0x7c1858223011e 0x13e240800f0e6e) (w 0xaec3b7846d0a5d 0x13c0cb83750572 0x1d840078737016e 0x13e00f84810ed6)) (q (w 0x6ec0748a6f06e9 0x61438289fd0b1e 0x113c021806c816f 0x6ac2348101175a) (w 0xcda06cc6bb0ce6 0x7c1ff847d016e 0x282205bc481009e 0x173c0b881610532))) (q (q (w 0x8d43b4814b071a 0xc1c19f85b90472 0xcdc13182a50616 0x1cdc35d876308fa) (w 0x32c06380d901de 0x7c3b5804f0e0a 0xffc2dd87610402 0x46206ec481011e)) (q (w 0x88c10f82f500e6 0x374428830b0c4e 0x31c06c80ef0e6e 0xffc2dd808f0196) (w 0x7c3b582010ec2 0x2dc240804f0e0a 0x3bc188873680e7 0x1cc0a481010ce6))))))) (q (q (q (q (q (q (w 0x12041ff85bb011e 0x8cc17a4073816e 0x884111830b0e6e 0x52403080f9043e) (w 0x1cc32680bf1002 0x7c047847d066e 0x2dc240804f0e0a 0x9540308872803f)) (q (w 0x7c38f83df0fce 0xcdc0278705016e 0xffc2dd808f08fa 0x60c0b8401f8902) (w 0x12418389bd05fa 0x1a405d870505de 0x1f9c3e7897f00d6 0x23c38f86bb0ec6))) (q (q (w 0x7cc3b083ff0b76 0x120400f802b0c9a 0x52431080ac809f 0x4040358069090e) (w 0x1d8c33981ab08d2 0xddc3b540738d76 0x167c1a083a90afa 0x121c05bc463004a)) (q (w 0x3f40568381072e 0x1d8c0a486210176 0x1d8c05b40ad8d76 0xe94045876a816f) (w 0x2dc24384190726 0x4241c08325072e 0x1d8c0358069015a 0x139c59040698d76)))) (q (q (q (w 0xe8c2a185450a66 0xc943b5896f072e 0x88c11880f9021a 0xc2c0a580bd0176) (w 0x23c0398069029a 0x1aec3b183ff0b76 0x124027802b0c9a 0x12043b0801f03e6)) (q (w 0x1a6057890a8093 0x1d84024876f08da 0x120400f802b0c9a 0x1c1405f815c8093) (w 0xac326804f0092 0x7e0478481003e 0x1c6a024c135043d 0x53a027c73b021e))) (q (q (w 0x32035c2a10536 0x44a02dc0b100b6 0x1ce10f8221037e 0xb2047c02300b1) (w 0x6c19240ad803e 0x2de12f88d4815f 0x211205dc1090291 0x1c7a00cc0190036)) (q (w 0x102a05ec0f90fd2 0x3343b0832d083a 0x1a542dd82d10672 0x13f41bd83650bd6) (w 0x1aec3b180bd0502 0x155404d855107c6 0x11c27e409b891e 0xe3c3ae4045808a))))) (q (q (q (q (w 0x170c00c811708fa 0xd942f585ef05a2 0xa0427e811506f6 0x98c04c82f90392) (w 0x1aec24780450136 0x11638f875f01f2 0x124c41a891b0f0d 0x194431e801f01e6)) (q (w 0x193c2428aa908fe 0x194a023c653003e 0x11c23180998912 0x15a400f8a9d02b6) (w 0x14d426c85308137 0x1684286854f091e 0xcf44af86051556 0x19441e4809908ce))) (q (q (w 0x107420d86550716 0x56c023864f0ca6 0x26c2b4801f153a 0x26623f864c808f) (w 0x22c54e4047808e 0x11c1b78419003e 0x9b43234047803e 0x7c32784930566)) (q (w 0x2a7416286450ca2 0xfc057408b803e 0xeb405d8149081a 0x1214085863d01a6) (w 0x19441e4808b08ce 0x193c329863f0caa 0x26400f8a9d058a 0x56c2bf80470c82)))) (q (q (q (w 0x11e00f8a9d0ad2 0x193c1e489790c79 0xd7417b408b803e 0x22c3c388610b3a) (w 0x229c329883501f2 0x194420c8a9d008e 0x2aa2045c01f0c9e 0x118c045809b88fe)) (q (w 0x7c32980470b3e 0x118c079863c8117 0x191c32980470b3e 0x6f2057c01f0c9e) (w 0x71a05ec2bb06ba 0x2f40148861009a 0xa611e801f0b3a 0x22c01480af0ca1))) (q (q (w 0x11c20c88a70b3e 0x18ca026c01f153a 0x36c03584e1057e 0x8f40268453066a) (w 0x165c453859f0116 0x7c54e8419008e 0x7c15d801c808f 0x254415680fa809b)) (q (w 0x1d42035c01f002a 0x5400e82ad06aa 0x11a41b1408b803e 0x1ac39f808b0c76) (w 0x10ac24186970062 0x1dd435f801d084e 0x108402686c10ee2 0x26c00f8a9d008e)))))) (q (q (q (q (q (w 0x11c210801d058a 0x120a026c01f153a 0xe434d406b803e 0x1343b98783008e) (w 0x76c3a84039803e 0xc434d88ab01f2 0x1dcc0238a9d00d6 0x13401c8725003e)) (q (w 0xc5204dc04d013a 0x1c9413180af8faa 0x1c2c0628039054e 0x1343b980470136) (w 0x115c430409b803e 0x27404d40bd9186 0x2bc385409b809a 0x124c3928263058a))) (q (q (w 0x1343b987830072 0x2a7404d88a70ad2 0x13404e8419003e 0x7740ad80288073) (w 0x7400a82c50053 0x2a740238421003e 0x1262026c039003e 0x56c11e81930142)) (q (w 0x2d415d879503ba 0x13400f8a9d0072 0x1c2c4bf869a8137 0x1e0c02387250136) (w 0x2a7405a8029009a 0xcd201cc01f0072 0x11e0ee822b09c2 0xe6026809d0071)))) (q (q (q (w 0x9e434d813b01e9 0x136060801f0072 0x9e406983a70245 0x1e0403487728137) (w 0xfc00940a1803e 0x1d7c0c5824f1156 0xe4373832f0d86 0x2840e1804d003e)) (q (w 0x13601c801f001e 0xe4026809b0039 0x16dc363404d803e 0xfc39b84a10026) (w 0x304455814d0ede 0x284007847f0d2a 0x1c1204dc04d0072 0x26c00e876f074e))) (q (q (w 0x13423f801f0072 0x26e01c80a0809b 0x28601c80690d51 0x1b0c3c280130e75) (w 0x5340a48447007e 0x3c01c80a10182 0x58c0c440138136 0x4e1b580128137)) (q (w 0x4e009803900d1 0x102422680c30221 0xa642b783c307d6 0x1c9404d869a80d3) (w 0x16cc0b8860f00d2 0xc1c0db81f10532 0x1e0c2c6858b0616 0x1e4c363804d0072))))) (q (q (q (q (w 0x1cf43cf801f0ee6 0x4c04e800f0026 0x20ec1cd8ab48027 0x1a628a809314b2) (w 0x7401c85b7077d 0xa32049c013003e 0x1c2c062809b814e 0x13401c80930f3e)) (q (w 0x14ac00f8013003a 0x2dc35440938026 0x24c04d87af0dba 0x34c00e804d0072) (w 0x1e7a049c013003e 0x34c049870b0136 0x4c00e804d0072 0xa7c3764013803e))) (q (q (w 0x198401c85b6809b 0x2d02009c0130ca6 0xb1404540938b72 0x118c23488c30cea) (w 0x1dc424184870062 0x1dcc00e80130072 0x7c5ba8031803e 0xfc1be83848117)) (q (w 0x53424383430036 0x9f43c1840b0292 0x27637386c30f0a 0x122c3b186bb0721) (w 0x53401f801b090e 0x1d84050c4090292 0x27423f80a78816 0x7c01c808b0182)))) (q (q (q (w 0x286050840a8117 0x4c06d845d0485 0x7c00e801502c6 0xde2018c08b0062) (w 0x56c0ee81c508c6 0x4c01c84090782 0x30401c80a6815f 0x30405780b788fe)) (q (w 0xde2057c08b0062 0xd9c45540bf8666 0x22c0608039017e 0x2d405782d70062) (w 0xc405b80130116 0x22e0bf83108063 0x29d41ce81b906bd 0xbc42e48024815f))) (q (q (w 0x121c24586ed0686 0x1a5456f869b016f 0x7c25786970d3a 0x1a5205fc0310072) (w 0xaec51040c18062 0x17a435e895f058a 0x1bb4195833d0c1a 0x34c231846508ce)) (q (w 0x161401c86e7090e 0xf24350869d0026 0x2b7c34d801f0d2e 0x2fe01880bf0182) (w 0x306009803906fd 0xc605f80310d36 0x7c373809d15bd 0x1a5204ec01f0906))))))))) (q (q (q (q (q (q (q (q (w 0x27423f80bf814e 0x7c069801d0072 0xdfc05140c3801e 0x3c00f8039005a) (w 0xc4051c0130186 0xe4053818a8187 0x3c00f80d3003a 0x30c018844508fe)) (q (w 0xe405b86508063 0x7c32786530caa 0xc404c84af0062 0x3162b583808187) (w 0xcac32d80c7804a 0xe8c01086ed053a 0x122c06480cd08c6 0x1954009809d090e))) (q (q (w 0x120c31e86530c7e 0x7c32786510792 0xc406186590072 0x1144021814a8027) (w 0xea40128381021a 0x121c24580c9019a 0xf24009865d013a 0x18fc32a80390ca2)) (q (w 0x18f400f864f0ca6 0x4e01880990062 0xc400980c10ca5 0x4e01880990146) (w 0x207407585cb02d9 0x8c0d283110172 0x7400a86970e72 0xc440044031803e)))) (q (q (q (w 0xe6009802b034a 0x384039839f0ddd 0xf2401c80b900ce 0xe6009802b034a) (w 0x55c1c381650b7d 0x6c0ca89c50bca 0xfc07c88af068a 0x232c3fa840d0176)) (q (w 0xe441180cf1212 0x7c25780130056 0xc414388210792 0x7c009802b0906) (w 0x694480830e8037 0x7c00e80150e72 0x10e0d283108073 0x38443a80710611))) (q (q (w 0x10041618067103a 0xac00480430172 0xc2a038c01f0026 0x24e484873d0126) (w 0xe403888230a46 0xac00f801b08fe 0xac01c88210026 0x6e00d847f0026)) (q (w 0xc22018c0310071 0x2e416180671202 0xac00f80090086 0x96405040398026) (w 0x24c38540438072 0x6c01c804300e3 0x1a54009802b0062 0x1bbc18287da8073))))) (q (q (q (q (w 0x18cc185839f0446 0xb0c033881d00e6 0x4c0158009034a 0x1c2405b80708087) (w 0x19e00f81c3019e 0x19c34d80b70d31 0x70c04e80b90086 0xac018803908fe)) (q (w 0x6c00f84af0026 0xc616380128037 0x2c5c38f40398036 0x29341af40438e0a) (w 0x184021806790c2 0xb540a4814d01f2 0x7c00e82590026 0x4c00d80390056))) (q (q (w 0x24e16680128087 0x24c1af81d90239 0xb544e2804f050a 0x52407c847f0026) (w 0x1c8a027c14d00c2 0xaac0b2826d03da 0x24c1af81d7030a 0x5340308149050a)) (q (w 0x1e0a04cc01f003a 0x13c04c40a18fae 0x3e403080670142 0x12bc0158149029a) (w 0x4c00d82d50072 0x52a027c04308fe 0x26631088c5139a 0x26407c89c50509)))) (q (q (q (w 0x1abc06680c909ea 0xd8422540a1819e 0xc941c0810b004a 0x107405087130ad6) (w 0x33408286af0e16 0x13c20080cf0192 0xac021847f0386 0x7c01c801d0026)) (q (w 0x41405b870a809f 0x11fc0e1809d019e 0xe400e804f0086 0x1a5401cc4af003e) (w 0x28843d285d68087 0x1a3c18682cd1052 0xb54153826304da 0x444310404f8026))) (q (q (w 0x149c1988601067a 0x28c19f868e8147 0x1a1c34e84af09ea 0x4da051c01f0d2e) (w 0x48415b8a2100ee 0x27ec2b488e9059a 0x2b7c00f86970d1e 0x218203bc01305aa)) (q (w 0x30600f869705fe 0x1dc06082511441 0x1a3402780d10146 0x106c20e82d50062) (w 0x10c56f80b70832 0x1a74348869b0d2e 0x4c015801f0072 0x102200dc01b095e)))))) (q (q (q (q (q (w 0xe2201cc149055e 0x4c00f801505c6 0x1bfc06786e68087 0x7c00e8723115e) (w 0x8841ce8166809f 0x7203bc1d90432 0x2712021c01f0086 0x5d438f8a7508be)) (q (w 0xae416183588147 0x4c03f807d0026 0x107c05340c391b6 0x97410681470ede) (w 0x28c16f80c30197 0x120c46d89190086 0xac00d8175003e 0x28c01540c38026))) (q (q (w 0x7c051c4830026 0x34410a802e81a3 0x7c00d80c306e6 0x20400940c38ec2) (w 0x34606781f48103 0x1c1420f80cf0731 0x20446d80430ede 0x120c061824d1232)) (q (w 0xac00d8175003e 0x10c04080710026 0x120c46d824d1232 0xac00d8175003e) (w 0x28a040c0c30026 0x1dba051c01f0036 0x120c105876705da 0x28c0178761003e)))) (q (q (q (w 0x2d5c00f801b0102 0x4c0158a4b0026 0x1aa017c01b02ea 0xd3a017c02f0452) (w 0x20341ca82eb039e 0xbc545851510e2 0x4c015801b02ea 0x11fc027868e8103)) (q (w 0x28e1618012809f 0x28c06f839d06bd 0x1aa2061c0130572 0x208c20f80d38fea) (w 0x1aa429786a481b3 0x1abc04c40db8d22 0x1b9c06780c9019a 0x26606c80db021e))) (q (q (w 0xa1c3c8852f0f19 0x7c02780990e76 0xb9c021847f09ea 0xbc0408a4b0186) (w 0x4c015801b02ea 0x1b40128bac8133 0xd14196810d0702 0x2740a480bb029a)) (q (w 0x1acc37f80cf081a 0x1a3c397872b0e4e 0xf24009802b0402 0x4c16a844080db) (w 0x10c06182cd0fea 0x5d401782e71496 0x36e009802b0036 0x15a445382cd1441))))) (q (q (q (q (w 0x36c346826d0aa6 0x292c02183c90186 0x6c0ba802f05ce 0xd1a06dc0130056) (w 0x11fc03680db06d2 0x292c06182e70086 0x6c0ba802f0102 0x26604c80130056)) (q (w 0x1c8c38481051685 0x26439d869901b7 0x292c061847f003e 0xac00d8175005e) (w 0x10c23f826f0026 0xbc52580c305ce 0x4c015801b02ea 0x12ec01980848133))) (q (q (w 0x22ec13083510b3e 0xe741ca817b05ee 0x78453a80af00ca 0x20452580c30132) (w 0x4c015802f08fe 0xe02017c01b02ea 0x2c82019c0c9019a 0x19600980a30572)) (q (w 0xac032801b148d 0x19600982c70026 0x42c06480cd0649 0x20605b81ed0c42) (w 0xb2a042c2b90025 0xac005835f001a 0x21404cc47f0026 0xac051806500fe)))) (q (q (q (w 0x15ac040407f8026 0x8416083468103 0xac03f8241148e 0x196032801b0026) (w 0x232419181250905 0x4c015801f0086 0x1fe009802b0252 0xb1c30581df104d)) (q (w 0x35c05f8483083e 0xac1c480b901aa 0x1fc094801f0026 0x4b203fc0130056) (w 0x10c1c481df0172 0x10e00f86970026 0x77c07240af8252 0x35420f82c70c16))) (q (q (w 0x2e404e80130712 0x23e047847f0712 0xac00f807f015e 0x4c01581290026) (w 0x2e4188869a80ff 0x1b22057c0130056 0xe244b580870b96 0x21e009802b015e)) (q (w 0xa5400080950175 0xf24132856b0a9e 0x1d8423f87830d36 0x21c0c28845065a) (w 0x1b1c3cc8797062e 0xb7c03f87730e7a 0x7c00d82a300ca 0xd6c3b74065805e))))))) (q (q (q (q (q (q (w 0x19400e8013083e 0x118c224407f803e 0x15c03f84870362 0x7c032801d00a6) (w 0xb34005405380d6 0x7420f876f05aa 0x1fe009801f00ca 0x8741108247035d)) (q (w 0x118c1e0846100a2 0x47c03f84870362 0xc02988f904b6 0x19400e80130056) (w 0x146035801f0036 0x14e0d7807d0b4d 0x93402982cd000d 0x107c3b782d504d2))) (q (q (w 0x7400d80130056 0x1440f5801f00ca 0x934029407d805e 0x91c008405384d2) (w 0x7406582168023 0x14c1118007059a 0x122c1d1801104d2 0xac02881eb00fa)) (q (w 0x7c00d80650026 0x34c1434051805e 0x107c23f804f1046 0x1064010801f003a) (w 0x732010c06500a2 0x15c010848b0b7a 0xac00180791396 0x6c032801d0026)))) (q (q (q (w 0xe028847f003e 0x794247887b05b5 0x13e23f802f009e 0x18402788c30131) (w 0x121c23180e71396 0x7404e81cd080a 0x9a4111805108fe 0x8424583a30022)) (q (w 0x7ac00d8065003e 0x4c015802f0006 0x2dec1898026809f 0x122c23183a3009e) (w 0x11fc0018021090e 0xbc009802b00a2 0x7e417285428007 0xc0bc824101e2))) (q (q (w 0x19400d80130056 0xc5c29382968007 0xc010c7250e16 0x19400e802f0036) (w 0x1840334003803e 0x9e0a4814d01f2 0x9c06780bd0881 0x2882027c01f003a)) (q (w 0xb54027805185d2 0x4c015841f0ede 0x13e00f8483003a 0x1dbc12c81d30d21) (w 0x19400f801d017e 0x6b412c805080a7 0x2fc24583a300a6 0x74009802b009e))))) (q (q (q (q (w 0x7c241800300ca 0x14612082bc809f 0x194009802b009e 0x7b2027c01b0006) (w 0x1a84366878901ce 0x41c1b0835280a7 0x72400c80bb0702 0x33c48483c90ad6)) (q (w 0xa1c07287bf0dba 0x660e1801d1046 0x9942b582910001 0x33435787130882) (w 0x100408280cf0192 0xac00c82d5004e 0xb7c00f801d0026 0x3041dd400188fe))) (q (q (w 0x10740008adf0d52 0x74009841f0836 0x31c3894001803e 0x284408280c90d5e) (w 0x245446b4067803a 0xcac196840500ce 0x27424381cd08c6 0x11fc0e180530002)) (q (w 0xac028801d009e 0x6c00180650026 0x1a6a000c02f003e 0x74000800380e2) (w 0x1d72000c065003e 0xbb43b5404f803e 0x402782050ece 0x202027c0130036)))) (q (q (q (w 0x21043d9872b021e 0x14635086cd0f12 0x9406480cd0189 0x1efc36e83c901e6) (w 0x22bc14387d10d52 0xb1c00a841d083e 0x13c23f81c30026 0x243a032c01f005e)) (q (w 0x1efc2cf83c9091e 0x1e3203ec4630f22 0x13617686d5009a 0x70c02682ed0d49) (w 0x1f2026c01f08fe 0x194243804d058e 0x70c009801500a2 0xbc000804f08fe))) (q (q (w 0x10a028c01f0036 0x10e00f8739041e 0x7c009808f0055 0x1f616380e480cb) (w 0x1fe0ea8013083e 0x1f2040c0b70f11 0x75403f8081009a 0x70c028804300ca)) (q (w 0x4c015804f08fe 0xbc00f801b0002 0x13605782b48087 0x61412482c70f95) (w 0x1e0c1328263009a 0x1e5c3cd876108fe 0x10c3b9873d0f32 0x7c00d80010026)))))) (q (q (q (q (q (w 0x96405f4043805e 0xfc1c1831c809b 0x3440c885550b72 0xfe13689091196) (w 0x1da4382871f091e 0x10743b587630d76 0x43b38695009a 0x10c00e802f0036)) (q (w 0xebc0cf404d803e 0x1c4c3fa872c809f 0x1abc01940518f16 0x3cc3e780250ad6) (w 0x70c1e4806d0a4e 0x7c00e8053091e 0x1c8c01f8708804b 0x14424780250d86))) (q (q (w 0x13c00e80530386 0x4021804d08fe 0x9600f801b005e 0x1a3435e85270d1d) (w 0xce00f801d15be 0x13c01987eb0049 0x4026847f00a6 0x10c00e802f0036)) (q (w 0xbc00d8021003e 0x8600f8043003a 0x1da438280451195 0x1ac22286950ece) (w 0x10c00e802f0036 0x9601082df003e 0x4c06782d5004d 0x133420180268067)))) (q (q (q (w 0x9e20c8597114e 0x9c384856915e9 0xac00c80330602 0x11fc00f801d0026) (w 0x229c1078a208033 0xf24060854f0ad2 0x2b7c34886bd0d52 0x107c20d841d0032)) (q (w 0x84009802b0832 0x7c00e847f00a6 0x6c0218025005e 0x99c145830a8033) (w 0x1a3435282dd08ca 0x19c56f86870d22 0x734195832d080a 0x6404e84870916))) (q (q (w 0x9423f81c300a6 0x74017801b0002 0x74001801f0086 0x2eaa000c01f0086) (w 0x1c2c00f801d0792 0x110200cc001001e 0x19ac1648153059e 0x3c00986ff0032)) (q (w 0xb3c2da40198002 0x1fd402f82c902a6 0x740098019019e 0x6600f8001001e) (w 0xf6200dc0ad0001 0x86000800f003e 0xb240a982cf09a5 0x4c00d80190042))))) (q (q (q (q (w 0x79c12940198002 0x8600080130037 0x9600383751465 0xb240a98993059e) (w 0x82013c013003e 0x6423f8027005a 0x4a00cc001003e 0x7c01240278592)) (q (w 0x4c00c802a804b 0x414138870a8033 0x3c00e8149019e 0xbe116801f0002) (w 0xf243e780a10641 0x16d400680070882 0xb3c26987950016 0x7401782c902a6))) (q (q (w 0x6400f8001001e 0x2c82003c0130056 0x841648153059e 0xac000800708fe) (w 0x7c000802d0026 0xf2445f89c2800f 0x2b7c34d868f0cc6 0x4007801d00d6)) (q (w 0x40ce8007003e 0x2e009802b000e 0x4005819d0035 0xb4009802b000e) (w 0x19aa000c001003e 0x1abc38586ff012e 0x52406781050e1a 0x214003c22d002a)))) (q (q (q (w 0x14b4399400b803e 0xb1c392801f002a 0x150a006c0130d9e 0x4cc1cd824116ba) (w 0x4c00f82c300e6 0x1a1200cc1a50002 0x7c00a8681063e 0x8630a80010262)) (q (w 0x84017c6150cf1 0xcdc005800d0032 0x4c01580010262 0x7c0038013058e) (w 0x3600f82928017 0x7c0518a470265 0xbb434240218002 0x5430a867d0d02))) (q (q (w 0x34010802f003e 0x21416380130056 0x7c00580070026 0x152005c0010262) (w 0x1c9439988af0a5e 0x4c0158009003e 0x365ae85a08013 0x1f9c0a681690511)) (q (w 0x16403080790596 0x400f807703ae 0xbe009802b034a 0x401782c30265) (w 0x21400c8009003e 0x4c16380130056 0x22bc26780548013 0x4c015872b0e66)))))))) (q (q (q (q (q (q (w 0xc6410e4019803e 0x3cc231802f93b2 0xb0c09987e700c2 0x400f80130056) (w 0x18c11b83aa807f 0x9cc19380370c5a 0xfc3638793011a 0xbec17e82c30266)) (q (w 0x1f3c18380170192 0x6400a80010fce 0x7c009802b0042 0xa1c267878c802f) (w 0x5400b87890f22 0x240428021003e 0xac00083370016 0xbb43a340178026))) (q (q (w 0x5c39e87430e96 0x4c01580850042 0xcdc004801f002a 0x26a004c0310002) (w 0x1bfc39988af019e 0x5e00f80150002 0x1c400cc33301e5 0x7c00a8001002e)) (q (w 0x1e44199852c8043 0x5400080210f06 0xea40484021803e 0x169c38a8329007a) (w 0x66c0f184c9045e 0x5400084410606 0xde357870d003e 0x122c01b8179005d)))) (q (q (q (w 0x334079882308c6 0x1c43108061019e 0x5c08787e70f9e 0x7c00a80130056) (w 0x36c39d40218042 0x20e2010c01f0042 0x82017c1e3073e 0x400c40218012)) (q (w 0x38c0af83488033 0x91c03480350022 0x400f8a470266 0x1c4426787188023) (w 0x4406c82a90fea 0xcdc009802b0032 0x8400f80150002 0x1c40048017021e))) (q (q (w 0x46004801f002a 0x1cec38481050115 0x7c009802b0022 0xd1c17040118012) (w 0x4c0ee808d0dae 0x24c09980178002 0x2c00880b5003e 0x64c055400b8002)) (q (w 0x4cc00cc00102b6 0x4405a800b0126 0x26000801f0012 0x52005c7dd0635) (w 0x2434d801f0766 0x198a010c0930023 0x845108615002e 0x2d4004868f0d22))))) (q (q (q (q (w 0x6200bc0010022 0x5c0498a210062 0x400880b50012 0x1a008c0270013) (w 0x1e004800f003e 0x1c0a982cf0265 0xac000801f0022 0x25f2003c0090026)) (q (w 0x1c34d8699033a 0x7c00a80130056 0x4c00482d30012 0x91c01a80f6800f) (w 0x9340c34009803e 0x35403c816a8023 0x8c0c7807305e6 0x7c0d2808502c6))) (q (q (w 0x167a00bc0010026 0x400f80830272 0x90410d821c8033 0xbc00c834d03aa) (w 0x1aa436d86848043 0x121c1438823083e 0x840034023803a 0x4c0158001066e)) (q (w 0xac00c80068043 0x5c16c40198026 0xac0008007066e 0x1bc02440278026) (w 0xd6009802b003e 0x1fcc24287f90c31 0x7c00e827f0046 0xac0038337002e)))) (q (q (q (w 0xd400080210026 0x64009802b0336 0x4ca010c019004e 0xcdc01780190252) (w 0x4c01580070002 0x1f8c1d04019803e 0x69c2648a8709e6 0x12dc0fd833b00f6)) (q (w 0x8e000813d02f6 0x4cc0ea812f03f5 0x8e0118001003e 0x7ec19d80ed0331) (w 0x8400c8023004f 0x4c0158001066e 0x5ec1014019800e 0x2d401440218002))) (q (q (w 0x1c00c80238002 0x49c1c480748033 0x25ec0a780a9014a 0x74409f84990366) (w 0xa6000801302fa 0xbe0ea80010379 0x9a453487a5024d 0x4cc0ea802f00ea)) (q (w 0xa60148001003e 0x7c02e81e90931 0x86c0dc40358002 0xde014849903c2) (w 0xcdc0b981bf0331 0x6d4009802b0002 0xd403a803703ee 0xac00083370052)))))) (q (w 0xa600c80070026 0x40e8813f0165 0x4cc01782d8806f 0x1c00c8037003e) (w 0x8c00080130056 0x23800e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,105565330866263),(3,1786042),(4,72846414748452679950131369),(5,8855085740253889880094),(6,1040452472483995821),(7,1581239),(8,1085497266796880017),(9,152),(10,14362820694),(11,1040445325926916271),(12,127008224313441),(13,8080543201279192826009),(14,14362787926),(15,215),(16,102816485335194),(17,119859653705825),(18,8523413688831377244328),(19,69823103877060699522048114),(20,119859653607521),(21,1425561),(22,14362878139),(23,102816619552941),(24,2039991),(25,9187320818050781339679),(26,8486484161441780064425),(27,126456388034735),(28,66499000662484398471634966),(29,124258908258418),(32,8855301948774091194429),(35,1121523315506872434),(37,111611974123661),(45,544748025146276650297196699793),(56,864791190456426527),(58,8486434621845811880075),(66,1499317),(68,10402127894),(79,96218610016391),(81,1499305),(83,927789907588669462),(86,1581243),(90,136903828775026),(101,9150512902145244323871),(127,1116994972639232031),(129,71032915262005098922950770),(144,131954281414686),(146,986391134678147211),(149,614090803558139187331616596134),(151,1040445325121503367),(152,105563586183232),(162,1058456975187476648),(169,869290946961055897),(170,129208120270962),(172,124809335431282),(177,102816619585650),(181,94018043199622),(183,124804368777350),(185,92918531571846),(187,1017928977057505394),(204,932341891634372743),(206,869290945887281182),(208,129757070663794),(209,8670987648018593210482),(216,927841584702742610),(220,1058448728514699406),(224,616563659883116681634249392217),(229,8338874179505261527154),(238,16711909490),(247,1017933924591100018),(253,842269348122902642),(257,842269348861263986),(259,842273747041992818),(260,9150666050927229567024),(264,8671005662966522962093),(266,1117005963795816528),(274,136904365981810),(275,842259452384034912),(289,102816619380850),(297,986390583445758096),(300,927841584635174935),(301,120409006768272),(309,14765432946),(315,72845455288060222754848910),(317,71031291772857637833588850),(327,8117288054694580789395),(344,1085496718316134569),(399,544997683829071937),(411,14631420018),(419,136903761952921),(421,810744701695393960),(427,16175161520),(430,130304208887976),(440,8670956114573656211590),(441,131955220938833),(473,136345952116766),(485,15839486155),(544,819754099772031030),(588,15705358563),(615,66528037625944),(657,1117005963795832919),(723,8633913992245169733770),(731,8120967256),(760,8633913992795529773222),(793,98968060395688),(854,134156526633137),(970,98967590600800),(1087,9150548929847785488473),(1118,963883582505574547),(1126,6715317457154812338207),(1127,1058442681200550027),(1156,47832447049742),(1158,792729753094414482),(1162,14764941400),(1170,819707914578288666),(1199,15772385453),(1203,72846414644858892733243558),(1239,1022419930287661190),(1303,824256600088977543),(1315,1117025214175502509),(1345,788221753809838223),(1396,1116991675178483832),(1401,16175038637),(1405,124806650757288),(1424,113261778665640),(1430,391845606865494045),(1464,7600896313666772066335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6e403d89af04f5 0x15a4104403d8932 0x66412382230d5a 0xf40d180b502e6) (w 0xcdc011803500ea 0x400380190052 0x7ea00cc0130056 0xa40008019000a)) (q (w 0x66009802b000e 0x2332011c0010405 0x1a6c3c18007002e 0x4c0158001066e) (w 0xa600f80190ee6 0x1c2c06780890041 0x1c0008337002e 0x7c3b980130056))) (q (q (w 0x4ba00bc0190d36 0x8c3ca822703aa 0x1c009802b002e 0xa400083370032) (w 0x4c0158029004e 0x5e0008337000e 0x2492010c03500e1 0x8c3ca80f9005e)) (q (w 0xdc00f87730d36 0x84009802b000e 0x4c015869b002e 0x7c00c8773000e) (w 0x4c2003c007015a 0x1c1200bc001060e 0x11fc042869516e2 0x66003801f002a)))) (q (q (q (w 0x1484008c1a10021 0x1c009802b0002 0x4c015824d0696 0x8e57d80248043) (w 0x10418f80ff0d51 0x540008131002e 0x94c0108017803e 0x6600c80070026)) (q (w 0x11c0ee8473068d 0x1c00c80010026 0x27c08185f08033 0x7c0bc819b048a) (w 0x11fc009802b0002 0x643b04021800e 0x11fc00982530042 0x11d41354019800e))) (q (q (w 0x1c00c8001004b 0xac23a800c804f 0x11fc01180070026 0x3600c8027000e) (w 0x5438289090241 0x184003847f003e 0x16c48681408053 0x16841ae801302a2)) (q (w 0x7f40ff821d0052 0x11d457985a106ba 0x3400380130056 0x9c003847f0046) (w 0xac4095400d8032 0x11fc000801f02aa 0x4c015819b000e 0x15c0ac84608047))))) (q (q (q (q (w 0xa42d38221023e 0x84051800108ea 0x7c004812b0032 0x66c011800708fe) (w 0xb5400680130056 0xea004c013001a 0x2bec319814508b6 0xf2c284400d8002)) (q (w 0x21400681d90a3a 0x6600380130056 0x1aa2010c5230071 0x62005c0210016) (w 0xd5a00cc0130586 0x34009802b048e 0x96c23a826b12be 0x50a010c0070002))) (q (q (w 0x117c1b8804b0162 0x5400982590016 0x11fc12d8019003e 0x107c48a4023800e) (w 0x13fc2d040278d52 0x2c002845b0396 0x5401382590046 0x257c0068019003e)) (q (w 0x412d847504d6 0x1d84003847f0042 0x42002c00708fe 0x4c01580010a2a) (w 0x844015400b800e 0x5a008c0070026 0x1c2a005c0050016 0x1c9434d8679165a)))) (q (q (q (w 0x6400f80150016 0x400680250017 0x2400c8011000e 0x54408d828e802f) (w 0x233c0b9800b08ea 0x1400b8245013e 0x1600380130056 0xb34006400b8062)) (q (w 0x1c009801105aa 0x1600480050016 0x8541b98a471641 0x11fc00a80130056) (w 0xae4004801f000e 0x1d9a005c0130586 0x36004800708fe 0x7c574887f0b6d))) (q (q (w 0x9dc54189668023 0x133c3b54017847e 0x85420f83a3002e 0x5400680110ede) (w 0x12640f7801f08fe 0xac161800b000e 0x4c00480050572 0x1c23f87610002)) (q (w 0x11fc06580148017 0xecc005801f000e 0x54001801f002a 0xb1c005c00b003e) (w 0xf04112400d8026 0x400981c10362 0x3424c8015088a 0x1c23f8005003e)))))) (q (q (q (w 0x81a002c00b0012 0x5bc0b5817708ba 0x22f412140098002 0x58c0928a2f0012) (w 0x4c0158001003e 0x32a000c00708fe 0x7c00e800708fe 0x72004c0050002)) (q (w 0x4004801f0766 0x400e8003000a 0xaa001c01f000a 0x400e80130066) (w 0x1c23f8705003e 0x1a5400280030002 0xaa000c00708fe 0x400380130036))) (q (q (w 0x21fc06780a68007 0x54c0ce82cf0882 0x11fc009802b0592 0x3c00f801d000e) (w 0x4c16980030002 0x7c000802d0002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1129,Z2174,Z3773⟩,⟨Z380,Z1274,(R u127 (R u111 Z2425 111) 127),Z3957⟩,⟨Z622,Z1512,Z2733,Z4035⟩,⟨(R u82 Z914 82),(R u34 Z1918 34),(R u126 Z3010 126),Z4122⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),Z2230,Z3901⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2557 18) 34),(R Z3975 u79 79)⟩,⟨Z654,(R u98 Z1739 98),(R u126 Z2794 126),Z4054⟩,⟨Z953,(R Z2007 u119 119),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4142⟩⟩,⟨⟨(R u1 Z206 1),Z1212,(R Z2274 u112 112),Z3921⟩,⟨Z519,(R u92 Z1427 92),Z2636,Z3996⟩,⟨(R Z721 u94 94),Z1799,(R (R Z2907 u119 119) u128 128),Z4072⟩,⟨(R u82 Z1009 82),Z2064,Z3446,Z4162⟩⟩,⟨⟨Z300,Z1234,(R Z2327 u125 125),Z3938⟩,⟨(R Z559 u79 79),Z1452,Z2681,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,(R (R Z2961 u123 123) u125 125),(R (R Z4105 u39 39) u112 112)⟩,⟨Z1064,(R u34 Z2122 34),Z3641,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3817⟩,⟨Z403,Z1283,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R Z3962 u79 79)⟩,⟨Z631,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2750 u119 119) u125 125),Z4040⟩,⟨Z924,(R u98 Z1937 98),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),Z4127⟩⟩,⟨⟨(R u65 Z127 65),Z1186,Z2240,Z3907⟩,⟨(R u65 Z450 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),(R Z3979 u79 79)⟩,⟨(R Z667 u79 79),Z1746,Z2859,Z4058⟩,⟨Z963,Z2028,Z3319,Z4146⟩⟩,⟨⟨(R u65 Z225 65),Z1216,Z2294,Z3925⟩,⟨Z525,(R u92 Z1432 92),(R (R Z2645 u119 119) u123 123),(R Z4000 u112 112)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u34 Z1810 34),Z2912,Z4076⟩,⟨Z1023,Z2076,Z3495,Z1023⟩⟩,⟨⟨Z314,Z1242,Z2333,Z3943⟩,⟨(R Z564 u79 79),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2692,(R Z4022 u39 39)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,Z2965,(R Z4109 u39 39)⟩,⟨Z1072,(R u34 Z2132 34),Z3661,Z1072⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u111 Z2207 111),Z3854⟩,⟨(R u1 Z411 1),Z1288,Z2511,(R Z3966 u79 79)⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z4044⟩,⟨Z937,(R u98 Z1949 98),(R u92 Z3112 92),Z4131⟩⟩,⟨⟨Z139,Z1191,Z2253,Z3912⟩,⟨Z486,(R u92 Z1375 92),Z2598,Z3984⟩,⟨Z681,(R Z1769 u39 39),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4062⟩,⟨Z970,Z2040,Z3327,Z4150⟩⟩,⟨⟨(R u65 Z233 65),Z1223,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3930⟩,⟨Z532,(R u92 Z1438 92),Z2655,Z4007⟩,⟨Z814,(R u98 Z1827 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4083⟩,⟨Z1038,Z2086,Z3553,Z1038⟩⟩,⟨⟨Z330,Z1256,(R u126 Z2361 126),Z3947⟩,⟨(R u92 Z597 92),Z1490,Z2697,Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R Z2991 u62 62),Z4114⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3690,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1177 u95 95) u119 119),Z2223,Z3896⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R Z2537 u97 97),(R Z3971 u79 79)⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2783,Z4048⟩,⟨Z949,Z1991,(R u126 Z3220 126),(R Z4136 u112 112)⟩⟩,⟨⟨(R Z188 u66 66),Z1200,Z2265,Z3916⟩,⟨Z512,(R u92 Z1423 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3988⟩,⟨Z704,Z1789,Z2897,Z4068⟩,⟨(R u82 Z997 82),Z2047,Z3422,Z4156⟩⟩,⟨⟨Z275,Z1227,Z2309,Z3934⟩,⟨Z547,(R u92 Z1442 92),Z2671,Z4011⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1839 98),Z2947,Z4097⟩,⟨Z1053,Z2109,Z3632,Z1053⟩⟩,⟨⟨Z342,Z1265,(R u126 Z2375 126),(R Z3952 u112 112)⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4030⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u126 Z2997 126),Z4118⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3706,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1130,Z2179,Z3774⟩,⟨Z388,Z1277,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3958⟩,⟨Z626,(R Z1525 u62 62),Z2745,Z4036⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z3015,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2233,Z3902⟩,⟨(R u65 Z446 65),Z1341,(R u34 (R u18 Z2560 18) 34),(R Z3976 u79 79)⟩,⟨Z663,(R u98 Z1740 98),Z2795,Z4055⟩,⟨Z960,Z2011,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4143⟩⟩,⟨⟨(R u1 Z207 1),Z1213,(R Z2275 u112 112),Z3922⟩,⟨Z521,(R u92 Z1428 92),(R (R Z2641 u119 119) u123 123),Z3997⟩,⟨(R Z722 u94 94),(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z4073⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2065,Z3449,Z4163⟩⟩,⟨⟨Z302,Z1235,Z2329,(R Z3940 u79 79)⟩,⟨(R Z560 u79 79),Z1453,Z2682,Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,(R Z2962 u123 123),(R Z4106 u39 39)⟩,⟨Z1065,(R u34 Z2125 34),Z3642,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3823⟩,⟨Z404,Z1285,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3963 u79 79)⟩,⟨Z632,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),(R (R Z2752 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨Z926,(R u98 Z1938 98),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),Z4128⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2241,Z3908⟩,⟨(R u65 Z452 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),Z3981⟩,⟨(R Z668 u79 79),Z1754,Z2872,Z4059⟩,⟨Z964,Z2029,Z3321,Z4147⟩⟩,⟨⟨(R u65 Z227 65),Z1217,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3926⟩,⟨Z529,(R u92 Z1433 92),(R (R Z2646 u119 119) u123 123),Z4004⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u34 Z1811 34),Z2921,Z4077⟩,⟨Z1025,Z2077,Z3496,Z1025⟩⟩,⟨⟨Z317,Z1247,Z2342,Z3944⟩,⟨Z565,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2693,Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,Z2968,(R Z4110 u39 39)⟩,⟨Z1074,(R u34 Z2134 34),Z3665,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1158,(R u111 Z2209 111),Z3866⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2512,(R Z3967 u79 79)⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R Z2779 u62 62),Z4045⟩,⟨Z938,(R u98 Z1950 98),(R u92 Z3113 92),(R Z4133 u112 112)⟩⟩,⟨⟨Z172,Z1192,Z2257,Z3913⟩,⟨Z497,Z1381,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3985⟩,⟨(R (R Z694 u16 16) u142 142),Z1778,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4063⟩,⟨(R u18 Z971 18),Z2041,Z3328,Z4153⟩⟩,⟨⟨(R u65 Z237 65),Z1224,(R u111 Z2303 111),(R Z3931 u112 112)⟩,⟨Z534,(R u92 Z1439 92),Z2656,Z4008⟩,⟨Z815,(R u98 Z1828 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4085 u112 112)⟩,⟨Z1039,Z2088,Z3559,Z1039⟩⟩,⟨⟨Z332,Z1259,(R u126 Z2363 126),(R Z3949 u39 39)⟩,⟨(R u92 Z608 92),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2699,Z4027⟩,⟨(R u82 Z901 82),(R Z1900 u97 97),(R u126 Z2992 126),(R Z4115 u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3691,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1178 u119 119),Z2224,(R Z3897 u79 79)⟩,⟨(R u1 Z424 1),(R u92 (R u82 Z1316 82) 92),(R Z2538 u97 97),(R (R Z3972 u79 79) u112 112)⟩,⟨Z651,(R u98 Z1735 98),(R u126 Z2787 126),Z4050⟩,⟨Z950,(R u111 Z1993 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4137 u112 112)⟩⟩,⟨⟨(R Z191 u66 66),Z1202,Z2269,Z3918⟩,⟨Z513,(R u92 Z1424 92),Z2623,(R Z3993 u39 39)⟩,⟨Z706,Z1791,Z2898,Z4069⟩,⟨(R u92 (R u82 Z998 82) 92),Z2053,Z3427,Z4158⟩⟩,⟨⟨Z287,Z1228,(R u111 Z2313 111),Z3935⟩,⟨Z548,(R u92 Z1444 92),Z2678,Z4012⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1841 98),Z2948,Z4099⟩,⟨Z1057,(R Z2112 u97 97),Z3633,Z1057⟩⟩,⟨⟨Z345,Z1267,(R Z2377 u112 112),Z3953⟩,⟨Z619,Z1501,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4031⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R u126 Z2998 126),Z4119⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3745,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1132,Z2185,Z3799⟩,⟨Z401,Z1280,Z2446,Z3959⟩,⟨Z628,Z1606,(R (R Z2747 u119 119) u125 125),(R Z4038 u39 39)⟩,⟨Z917,(R u98 Z1932 98),Z3071,Z4125⟩⟩,⟨⟨(R u65 Z125 65),Z1184,Z2235,Z3903⟩,⟨(R u65 Z447 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),(R Z3977 u79 79)⟩,⟨Z664,(R u98 Z1742 98),(R u126 Z2799 126),(R Z4056 u112 112)⟩,⟨Z961,Z2025,Z3317,Z4144⟩⟩,⟨⟨(R u1 Z211 1),Z1214,Z2276,Z3923⟩,⟨Z522,(R u92 Z1429 92),(R (R Z2642 u119 119) u123 123),Z3998⟩,⟨(R Z723 u94 94),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z4074⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2067,Z3488,Z4165⟩⟩,⟨⟨Z305,Z1236,Z2330,Z3941⟩,⟨(R Z561 u79 79),Z1455,Z2690,Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1874 u39 39),(R Z2963 u125 125),(R Z4107 u39 39)⟩,⟨Z1069,(R u34 Z2128 34),Z3644,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3848⟩,⟨Z405,Z1286,Z2488,(R Z3964 u79 79)⟩,⟨Z633,(R u92 Z1649 92),Z2753,Z4042⟩,⟨Z934,(R u98 Z1942 98),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z4129⟩⟩,⟨⟨(R u65 Z129 65),Z1189,Z2242,(R Z3909 u112 112)⟩,⟨Z455,(R u92 Z1369 92),(R u98 (R u82 Z2587 82) 98),Z3982⟩,⟨(R Z670 u79 79),Z1766,Z2875,Z4060⟩,⟨Z966,Z2031,Z3323,Z4148⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3928 u39 39)⟩,⟨Z530,(R u92 Z1436 92),Z2647,Z4005⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u34 Z1813 34),Z2922,(R Z4079 u39 39)⟩,⟨Z1027,Z2080,Z3498,Z1027⟩⟩,⟨⟨(R Z323 u39 39),Z1248,Z2344,Z3945⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2695,Z4024⟩,⟨(R u82 (R u65 Z864 65) 82),Z1892,Z2969,(R Z4111 u39 39)⟩,⟨Z1076,(R u98 Z2145 98),Z3666,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1167,(R u111 Z2214 111),Z3868⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2513,(R (R Z3969 u39 39) u79 79)⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),(R u126 Z2781 126),Z4046⟩,⟨Z940,(R u111 Z1986 111),(R u92 Z3117 92),(R Z4134 u112 112)⟩⟩,⟨⟨Z176,Z1197,Z2258,Z3914⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3986⟩,⟨(R (R Z695 u16 16) u142 142),Z1780,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4065⟩,⟨(R u18 Z982 18),Z2043,Z3385,Z4154⟩⟩,⟨⟨(R u65 Z238 65),Z1225,(R u111 Z2304 111),Z3932⟩,⟨Z541,(R u92 Z1440 92),Z2665,Z4009⟩,⟨Z817,(R u98 Z1836 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4093⟩,⟨Z1051,Z2093,Z3602,Z1051⟩⟩,⟨⟨Z333,Z1262,(R u126 Z2365 126),Z3950⟩,⟨(R u92 Z610 92),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2700,Z4028⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),Z2994,Z4116⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3697,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),Z2228,Z3899⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),(R Z2539 u97 97),(R Z3973 u79 79)⟩,⟨Z652,(R u98 Z1736 98),(R u126 Z2788 126),Z4051⟩,⟨Z951,(R u111 Z1999 111),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4138 u112 112)⟩⟩,⟨⟨Z194,Z1210,(R Z2271 u112 112),(R Z3919 u79 79)⟩,⟨Z517,(R u92 Z1425 92),Z2624,(R Z3994 u39 39)⟩,⟨(R Z718 u94 94),Z1792,Z2901,(R Z4070 u112 112)⟩,⟨(R u82 Z1000 82),Z2056,Z3428,Z4159⟩⟩,⟨⟨(R Z296 u66 66),Z1229,(R u111 Z2315 111),Z3936⟩,⟨Z554,(R u92 Z1446 92),Z2679,Z4013⟩,⟨(R (R Z827 u79 79) u112 112),Z1850,(R (R Z2959 u123 123) u125 125),(R Z4103 u39 39)⟩,⟨Z1058,Z2117,Z3635,Z1058⟩⟩,⟨⟨(R Z348 u79 79),Z1268,(R u127 (R u111 Z2420 111) 127),Z3955⟩,⟨Z620,Z1502,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4032⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R u126 Z3003 126),Z4120⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3756,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1135,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3813⟩,⟨Z402,Z1282,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3961 u79 79)⟩,⟨Z630,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨Z922,(R u98 Z1936 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4126⟩⟩,⟨⟨(R u65 Z126 65),Z1185,Z2236,(R Z3906 u39 39)⟩,⟨(R u65 Z449 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),(R Z3978 u79 79)⟩,⟨(R Z666 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z4057⟩,⟨Z962,Z2026,Z3318,Z4145⟩⟩,⟨⟨(R u1 Z212 1),Z1215,Z2283,Z3924⟩,⟨Z524,(R u92 Z1430 92),(R Z2643 u119 119),(R Z3999 u112 112)⟩,⟨Z735,(R u34 Z1802 34),(R Z2911 u128 128),Z4075⟩,⟨(R u82 Z1012 82),Z2070,Z3493,(R u82 Z1012 82)⟩⟩,⟨⟨Z308,Z1239,Z2331,Z3942⟩,⟨(R Z563 u79 79),Z1464,Z2691,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1875 u39 39),(R (R Z2964 u123 123) u125 125),(R Z4108 u39 39)⟩,⟨Z1070,(R u34 Z2131 34),Z3651,Z1070⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u111 Z2197 111),Z3849⟩,⟨(R u1 Z408 1),Z1287,Z2499,(R Z3965 u79 79)⟩,⟨Z634,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2757,Z4043⟩,⟨Z935,(R u98 Z1948 98),Z3111,Z4130⟩⟩,⟨⟨(R u65 Z130 65),Z1190,Z2252,Z3911⟩,⟨(R Z484 u2 2),(R u92 Z1370 92),Z2594,Z3983⟩,⟨Z671,(R Z1768 u39 39),Z2878,Z4061⟩,⟨Z967,(R Z2034 u39 39),Z3325,Z4149⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3929⟩,⟨Z531,(R u92 Z1437 92),Z2652,Z4006⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1826 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4081⟩,⟨Z1037,Z2083,Z3505,Z1037⟩⟩,⟨⟨Z329,Z1251,(R Z2354 u62 62),Z3946⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2696,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,(R Z2990 u62 62),(R Z4112 u39 39)⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3670,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R Z2220 u123 123),Z3895⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2525,(R Z3970 u79 79)⟩,⟨Z644,(R u34 (R u1 Z1669 1) 34),Z2782,Z4047⟩,⟨Z948,(R u111 Z1989 111),(R (R Z3118 u123 123) u128 128),(R Z4135 u112 112)⟩⟩,⟨⟨Z185,Z1199,Z2259,Z3915⟩,⟨(R Z510 u66 66),(R u92 Z1421 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3987⟩,⟨Z701,Z1781,(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4067 u39 39)⟩,⟨(R u18 Z983 18),Z2044,Z3412,Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R u111 Z2306 111),Z3933⟩,⟨Z546,(R u92 Z1441 92),Z2670,Z4010⟩,⟨Z820,(R u98 Z1837 98),Z2946,Z4095⟩,⟨Z1052,Z2106,Z3613,Z1052⟩⟩,⟨⟨Z336,Z1264,(R u126 Z2374 126),Z3951⟩,⟨Z613,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4029⟩,⟨(R u82 Z903 82),Z1905,Z2995,Z4117⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3704,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),Z2229,Z3900⟩,⟨(R u65 Z440 65),(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2551 18) 34),(R Z3974 u79 79)⟩,⟨Z653,(R u98 Z1737 98),(R u126 Z2793 126),(R Z4053 u39 39)⟩,⟨Z952,(R u111 Z2002 111),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1211,(R Z2272 u112 112),Z3920⟩,⟨Z518,(R u92 Z1426 92),Z2630,Z3995⟩,⟨(R Z720 u94 94),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),Z4071⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2059 u112 112),Z3445,Z4160⟩⟩,⟨⟨(R Z298 u66 66),Z1231,(R u111 Z2317 111),Z3937⟩,⟨Z558,Z1447,Z2680,Z4014⟩,⟨(R (R Z828 u79 79) u112 112),Z1852,(R (R Z2960 u123 123) u125 125),(R Z4104 u39 39)⟩,⟨Z1063,(R u34 Z2119 34),Z3639,Z1063⟩⟩,⟨⟨Z353,Z1273,(R u127 (R u111 Z2422 111) 127),Z3956⟩,⟨Z621,Z1503,Z2732,Z4034⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),(R u126 Z3004 126),Z4121⟩,⟨(R u82 Z1121 82),Z2170,Z3765,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
