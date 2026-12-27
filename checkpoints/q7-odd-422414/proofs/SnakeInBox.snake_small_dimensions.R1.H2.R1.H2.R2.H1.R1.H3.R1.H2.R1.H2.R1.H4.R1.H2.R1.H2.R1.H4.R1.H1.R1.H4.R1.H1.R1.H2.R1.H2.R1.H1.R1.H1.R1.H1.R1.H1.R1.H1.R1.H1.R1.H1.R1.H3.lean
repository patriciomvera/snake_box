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
private def s1632550 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 134156727894226) (lf 9518817198302440800262)) (node (lf 10403111059) (lf 680003) (lf 3408183) (lf 10403111059)) (node (lf 106113677893785) (lf 14564368595) (lf 131951596797976) (lf 106113677893785)) (node (lf 8633913991695749628042) (lf 1876195) (lf 133053792796736) (lf 8633913991695749628042))) (node (node (lf 13356032135) (lf 35737953558581) (lf 136905641238745) (lf 13356032135)) (node (lf 47832447000599) (lf 4899528713) (lf 3408215) (lf 47832447000599)) (node (lf 1417385) (lf 14430134423) (lf 16643981342) (lf 1417385)) (node (lf 96218744414351) (lf 132506789404873) (lf 1876064) (lf 96218744414351))) (node (node (lf 11476885643) (lf 136902151184565) (lf 991297) (lf 11476885643)) (node (lf 119307817394325) (lf 7315497035) (lf 3309929) (lf 119307817394325)) (node (lf 127005875364007) (lf 1558296054712582170) (lf 16644333688) (lf 127005875364007)) (node (lf 132503030849681) (lf 129207851638955) (lf 136355683172466) (lf 132503030849681))) (node (node (lf 113811198697607) (lf 12550815898) (lf 3490073) (lf 113811198697607)) (node (lf 981870491076804746) (lf 114912858284177) (lf 3383707) (lf 981870491076804746)) (node (lf 8560118009301034123400) (lf 1794255) (lf 13825949754) (lf 8560118009301034123400)) (node (lf 133602945179827) (lf 1974385) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 2007157) (lf 1204363)) (node (lf 14161240211) (lf 1745097) (lf 3522871) (lf 14161240211)) (node (lf 105563922071704) (lf 16443449557) (lf 105563585773596) (lf 105563922071704)) (node (lf 11611234445) (lf 1612345848116297766) (lf 1687648) (lf 11611234445))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 136905574121656) (lf 110511187435657)) (node (lf 100615582834835) (lf 15638012103) (lf 3539287) (lf 100615582834835)) (node (lf 1876141) (lf 53332287348761) (lf 12885426211) (lf 1876141)) (node (lf 96218677297294) (lf 136905372803273) (lf 16241279072) (lf 96218677297294))) (node (node (lf 24740957921293) (lf 136902151184537) (lf 3162371) (lf 24740957921293)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3539307) (lf 7969822186296669536392)) (node (lf 8486322021408760414342) (lf 121510733439131) (lf 131953073193006) (lf 8486322021408760414342)) (node (lf 106114751733905) (lf 129207784521898) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114909770817679) (lf 35738222026781) (lf 3473695) (lf 114909770817679)) (node (lf 121506840682637) (lf 941365585509941392) (lf 13825605648) (lf 121506840682637)) (node (lf 58827831894059) (lf 1585320401323098192) (lf 131953878499386) (lf 58827831894059)) (node (lf 133602945163411) (lf 132507057660081) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 4764803079) (lf 101717107957927) (lf 16443662549) (lf 4764803079)) (node (lf 99516339658901) (lf 125358554317000) (lf 3506491) (lf 99516339658901)) (node (lf 811043) (lf 16443416725) (lf 136349911810076) (lf 811043)) (node (lf 15906218125) (lf 127008828350631) (lf 15369683030) (lf 15906218125))) (node (node (lf 1812062219) (lf 136901614297269) (lf 16443613405) (lf 1812062219)) (node (lf 118209782145159) (lf 15638012041) (lf 3318163) (lf 118209782145159)) (node (lf 30239724216359) (lf 136903762043081) (lf 14631067738) (lf 30239724216359)) (node (lf 35737416622097) (lf 8855486620552901755048) (lf 16242221170) (lf 35737416622097))) (node (node (lf 918828891648401546) (lf 9150449853405299277976) (lf 3449251) (lf 918828891648401546)) (node (lf 32437673631771) (lf 14027448523) (lf 3424627) (lf 32437673631771)) (node (lf 11879653543) (lf 53332555816989) (lf 117659958689846) (lf 11879653543)) (node (lf 7084346957107568115856) (lf 132507057873101) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 7674638256168252850316) (lf 1441187618913452080) (lf 3195173) (lf 7674638256168252850316)) (node (lf 990878240020267148) (lf 63228026216531) (lf 10200793112) (lf 990878240020267148)) (node (lf 129205167038635) (lf 133606435250403) (lf 117660629778496) (lf 129205167038635)) (node (lf 8929043885775664726162) (lf 132506722107568) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 136905641074869) (lf 10134610055)) (node (lf 954862087519248530) (lf 127008023109831) (lf 3178821) (lf 954862087519248530)) (node (lf 1859747) (lf 1540279456911376406) (lf 14362001438) (lf 1859747)) (node (lf 1360113478899417102) (lf 127008761233574) (lf 14630518874) (lf 1360113478899417102))) (node (node (lf 13624254603) (lf 101717107875993) (lf 1933532) (lf 13624254603)) (node (lf 10330573028832560988180) (lf 129206509478091) (lf 3424615) (lf 10330573028832560988180)) (node (lf 100617059377319) (lf 977398781112287384) (lf 15436374118) (lf 100617059377319)) (node (lf 106114751783081) (lf 1630361895557480490) (lf 131957099724906) (lf 106114751783081))) (node (node (lf 25840603750411) (lf 1414162721943142426) (lf 3211529) (lf 25840603750411)) (node (lf 102814874558611) (lf 1712209) (lf 3449251) (lf 102814874558611)) (node (lf 12416589993) (lf 14832803997) (lf 126456051843126) (lf 12416589993)) (node (lf 32439284424723) (lf 16175177901) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 5570453523) (lf 106115221553312) (lf 3440943) (lf 5570453523)) (node (lf 157232243359758) (lf 981902380739747986) (lf 117657945423896) (lf 157232243359758)) (node (lf 129205167022219) (lf 827491) (lf 15369502784) (lf 129205167022219)) (node (lf 3825639475) (lf 1666395641519685682) (lf 3825639475) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 134156727894194) (lf 1138823)) (node (lf 12013723795) (lf 811075) (lf 3424567) (lf 12013723795)) (node (lf 106113677893777) (lf 14832804051) (lf 136349643374616) (lf 106113677893777)) (node (lf 1417261) (lf 1908965) (lf 136352327729216) (lf 1417261))) (node (node (lf 40133852274697) (lf 31339772813337) (lf 136905641238713) (lf 40133852274697)) (node (lf 30238650327059) (lf 5436416009) (lf 3424599) (lf 30238650327059)) (node (lf 1482921) (lf 972895731106496662) (lf 11678277678) (lf 1482921)) (node (lf 96768768688294) (lf 132506789404841) (lf 15435874400) (lf 96768768688294))) (node (node (lf 13624369291) (lf 136901614280857) (lf 925793) (lf 13624369291)) (node (lf 119309428072601) (lf 14832738507) (lf 3391851) (lf 119309428072601)) (node (lf 127005875298439) (lf 14832853203) (lf 105564793733166) (lf 127005875298439)) (node (lf 106114751766673) (lf 129758144512202) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 927820697673220230) (lf 12550750362) (lf 3359007) (lf 927820697673220230)) (node (lf 981886983751221386) (lf 132505178595473) (lf 83572547584016) (lf 981886983751221386)) (node (lf 1400875) (lf 1761487) (lf 119859250413626) (lf 1400875)) (node (lf 133603213615283) (lf 7584194665) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 13724918087123332661300) (lf 1335435)) (node (lf 14161436819) (lf 1745101) (lf 3211577) (lf 14161436819)) (node (lf 105563922071696) (lf 14564368533) (lf 119857237147676) (lf 105563922071696)) (node (lf 15906218155) (lf 1612345298024710182) (lf 16107815024) (lf 15906218155))) (node (node (lf 900812294115631238) (lf 94300641436780481642561560) (lf 136905573990584) (lf 900812294115631238)) (node (lf 100615582834823) (lf 14564335817) (lf 3391835) (lf 100615582834823)) (node (lf 1876149) (lf 66526426882073) (lf 12886237248) (lf 1876149)) (node (lf 1450033) (lf 136905372803241) (lf 16643981408) (lf 1450033))) (node (node (lf 112710479093899) (lf 136901614182553) (lf 3195139) (lf 112710479093899)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3342701) (lf 7969822190145161576584)) (node (lf 3825606697) (lf 121510733373595) (lf 136351119769646) (lf 3825606697)) (node (lf 132504104607913) (lf 1941613) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 97317584773257) (lf 33539064504349) (lf 3490079) (lf 97317584773257)) (node (lf 8117288054694580748428) (lf 1080978823225868432) (lf 9664462864) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 1859683) (lf 136351925076026) (lf 102816082665643)) (node (lf 133603213598867) (lf 132506990739664) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 4765048839) (lf 101717107957911) (lf 16443662517) (lf 4765048839)) (node (lf 117108525703317) (lf 1630279) (lf 3522875) (lf 117108525703317)) (node (lf 1368227) (lf 1761367) (lf 12214255646) (lf 1368227)) (node (lf 1062946280693907596) (lf 127558852821190) (lf 126458199326806) (lf 1062946280693907596))) (node (node (lf 80396297311661228071944203) (lf 106115288719529) (lf 16376496348) (lf 80396297311661228071944203)) (node (lf 819738705199775878) (lf 1663051) (lf 3375457) (lf 819738705199775878)) (node (lf 30239724199943) (lf 136903762043033) (lf 786467) (lf 30239724199943)) (node (lf 62125695688721) (lf 9150634525732254580904) (lf 16644874360) (lf 62125695688721))) (node (node (lf 918828892453707914) (lf 1531963) (lf 3482023) (lf 918828892453707914)) (node (lf 50029859676187) (lf 114912858267791) (lf 3506547) (lf 50029859676187)) (node (lf 12416524455) (lf 14832853205) (lf 119858981978166) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 15906726093) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850312) (lf 12953518256) (lf 3309861) (lf 7674638256168252850312)) (node (lf 990879889489035404) (lf 50033618214931) (lf 100065759117336) (lf 990879889489035404)) (node (lf 102816082649227) (lf 1053968771944571042) (lf 119859653066816) (lf 102816082649227)) (node (lf 8929061900174174208146) (lf 1990771) (lf 8929061900174174208146) (lf 8929061900174174208146)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 16443416757) (lf 11208351879)) (node (lf 1237015) (lf 1035941177416278150) (lf 3293509) (lf 1237015)) (node (lf 10773348927599370633250) (lf 1540278906820018198) (lf 786462) (lf 10773348927599370633250)) (node (lf 1360113478899384334) (lf 1908841) (lf 131956025983066) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 136901614297257) (lf 16376496348) (lf 10403045515)) (node (lf 10330573028832560988168) (lf 129207314784459) (lf 3457383) (lf 10330573028832560988168)) (node (lf 100616656707719) (lf 1117012018828214424) (lf 15704809578) (lf 100616656707719)) (node (lf 132503030849705) (lf 130307900334283) (lf 136355146301546) (lf 132503030849705))) (node (node (lf 25840603750407) (lf 102816351084699) (lf 3457291) (lf 25840603750407)) (node (lf 102814874558603) (lf 132505178595533) (lf 3187075) (lf 102814874558603)) (node (lf 15637815465) (lf 14832738461) (lf 131953610063926) (lf 15637815465)) (node (lf 63225878470707) (lf 132507057627309) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10134659219) (lf 106115221553312) (lf 3457327) (lf 10134659219)) (node (lf 157232243326990) (lf 1089990970819895442) (lf 119856968712216) (lf 157232243326990)) (node (lf 6862972516324592599178) (lf 860261) (lf 126456722931776) (lf 6862972516324592599178)) (node (lf 3557187605) (lf 1666395090623021106) (lf 3557187605) (lf 3557187605))))) (node (node (node (node (lf 1204359) (lf 1098979476296319124) (lf 134156727763122) (lf 1204359)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 3473719) (lf 14161207443)) (node (lf 106113677861009) (lf 16443416787) (lf 10940022812) (lf 106113677861009)) (node (lf 3288703019) (lf 1941733) (lf 786499) (lf 3288703019))) (node (node (lf 9740205152083120300038) (lf 35737953558569) (lf 136905641107641) (lf 9740205152083120300038)) (node (lf 30238650327047) (lf 14027399367) (lf 3473751) (lf 30238650327047)) (node (lf 1876137) (lf 1777753) (lf 12215148598) (lf 1876137)) (node (lf 96768768688270) (lf 136904835915977) (lf 15704342624) (lf 96768768688270))) (node (node (lf 13624500363) (lf 106115288604825) (lf 925761) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 15906480331) (lf 3441003) (lf 6789122479188201341064)) (node (lf 6715398561535624495238) (lf 14832853195) (lf 11677728814) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 129758144512170) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1187857) (lf 102816283967642) (lf 3408159) (lf 1187857)) (node (lf 1286173) (lf 132505178579089) (lf 85771570872336) (lf 1286173)) (node (lf 32438747504683) (lf 14631485646) (lf 12483035194) (lf 32438747504683)) (node (lf 102816619585683) (lf 132507057856721) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 16712114419) (lf 1335443)) (node (lf 10182981059645553156114) (lf 1876173) (lf 3391803) (lf 10182981059645553156114)) (node (lf 105563922038928) (lf 16443482325) (lf 10469769244) (lf 105563922038928)) (node (lf 11879686285) (lf 128108608643271) (lf 16644685944) (lf 11879686285))) (node (node (lf 900812294652502150) (lf 106115288719541) (lf 136904768684216) (lf 900812294652502150)) (node (lf 118209782161559) (lf 15638077641) (lf 3490139) (lf 118209782161559)) (node (lf 1026919682631073954) (lf 66526963769369) (lf 1335363) (lf 1026919682631073954)) (node (lf 26941189365777) (lf 132506789159081) (lf 15705350250) (lf 26941189365777))) (node (node (lf 95118293082253) (lf 7084382990303170461848) (lf 3293443) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 3482023) (lf 7969822190145161560200)) (node (lf 3288670217) (lf 990912328639266970) (lf 105565330604086) (lf 3288670217)) (node (lf 132503030800529) (lf 13429734148748914294828) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 7674566190327676371080) (lf 4362575929) (lf 3522847) (lf 7674566190327676371080)) (node (lf 990879889489084564) (lf 1728595) (lf 131951059927056) (lf 990879889489084564)) (node (lf 129204361732267) (lf 63229100089443) (lf 12885450816) (lf 129204361732267)) (node (lf 6863008549520194945170) (lf 132506990739632) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 10134560903) (lf 100617327796375) (lf 16712114389) (lf 10134560903)) (node (lf 954848893111279762) (lf 56630687899719) (lf 3375425) (lf 954848893111279762)) (node (lf 1400995) (lf 1540279456911474758) (lf 12885426206) (lf 1400995)) (node (lf 1433647) (lf 127558852821158) (lf 131955757547606) (lf 1433647))) (node (node (lf 10403029131) (lf 106115288719513) (lf 1999084) (lf 10403029131)) (node (lf 963853893275631750) (lf 58829979623499) (lf 3514795) (lf 963853893275631750)) (node (lf 56628540203047) (lf 136903762026649) (lf 1335392) (lf 56628540203047)) (node (lf 106114751783085) (lf 9150666052578913616040) (lf 131956831289446) (lf 106114751783085))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 3514795) (lf 1171471)) (node (lf 50031738724379) (lf 14027448463) (lf 3539315) (lf 50031738724379)) (node (lf 11342766217) (lf 14832853197) (lf 12214599734) (lf 11342766217)) (node (lf 1466419) (lf 15906726061) (lf 1466419) (lf 1466419))) (node (node (lf 1204243) (lf 12953518240) (lf 3326245) (lf 1204243)) (node (lf 17044242358287) (lf 133605092925651) (lf 105563317338136) (lf 17044242358287)) (node (lf 129205167055019) (lf 1089997568963535010) (lf 12885688384) (lf 129205167055019)) (node (lf 8929061901273685835922) (lf 1666395641519816786) (lf 8929061901273685835922) (lf 8929061901273685835922)))) (node (node (node (lf 11208417415) (lf 100617260679318) (lf 9150688575524852891828) (lf 11208417415)) (node (lf 30238650343447) (lf 1035945575462789254) (lf 3162439) (lf 30238650343447)) (node (lf 1384611) (lf 119311441748119) (lf 15435874334) (lf 1384611)) (node (lf 1360112928808026126) (lf 108807751488355205353373736) (lf 136354072559706) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 136901614297241) (lf 991345) (lf 11476787339)) (node (lf 119307280507029) (lf 981897982156300426) (lf 3506535) (lf 119307280507029)) (node (lf 127005875314855) (lf 1558296054712647754) (lf 16107462768) (lf 127005875314855)) (node (lf 106114751783057) (lf 130307900334251) (lf 133057014022256) (lf 106114751783057))) (node (node (lf 113811198713999) (lf 102816283967642) (lf 3178773) (lf 113811198713999)) (node (lf 120409073885339) (lf 114912858316945) (lf 3219847) (lf 120409073885339)) (node (lf 15637881001) (lf 995415378645057692) (lf 136351656640566) (lf 15637881001)) (node (lf 102816619602099) (lf 15906480301) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10403094675) (lf 581699) (lf 3506479) (lf 10403094675)) (node (lf 1288046537603203086) (lf 7852433491) (lf 10201333784) (lf 1288046537603203086)) (node (lf 8633859947400709554314) (lf 893029) (lf 128655746220096) (lf 8633859947400709554314)) (node (lf 12416622771) (lf 134706483716275) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 133605831098546) (lf 1335431)) (node (lf 12013756563) (lf 1679561) (lf 3506487) (lf 12013756563)) (node (lf 88521156264080) (lf 14832836821) (lf 102265050841116) (lf 88521156264080)) (node (lf 11879686315) (lf 2007269) (lf 14362984534) (lf 11879686315))) (node (node (lf 92919001391241) (lf 31339772715033) (lf 136905574121688) (lf 92919001391241)) (node (lf 47832447049751) (lf 14564270279) (lf 3490135) (lf 47832447049751)) (node (lf 1482925) (lf 66526963769431) (lf 12483584058) (lf 1482925)) (node (lf 96768768655502) (lf 136904835915945) (lf 16107044960) (lf 96768768655502))) (node (node (lf 15944059559947) (lf 136902151184553) (lf 794689) (lf 15944059559947)) (node (lf 7969822190145161576596) (lf 13758980237) (lf 3457387) (lf 7969822190145161576596)) (node (lf 8486285992611741450374) (lf 14832853147) (lf 15369355310) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 129758144315562) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 88520417992845) (lf 35738222026805) (lf 3440927) (lf 88520417992845)) (node (lf 121506840682651) (lf 132505178546321) (lf 105562780467216) (lf 121506840682651)) (node (lf 32438747488267) (lf 6510321753) (lf 15369453626) (lf 32438747488267)) (node (lf 133603213631667) (lf 132507057856689) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 136905641320629) (lf 89070240874630)) (node (lf 86321931657363) (lf 1876181) (lf 3473723) (lf 86321931657363)) (node (lf 864779649611399312) (lf 14832803989) (lf 131951865233436) (lf 864779649611399312)) (node (lf 15906250925) (lf 128108608643239) (lf 14362083414) (lf 15906250925))) (node (node (lf 1138699) (lf 101717107974297) (lf 1121530463204868280) (lf 1138699)) (node (lf 118209782145171) (lf 15638143177) (lf 3539291) (lf 118209782145171)) (node (lf 1368103) (lf 136903762043093) (lf 14362632278) (lf 1368103)) (node (lf 26941189333009) (lf 136904835670185) (lf 16108003440) (lf 26941189333009))) (node (node (lf 918820095555379338) (lf 9150418326558640242840) (lf 3350935) (lf 918820095555379338)) (node (lf 1269787) (lf 15906480269) (lf 3391859) (lf 1269787)) (node (lf 7046832169) (lf 1810525) (lf 13825916982) (lf 7046832169)) (node (lf 132504104607889) (lf 16175177963) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674638247921714299016) (lf 4362575921) (lf 3178789) (lf 7674638247921714299016)) (node (lf 990879889489084556) (lf 50033618231379) (lf 136349106503696) (lf 990879889489084556)) (node (lf 102815948431499) (lf 106993846205060452603936802) (lf 13825998912) (lf 102815948431499)) (node (lf 8929061901273753084066) (lf 132506990543024) (lf 8929061901273753084066) (lf 8929061901273753084066)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 16712114357) (lf 11208302727)) (node (lf 954862087250813074) (lf 12027736542807803314182) (lf 3547567) (lf 954862087250813074)) (node (lf 1466531) (lf 1540279456911474710) (lf 1687582) (lf 1466531)) (node (lf 1360113478899417126) (lf 127558852591782) (lf 136353804124246) (lf 1360113478899417126))) (node (node (lf 11476770955) (lf 136902151184567) (lf 1999068) (lf 11476770955)) (node (lf 1253401) (lf 58829979607051) (lf 3162467) (lf 1253401)) (node (lf 56628003266567) (lf 136903761928345) (lf 1335397) (lf 56628003266567)) (node (lf 132503030849709) (lf 1630362445917470762) (lf 136354877866086) (lf 132503030849709))) (node (node (lf 25840603766799) (lf 1414163272302936090) (lf 3547567) (lf 25840603766799)) (node (lf 50031738740763) (lf 936862535504150670) (lf 3342709) (lf 50031738740763)) (node (lf 15637749927) (lf 14832853149) (lf 15369420854) (lf 15637749927)) (node (lf 32439284441139) (lf 16175177933) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 5570207763) (lf 12953452704) (lf 3408175) (lf 5570207763)) (node (lf 157232243359766) (lf 133605092909203) (lf 13825671192) (lf 157232243359766)) (node (lf 129204361715851) (lf 1089999767986790562) (lf 12885729344) (lf 129204361715851)) (node (lf 1482805) (lf 1666395641519816754) (lf 1482805) (lf 1482805)))) (node (node (node (lf 13355901063) (lf 1515577) (lf 2039929) (lf 13355901063)) (node (lf 47830836387863) (lf 7047028807) (lf 3359063) (lf 47830836387863)) (node (lf 1417379) (lf 14564384919) (lf 16107044894) (lf 1417379)) (node (lf 97318524477583) (lf 136905372803303) (lf 827488) (lf 97318524477583))) (node (node (lf 13624270987) (lf 106115288703129) (lf 991329) (lf 13624270987)) (node (lf 119307817394327) (lf 1679437) (lf 3539303) (lf 119307817394327)) (node (lf 100617059360903) (lf 1558296054712647706) (lf 16241680498) (lf 100617059360903)) (node (lf 132504104607919) (lf 130307900137643) (lf 136355548954736) (lf 132504104607919))) (node (node (lf 113811198697611) (lf 12550815914) (lf 3424537) (lf 113811198697611)) (node (lf 120409073868939) (lf 132505178595529) (lf 3416479) (lf 120409073868939)) (node (lf 15637749897) (lf 1794263) (lf 105565599039546) (lf 15637749897)) (node (lf 100617462112403) (lf 8855504637150434525356) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 12013707411) (lf 614467) (lf 3522863) (lf 12013707411)) (node (lf 88521223381137) (lf 5704933397) (lf 126454038577176) (lf 88521223381137)) (node (lf 8633913990596238000266) (lf 958565) (lf 131954281152576) (lf 8633913990596238000266)) (node (lf 12148170901) (lf 134706483585203) (lf 12148170901) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ce27581b30a89 0x118a2e1c2ab0521 0x136423c446389c2 0x3da2e2c4b908f3) (w 0x20413045c781ae 0x12ee22984ba8b93 0xb7616e82e10521 0x65a170c45708d9)) (q (w 0x79c12f446d826a 0x166c1a8850e8b97 0x11ec26684688b9b 0x174605385c68b9f) (w 0x6622e9c0d701f1 0x7ac00745d582d2 0xb6c14845d7822e 0xf1a2ecc2a50536))) (q (q (w 0x7b201fc1a5007e 0x62c21a45db83fa 0x177e1e783ea8bbb 0x10122f0c3330859) (w 0xf3c1e145e3881a 0x179e11f812c8bcb 0x103414883a9084d 0x160c2c0835b06b2)) (q (w 0x9e22f4c5790afe 0x111c28a45eb8396 0x120a2f6c1010a36 0x137c246445188a2) (w 0x15922f7c465091b 0x15ca2f8c55f088e 0x3a2f9c599088e 0x14ac00745318a62)))) (q (q (q (w 0x14d629a800e8a57 0x179a293c527001d 0x114c23d45e7848a 0x11ee1c3843488a7) (w 0x115424345f5870a 0x17e6235820d0bef 0x17ee1c283870865 0x119c251c4d90945)) (q (w 0x127a2ffc3190bfb 0x1144233449f89c2 0x1496292800e89c3 0x9da23fc45708fd) (w 0xd541484601836a 0x115622a846a86ab 0x11c2235c15b0851 0x11c608d848b09ba))) (q (q (w 0x4b2245c23d0431 0x97a297c5910a5e 0x179a2c8c115022e 0x11d22c8c5910bea) (w 0x10aa227c11b089e 0x10412f4475881a 0x5d41e345e784c2 0x18160df82728c07)) (q (w 0x12aa303c40d0805 0x10fc290460989be 0x110c2d545218a36 0x10fc2c1460b887a) (w 0x11042d545838aea 0x15722c1c583088e 0x120a2aec555087e 0x71413b447988f2))))) (q (q (q (q (w 0x18362ff80fa8907 0x262291c523001d 0x34c2cc409983fe 0x10fc2db460f8a1a) (w 0x173c07d46118b46 0x17641f846138336 0x51e08981468bb3 0x182c2d3843f0b7d)) (q (w 0xe0c1c384288b7f 0x2a40f282188c2b 0xaac15783f08c2f 0x10c1e383768c33) (w 0x484093824e8c37 0x187e13085648c3b 0x41a310c4d909a1 0x75412f462381ba))) (q (q (w 0x189e0fe82608c4b 0x1122314c4790339 0x4237844989b6 0x137c267462b8236) (w 0x18be0d583ee8c5b 0x152a318c4df08ed 0xa42319c56b02d2 0x115c249463585be)) (q (w 0x4641c0837488af 0x124e1e783c486eb 0x10da31bc30d06b9 0xd4c1aa46398812) (w 0x18ee100843686ab 0x131a267c631099d 0x18c624784c7899a 0x95231ec1510349)))) (q (q (q (w 0x137c261463f83b6 0x10d2320c4810987 0x8cc13946438812 0x134426c84c48c8b) (w 0x191e186843889a3 0x12e2324c415086d 0xc1c14844b989b2 0xfbc0ad83b28c97)) (q (w 0x11e40cb43b387d6 0x1936090825088f3 0x932327c2610abd 0x5741d8465183fa) (w 0x51a329c4270856 0x87432ac21902a6 0x422484988caf 0x7643154449850a))) (q (q (w 0x47400741d783ae 0x9d40ac824e823b 0x79c10e449984ee 0x196e1cd84288cb3) (w 0xdca23cc479041d 0x79c13043738702 0x197e18684008cbb 0x19861d78331084d)) (q (w 0x198e213815d0855 0x862332c09f01ed 0x137c232466783be 0x82c27080fa89bf) (w 0x8041ff841c8cd3 0x19b60e583ec8cd7 0x9d2337c39f07e1 0x137c25546718202)))))) (q (q (q (q (q (w 0xbcc17784488957 0xbce100825e85df 0x17fa224c0d101ed 0x137e332809f0652) (w 0xf0a31ec63d0351 0x79c201467387a6 0x17de2fb84a68ceb 0x138410546778416)) (q (w 0x19e62fe80fa89c3 0x17fc07b467b862e 0x72413c45ff814e 0x4ec11c821a8cfb) (w 0x1a061a784368cff 0x129a341c3e5084d 0x125c24444a7896a 0x125e0e582728913))) (q (q (w 0x10b2342c4430a89 0xa7416b4687864a 0x740a3429d86c6 0xa42344c2170432) (w 0x29c07b468b87a6 0x1a3e20684008d1b 0x962348c40d0865 0x55c1d8469381ae)) (q (w 0x1a5e06b83408d2b 0xa1234cc40d0869 0x12d425642858936 0xf0c02282bc8937) (w 0x10fc2a244ad878a 0x1a761cf83ea8d37 0x1a7e10c801d042d 0x262350c2370855)))) (q (q (q (w 0x4641b9409980fe 0x7ce08b81f286e7 0x10720a2c1130289 0x4641bb441d870e) (w 0x7c608b81f086ef 0x5fa0bdc11502f5 0x4540be417f822a 0x526089814882fb)) (q (w 0x7ba0fac11703e9 0x45c0f641ef822e 0x60608a818083db 0xec21efc38507bd) (w 0xe0c1da43b18706 0x176e08b85da876b 0xe72335c3870cd5 0xdfc205439d86f6))) (q (q (w 0xf361be83cc86ff 0xdba13ec27d052d 0x2ac33f41118222 0xdbe08c861a852f) (w 0x2140c28105dd 0x112c00042ef889a 0xce22d80328003 0x46a205c46f0235)) (q (w 0x136422f411b88e6 0xce26680328897 0x12da226c4b508c1 0x136c24e445b89b6) (w 0x626e800088bf 0xa12177c4b105dd 0x44c00742858962 0x46608c800e8227))))) (q (q (q (q (w 0x3a08ac115001d 0x47c0074117822e 0x1186296800e823f 0x3a237c537001d) (w 0x14fc00744738a72 0x12c629e800e893b 0x3a25ac505001d 0x14ec00744b78a82)) (q (w 0x1e003812c801f 0x4b2005c00b0259 0xa0c088400d801a 0xe041bb411186f2) (w 0xa0e182866a825b 0x176a1b7c04106dd 0x1c08b43778426 0xb341f743798016))) (q (q (w 0x1366020817c899b 0x1a3226dc04101c1 0xf5c1d944dd81a6 0x1416181865e8767) (w 0xc162018305080d 0xbe2042c08505f1 0x1c291452d8116 0x942291c00b001a)) (q (w 0x14de32c8219027a 0x9ca29cc0d30cc9 0x91c291453b843e 0x14ea29ec5470482) (w 0x6c089453f8356 0xa1614284c08a83 0x1306195809f0cf5 0x148a30dc3d70871)))) (q (q (q (w 0x104421b45238a8e 0x19ae1eb84348cbf 0x19fe1ac835b0521 0xcfa265c44f0995) (w 0x73c13b46a385da 0xfbc15683ec8d4b 0x1aa61b883c28d4f 0xbd620882f50801)) (q (w 0xe5213dc1cf04f5 0x12b2154c3990552 0x1aa61b886a90586 0x82a355c3fd0869) (w 0x78c20146ad83aa 0x61c26c46af8826 0x5c413146b184c2 0x1ad60f382168d67))) (q (q (w 0x51235bc23704e5 0x5161ca83930042 0xa4235cc3d10785 0xcbc14846bb8752) (w 0xcd4148432f8662 0xb242e146bd866e 0xf5421c45c3860e 0x1b06124842c8d7f)) (q (w 0x19ca1eec3dd0871 0x105c21b42bb8576 0x98c04381f08ce7 0x872362c25f0d87) (w 0x8ec21646c783ca 0xfb40ac842c8d93 0x148a365c3cf0756 0x27407b46cd882e))))))) (q (q (q (q (q (q (w 0x1b4616482908d9f 0x103e20781e30809 0x10d2369c3d90869 0x14b420146d5879e) (w 0x56c1d8452d8802 0x1b5e20484288763 0x51a36cc2b90521 0xa4236dc3ab073e)) (q (w 0xf5421a46dd882a 0x1b860e383ee8dbf 0x1ae2371c6490521 0xa241ae46b98572) (w 0x1b9e05380fa8dcb 0x9d2374c10304e9 0xb6c31a46eb846e 0x1bb61d1866c8c6b))) (q (q (w 0xe5a377c3cf0d31 0x10241fc46f182a2 0x92c21646818d02 0xa2c1ef46f3874e) (w 0x1bde20684368deb 0xc5237cc2f1062d 0x175c130431585e2 0x27c178867a8df7)) (q (w 0x1bf620b842a8cf7 0x148a37fc421086d 0xfc41ec81cb0ce6 0x10d237fc6ff07d6) (w 0xabc2108291059a 0x10a2380c3070a8e 0xfac21883d90a7a 0x111c2a186ff0e02)))) (q (q (q (w 0x110c2a4843f0a96 0x10dc1eb86dc8dff 0x1c062a383a90872 0x14f42918417085d) (w 0xfac1f883d90396 0x10d40e286cc885f 0x9ca381c3ef0d9b 0xf641f387058a7a)) (q (w 0x10be21783ab0e06 0x152c22385430dfe 0x1bfe2218549087e 0xa4429e83090851) (w 0x1c0421c83d707b2 0x150c2a382ab0b86 0x152421f854b088e 0xa4237fc6ff0886))) (q (q (w 0x1c041648435061a 0xf962a382ad07ca 0x1b322a3c4170869 0x1c12336c3ed0cda) (w 0xf9433683e907b2 0x148c20b842887cb 0xfa60e281cb0a7a 0x19b621985c3084d)) (q (w 0x10d2366c09d0cd1 0x1a6c2a547018826 0x10cc21083ea8a97 0x1bfc2a2442187ae) (w 0x1bfe0c784348d37 0x15121f2c3e5085d 0x15241f28543088e 0xf962a5869b0d0a))))) (q (q (q (q (w 0xcfa217c163076d 0x58c0cc454981aa 0x3400585248a97 0x37413145258aae) (w 0x149600385248d0b 0xc2618483010801 0xbe234dc17504c5 0x27c30647038602)) (q (w 0x7060e081a68c1b 0x97a042c3010109 0x155c292470583c6 0x72412282788a4b) (w 0x155e11f827484f3 0x3ca383c1eb04c1 0x97a384c0ef00fa 0x3e2385c263010e))) (q (q (w 0x8040f8470d81a6 0x100410081ec8e1f 0x44c0d44711880e 0x6fc0874713822a) (w 0x1c560b485a4821f 0x159238bc1db0b51 0xa641cc47158e2a 0x10d4166835c8533)) (q (w 0x76c1fc4719886e 0x1c7630a85b28e37 0x9ca38fc62d07f1 0x59c3154721838a) (w 0x4d42d1472382ca 0x1c9e20285a88e4b 0x11e02380490c55 0xfaa024c40d0ce9)))) (q (q (q (w 0xf4c21a462b8752 0x14b41a184368ceb 0x10342008675065e 0xe1434c46758612) (w 0x1b7c1bc46758cea 0x198c21381fd0706 0x100404586750856 0xf2233ac40d0806)) (q (w 0x13a2162c3c5058a 0x1552274c51700ae 0x29c18b47258e4a 0x1cae0ac84288e53) (w 0x1272396c0a70cd1 0x16c62d8800b000e 0x1cbe0dc81b5000d 0x1cc60dc81b506f1))) (q (q (w 0x159c00580070a4d 0x45408981a28e67 0x150239ac00b000e 0x15060d281a30076) (w 0x1502399c00d0e65 0x3439a47378e16 0x1cde39b82628e6b 0xbee1a4830305f5)) (q (w 0x10e421a830d0839 0x2c006852a8e73 0x1012295c579000e 0x54c0d1473b8112) (w 0xc0c17c473d82b2 0x191e323841c8e7f 0x10ca3a0c5dd0316 0xa34147838506ba)))))) (q (q (q (q (q (w 0xf541e2428d870e 0x1d0e0b582628867 0x8723a2c1fd04bd 0xf3c1f647478226) (w 0x1d2e09f821c8e93 0x1d361208247000d 0x98a3a7c1f104c1 0x189c3a7475182de)) (q (w 0x1d4e0c382628e9f 0x5d43aac2cd07bd 0x1d143abc437086a 0x5d41e447598406) (w 0x1c1e39d87068793 0x1cee21a8755086d 0x1d6413a47558406 0xd261a4873e8eb3))) (q (q (w 0x1cfe00c801d034d 0x1b423adc4470a35 0xabc34a46d1861a 0xba234ac4290856) (w 0x10413042e98516 0x68a3aec20105e6 0x5fa3afc18b031e 0x48439e81a7007a)) (q (w 0xd723b0c15902a6 0x1b4421c47638592 0xe7c1f646d1886a 0x1d9e12382728ecb) (w 0xa423b4c2e3020d 0x5a41db476b85ce 0x1dbe1b886748edb 0x10b23b8c04301c5)))) (q (q (q (w 0xcac27e4773846e 0xca42d54327864e 0x13e2193c3270a06 0x7ca196c58f065a) (w 0x1dd610083ff0116 0xc9e193832d0b2d 0x68a196c1b504e5 0x20c0f94777807a)) (q (w 0xfa3bcc21b042e 0x1ddc0d3403f82ee 0x1dde167805082ef 0x1d34005800d001d) (w 0x1d3612382410b5a 0x1dee192842d064d 0x14923bec24904e9 0x14a3bfc1cb038a))) (q (q (w 0x106414840398072 0x24604880cc8833 0x2423c0c41b0521 0x212048c6bd0486) (w 0x22417d4085863a 0xbee08085568113 0x1df213cc10504f1 0x341bc431d8202)) (q (w 0x1df616f862a86f3 0xdba3a5c0b10e95 0x49c3ac436f8702 0x1a5630a86948eb3) (w 0x1c1a048c12b0121 0x6fc1f441eb83d6 0xf7e0c583de87d3 0x1cca30ec61d04e5))))) (q (q (q (q (w 0xdb41c445678ace 0x1cce11682728e0f 0x68c0bb818b02fd 0x12b61c284ac82ef) (w 0x51e0f98005028d 0x1e0e1c1838507d9 0x10a200cc0190435 0x50434a4785881a)) (q (w 0xaa41da47878436 0x1140bd42a9872a 0xa021dac3c50786 0x78410b4295852a) (w 0x2c00687128f13 0x1c4e0da81b90e5e 0x1c005800d096d 0x163a3c5c5b30e5f))) (q (q (w 0x1e362d485990df2 0x14a3c7c0e7020d 0x1740374053859e 0x1e4626c826080bb) (w 0x862322c1cb0c89 0x10443b14793815a 0xf641f7476387de 0x1e5e1ec84388f2b)) (q (w 0x191e1ec86470da5 0x64a3ccc18b04bd 0x3408c479b809e 0x1e761c080070016) (w 0x9ca3cfc1dd06f1 0x1e8e12387a18372 0x1c2c131804301c1 0x9760ee825c8087)))) (q (q (q (w 0x1e960e181c90f3d 0x79c35a801d0431 0x1d5609387548d6b 0x10723d3c3e70869) (w 0x1bd639d87390dea 0x10aa3d4c34b0085 0x623d5c415060e 0xaac21640198036)) (q (w 0x36c12e42ab855a 0x1bd40c7873884bb 0x1ebe05782188f5b 0x82a3d8c141042d) (w 0x8ec3ce47b383b6 0x93421547b58462 0x2c003800e8f6f 0x86a007c5ad001a))) (q (q (w 0x45209cc2390272 0xfba2d6c00d000e 0x34428547b98da2 0x10d41f384288f77) (w 0x13441fb47bd84e6 0x1dfa268c36d0eda 0x76c268477f842e 0x1efe1cf814489a3)) (q (w 0x133e1fb84cf032d 0x1efc239836d026a 0x6ac3bf820703b6 0x148c0b481130f3a) (w 0x3c12f8527038a 0x1c2d881150926 0x1e741bc800d0016 0x10241c3840d082e)))))))) (q (q (q (q (q (q (q (w 0x71424b86050f7a 0xe6c36b452784e6 0x1dfe06b87ba8daf 0x1eee2938423086d) (w 0x4d43b686410411 0x1db431882588c83 0x35439a853d02d2 0xd5433f8531096a)) (q (w 0x97c2b381db0f76 0xea41cf847306da 0x8dc29283cb07ce 0x12741e7800f022a) (w 0x181c005800d000e 0xf643ce838506f2 0x3562938241048e 0x44c29183e90345))) (q (q (w 0x340058007022a 0x91c120838507b2 0x19021f4c0d50a4e 0x159a25ac1db06da) (w 0x51423984b504be 0x45406a83e9032a 0x1c0078607093a 0x1e740058379001a)) (q (w 0xf2c1e783d90a4a 0x8dc120821f070a 0xa12007c527048e 0x53c1ce82c105fa) (w 0xee41fd83f7053e 0x12d40cb83890716 0x12ec229836d02d2 0x12043168485098e)))) (q (q (q (w 0x35609a81db0412 0x159c06a84930e99 0x11cc30385b104be 0x45c08a846f08c2) (w 0x149410f841f07c2 0x904123879d046e 0x11ec003414f8a4e 0x149c1238241029e)) (q (w 0x11ec005414f801e 0x904123800f029e 0x11ec006414f8a4e 0x91c120800f029e) (w 0x8dc0ca87bf0a4e 0x149c12082470f3a 0x6fc3c18734829f 0x91c120814f0a46))) (q (q (w 0x108c369414f8a4e 0x53c0e2852707da 0xca433d400f801e 0x1cb42a9855509e6) (w 0x6060c0879a829f 0x65e053809d09f1 0x2c00680070a69 0x3b401a80508413)) (q (w 0x5fc0d2403581e6 0x1460a480030036 0x65c279809f0aa1 0x6642e785d281e7) (w 0x65e2d0820882ff 0x5a40bfc05702fd 0xa1617183f08413 0x1b3a14fc0a70419))))) (q (q (q (q (w 0x5c421942c181a2 0xe760b885ca8717 0x44a1f0c4170b05 0x86400e875d0b92) (w 0x761008203042e 0x16fa1f4c3630b11 0x13ac0e78433882e 0x146c0d5861300ae)) (q (w 0x4bc2a283e104e6 0x80410c809b042e 0x124c2d244618406 0x6642ea836b02c6) (w 0x16fc316845307ee 0x6ac07d846508d2 0x16a40ed83e104e6 0x80c2048413082e))) (q (q (w 0x11be23085550a8a 0x146c06780d70c3d 0x1592239c3610b32 0x6640b1825f08de) (w 0x1e32237c46908a6 0x12761cf847b8d0e 0x11cc2c7846f0d19 0x1554100858906c6)) (q (w 0x13ac02b81ab08c2 0x80c1398433039e 0x1c8c2b2446f8a8a 0x664098816304be) (w 0x1c3423484530336 0x19c41af850d0b32 0x29c05284fd0b1e 0x15c237809d0146)))) (q (q (q (w 0x7dc299859f0b0a 0x11842aa85450402 0x10cc0e784eb0356 0x28e28d820304e6) (w 0xbc438d40a587c2 0x118631a85de83ef 0xe0e1c38383084d 0x84612f82110345)) (q (w 0x1932237c1e70809 0x5043af4473824e 0x35c02b80f8896b 0x13ce05580c68977) (w 0xfba27cc39f0851 0xae41e345238c6a 0xbe21e8c3d10a4b 0x9da17cc407060a))) (q (q (w 0x17bc07e45278202 0x7f430240fd84ae 0x14f61d187488a63 0xf6421c86a70cfd) (w 0x15c4223858e8aa3 0x182435184048aa7 0x1a9c1aa456788ca 0x35c2b385c68b63)) (q (w 0x15261a885488acf 0x69217ec2fd06fd 0x1af4216437f80aa 0x174e12583d70756) (w 0x3c421d80ff0eed 0x1fc093820101da 0x7d40f78009010e 0x3fc0c8877683eb)))))) (q (q (q (q (q (w 0x21c03f80ed01e2 0xff43ba87110012 0x1fe0fa84370872 0x1d82043c203086d) (w 0x165a076c15d0e92 0x10ee2c781f5887e 0x1ee22cbc08704e5 0x110c2c745d58d4e)) (q (w 0x154c21d800f0b2a 0x17be22185948877 0xfbc30c82cd0521 0x187e0e782848c0f) (w 0x3d60ce80f5041d 0x59c099813103ad 0x90413a416782ca 0x18c620a863483af))) (q (q (w 0x4441fb82fd07f5 0x102c227845b09ae 0xbf61aa84368223 0x16602d805905dd) (w 0x5ec01e838d05ad 0x16e1e783ee807b 0x181a0bdc0f30a31 0x173c0cc440b860e)) (q (w 0x61c0c783c6889f 0xfc41ed86ba88b7 0xb943b543db87de 0x13403844d787b6) (w 0xb5616a81a680e3 0x10d2076c1bb01d9 0x1a9c36845198406 0x1e1415783b08c0f)))) (q (q (q (w 0xabc33f43b188ea 0x190623a87850dee 0x193609384170e75 0xfc21e6c4cb0799) (w 0xb5a173c3a105ce 0xa9c1cb44cb8566 0xe9419b842c8d0f 0xc9423a46a3847a)) (q (w 0x1b3e1a786968d77 0x1d1a388c77701e1 0x1e7c00680070016 0xa161d182848e37) (w 0x173e07d85cf0339 0x69a391c18b04c5 0x113c373474780c2 0x29c270868c8e9b))) (q (q (w 0x6c402b874c89c3 0x1d76170868c8e9b 0x1d7e14883af0859 0x14ac02b87430a85) (w 0x87c121824b0e5a 0x1840d447438a9a 0x1d8634e85a280c3 0x1dae27c83fd0729)) (q (w 0x1374373805709c9 0x1d4e3a9827289cb 0x11923b5c39f0ed5 0x1c7e38682f10e3e) (w 0xce23b6c0e704c1 0x10ac2148307055e 0xeac0e683f08eeb 0x284278477785c6))))) (q (q (q (q (w 0x16b23cdc31301e6 0x1bdc0f845ad8016 0x1ee606c80e70ce6 0x1eee20b82430855) (w 0x7c404c80830191 0x92c3318475082a 0x1382013c7bb004e 0x103438c47bd843e)) (q (w 0x1eec01383788f83 0xf4c29240278706 0x14b41d383730d7a 0xd841b1840d0f0a) (w 0x1c7a292c615066a 0x16a403a811b00b2 0x11d40f881830812 0x7543dd80270856))) (q (q (w 0x14342c285330b3e 0xcd43e0878c804f 0x92c3af4059864a 0x5f42d683d30d7a) (w 0x10e421b818b082a 0x97c2f385f50ce6 0x2c07040758eda 0x1b641e1452d801a)) (q (w 0x17f62fe86f88db3 0x5c41ea8043078d 0x71c3ca404386c2 0x1a2e34586d88ebf) (w 0x15ec27c86310cdd 0x83c0cc81350356 0x119c234845108a6 0x29c02b87430dce)))) (q (q (q (w 0x110c2a684e70afe 0x1d342754631888e 0x58c31885750aaa 0x3fc0ea87b904c6) (w 0xa42318c5f50bda 0x10541d4867f0c36 0x1082337c42b085a 0xcd435e867f0c6a)) (q (w 0x15fc19bc66f066e 0x1b6611e84470886 0x15d422283370b4d 0x17d4318823d0db2) (w 0x16043b5857a866f 0x83c178812f026a 0x87c3048451067e 0x1374270846508ce))) (q (q (w 0x18c606981d5014e 0x15343a1c75f0f3d 0xd4417187770c62 0x15e428a85090afe) (w 0x168a3a6c4470886 0x4bc09a878d0ed6 0x128c013820f064a 0x87c112822108a2)) (q (w 0x29c26e84e108ce 0x183c28681d50aaa 0xb8c3bb8743004f 0x146c2ba84450b4e) (w 0xcdc085874d0b42 0x8861b085f306c6 0xbb417885e30b01 0x153404d848a844b))))))) (q (q (q (q (q (q (w 0x12bc17084dd01ee 0xd440698225067e 0xcde22385150a12 0x65c20a806b09ad) (w 0x16843dd842b0192 0x384040807d00b2 0xd841b182610bce 0xf643b040598eee)) (q (w 0x90c14f8197026a 0x11442518059043e 0x146c05384dd08ce 0x1663bb82e30a1a) (w 0x164040848b0aa9 0x169c13085e701c2 0x42c19b8575088a 0xd842f9822100ea))) (q (q (w 0x5440a2405987ca 0xd8c02c855280d7 0x8e4117871a80b3 0x7600e843480eb) (w 0xcfa03ac0750431 0x152c12f40c98d02 0x16602c85828443 0x62c21b834704c5)) (q (w 0x49c0c586c28473 0x240be870a8917 0x1e4412f44af83e2 0x10e41a3826089af) (w 0xeac0e683ec8a97 0x1e742d683c487db 0x105430383da878b 0x1c8c13186d3030e)))) (q (q (q (w 0xfb62e983ec87b7 0xd3402283bf02f9 0x98421c82830e46 0x1a141ab80dd086e) (w 0xa0e0898216808b 0x166a1a6c0070016 0xc8a1dfc50f01a6 0x111c2b746078536)) (q (w 0xf640cb468180b2 0x1622361c5a10ba6 0xd7202cc0590d02 0x71c20a83ef05ca) (w 0xb963cb86d307b2 0x9962d6852d04c9 0x191a296c5b10871 0xb4434e45b1824e))) (q (q (w 0x4d41e783c70b46 0x5fc30985a502c6 0x29c0d880570412 0x11142aa84eb0b4e) (w 0xf942f985f1088e 0x17b41b080590aa6 0x1aec39445ed8216 0x101414f82ed043e)) (q (w 0x16a40ea8167081a 0x128c31f825504ae 0x1194233848d08a2 0x183c2b285d104d2) (w 0x16142aa850d0b32 0xf94223859f0a66 0x3fc3ad83610aa6 0x16222f6c0590bda))))) (q (q (q (q (w 0x160c2f68647888e 0x8942f4807e8bdb 0xc941b3833f05e2 0x17a203fc443087e) (w 0x160437b86410186 0x10fc2bc807f0df2 0x119c30484a30886 0x35c2e880a708ca)) (q (w 0xd842f9810b0a2a 0x160c2af854d0aea 0x1af43dd852a80ff 0x10d436982cd0ba6) (w 0x15ba061c579086e 0x1642f6855300fe 0x8961b0856e80ff 0xd4431845e98ae6))) (q (q (w 0x15fc28a8509066e 0x160c2f483378886 0x15d42a6807f01fe 0x1fe2a983e50bda) (w 0x7422f4c6150c81 0x1eec3bc41d182b6 0x66c35e812f08ea 0x58c2d2845307a2)) (q (w 0x12ec0bf820908d2 0x65a2f6c23d00ae 0x1af2318c6c30dc2 0x18c420b87bb0cd6) (w 0x17b2335c3ed05c6 0x17cc33584eb0362 0x1642f883e506c2 0x160c11e84410e3a)))) (q (q (q (w 0x17c622384450b4e 0x1a7c05f86db0859 0x1a0611e8219042e 0x1fc22385f10b11) (w 0x42a2f8c4470a36 0x160c2ba85790db2 0xed40f083748217 0x16c34e81c70a56)) (q (w 0x13e41b946bb879e 0xbc42c0840d0802 0x124424d854905da 0x1aec2be816904b2) (w 0x3fc3bb82e30a12 0xd842f980d70216 0x1642af855307ca 0x15fc34081d5047a))) (q (q (w 0x160c2f885750886 0x17c42b7405980fe 0x1662f8851500b2 0x1dbc13381110b51) (w 0x4c40b385a304aa 0x14cc2cf8555026a 0x107c0b285a50b0a 0x1641b1864680ff)) (q (w 0x16602c83630ade 0x1ad417c85e70231 0x1c0c23740ff83ce 0x16b2085c40d08ea) (w 0xde2088c25f0f32 0x4462fa81110916 0x135a038c1c700e1 0xcd43e0413183c6)))))) (q (q (q (q (q (w 0x1c41bc416588ea 0x382038c2e30eee 0x2620e3c003000a 0x26606580c50616) (w 0xde2132c37904c9 0x5c04c42678402 0x266055869f0436 0xbe6001800501c5)) (q (w 0x1af401484190855 0xd6c21b40298122 0xa612184170052 0x1af414883a90859) (w 0xcd61d5842c8123 0xa24049802b0199 0xae30a86bd0122 0xaa01dc03b0539))) (q (q (w 0x8f430a86bd066a 0x38c3b8803a819b 0x13ca01dc36105f2 0x1af4048802b0126) (w 0x33414b823d0c2a 0xfbc0e883ea8057 0xebc1bc86888127 0x33611e86150d46)) (q (w 0xac434482150195 0x10ac20a82910d46 0x8f430a86bd085a 0x7461ad83dc81c7) (w 0x7442f480e30ef1 0x38e11e81270242 0x10b421580cd0db9 0x8f430a86bd0f76)))) (q (q (q (w 0x11d40ab8778819b 0x1c08942b1885a 0x11d415887790016 0xde41a641138c2a) (w 0x7cc0ab87848563 0x3ac05e82190436 0xac414b811d0096 0xd6c11e86150226)) (q (w 0x86c0aa80c48097 0x12c04780a9001a 0x23e08b82828097 0x12e11e86150095) (w 0x16ea05ec267086d 0x79c03a40c58c66 0x8bc0f0879280eb 0x44e1b0858881d7))) (q (q (w 0xb8c318411d888e 0xa62d0802907da 0x11a40ea84530441 0x55605386e70cd2) (w 0x9c2a383cf09ad 0xa4013c63105ca 0x15c27583ed05c6 0x9bc13685a702aa)) (q (w 0xf9402c8555088a 0x4742cc83650b42 0x55e223858f0b56 0xac1ad82db0841) (w 0x190a015c23d0cde 0x7540ee871f0d86 0x143404c85350bce 0x19ac27580570056))))) (q (q (q (q (w 0x3fc2d484450b4e 0x1640ab823d0c2e 0x16641b285a107ca 0x111c2c785ab023a) (w 0x17a424e85a28133 0x119c10f81350946 0x15c37381550c26 0x29c01484eb0362)) (q (w 0x11ea07fc3650b1e 0x4d42d1839f0f0a 0x15c1388613043e 0x4762c780a70362) (w 0x13ac1f682e3004d 0x118c2518495023a 0x3fc28684dd08ce 0xd942cc84450b4e))) (q (q (w 0x16ac2d083e500b2 0x111c2c785550132 0x24a013c4470226 0x1e5c36180cd05b6) (w 0x182419f834f0ce6 0x1434307870d08ca 0xbc427580570056 0x42c2d385a90cd6)) (q (w 0x1641b28599088a 0x185c2c785a107ca 0x9c22385ab047a 0xa12013c4470226) (w 0x1104013402b839a 0x7741178688804f 0x18a410740998246 0x5fc03f819a81ff)))) (q (q (q (w 0x13ac0d880570412 0xd842cc80d70052 0x114c22285a70b06 0x1194234848d0c5a) (w 0x35c1f280590d1a 0x9c2b283610b32 0xa6223858f0aaa 0x12c384813d0075)) (q (w 0xb2c1678779032e 0xd6c21b8439014a 0x38c32080cd050e 0x1642c185a1047a) (w 0xa60148447004e 0x59201dc2f10191 0x59c1068583043e 0x18fc12a82570b52))) (q (q (w 0x1194233848d08a2 0x167c1f280a709ba 0x35c2c785850a66 0x159413483610b32) (w 0x111c014850d004e 0x12e22285a68053 0x15942d081b10bda 0x12a03fc3610b32)) (q (w 0xf9403f84eb0cd6 0xa42aa85830b42 0x111c2c48447004e 0x1b6a013c44707d2) (w 0x5e065821b002e 0xa60ae81530729 0x1fe30486cf0871 0xcd203ac39d00e9))))))))) (q (q (q (q (q (q (q (q (w 0xab436840a58496 0x3263a4805b079e 0x2442158311018d 0x12c2048c23d0d7a) (w 0x31e0058007001a 0x1a9c186867f06b9 0x1002065c4350872 0x1aac12f40e38e06)) (q (w 0x9e013875a8217 0x177a061c40d0185 0x4761cf83cf0cda 0x15c40aac3630add) (w 0xf041dd810a82af 0xa4c265833c8217 0xbc437c831b06ce 0x1b5a0b3c49b094e))) (q (q (w 0xa7c1c483f5043e 0x59c24384bd09a6 0x30c2c082f106da 0x15402b84e705c6) (w 0x15cc221857f026a 0xd8c2b880a706c2 0x115437341678a9a 0x8aa0d8c54d0a2a)) (q (w 0x6140a581f908e2 0x66c0ce829f041e 0x59c0d8847d090e 0x15bc1b18571014e) (w 0x14a42bb80b70afa 0x15342bd81350a2a 0x52e2ba843f0b06 0x14aa0b3c0270add)))) (q (q (q (w 0x16c3dd86cb030e 0xf0c35c82d10d7a 0x6161e785790926 0xdd4348867f066d) (w 0x1df42b88573030a 0xf3c0b3836306c2 0x160c221857f0296 0x15342a185750af2)) (q (w 0x754107414b804e 0xe2c29541b184be 0x174c0a88764839b 0x7ce1cf87bf072a) (w 0x10540fcc6350add 0x7cc096811d0bbe 0x110c2bf839f0186 0x15d42bc814b0b06))) (q (q (w 0xeac34a40c3804e 0x8f410b84290d12 0x52e1a28438823b 0x7ce18b82950631) (w 0xccc05680170bc1 0x18d40494017847a 0x105409087770ba6 0x24e11e811d0d12)) (q (w 0x1e7a08ec1690d25 0x139c3bb807105ca 0xd842bc805500ae 0xb8407d40718a2a) (w 0x88617883fb09aa 0xf5c16d862f0335 0x26c10d8091025e 0x157c04c80710442))))) (q (q (q (q (w 0x135423f8457023a 0x15ec1b682f107f6 0x5c2b8823d0a86 0x14541b0857300b2) (w 0x15fc0b3809303aa 0x30c2c185750886 0x38a038c0270af2 0x160423a840d03d2)) (q (w 0x8f42be837300e2 0x24c1b08059002e 0x15d4221857f02ce 0x9c2bc80c30b06) (w 0xf3c34c8374802f 0x15fc0b38017030a 0x9c2ba85830886 0x18d41eb869c802f))) (q (q (w 0x13e421684150d7a 0x15e4221857f073e 0x9c0b3823d0aea 0x5e2c180170186) (w 0x1c1a013c1870b59 0x61c3624059826a 0x110c007858a80e3 0x24600b843f0b1a)) (q (w 0x16ea049c1110e71 0x162204cc5b9001e 0x10fc2c640918122 0x7141bc84d68187) (w 0x71409880e38396 0x59411c873a8223 0x16e2098c40d0d32 0x4420b3c56902d2)))) (q (q (q (w 0x61611f82730256 0x886132835f0a5d 0x72c0e28557032d 0x34158422b84ee) (w 0x48c09381d2801b 0x8e6082827a845f 0x52e0c7814b08b5 0xf6406582db07dd)) (q (w 0x10fc3c183610e5e 0x32e0078273047e 0x16ec2ce820909dd 0x73c21f85210ad6) (w 0xd841f280cb0356 0x8f60488017001e 0xbbc02382b70065 0x9ac08d81d90266))) (q (q (w 0x6b40d7811d033a 0x824246845301fa 0x13ac232846900ae 0x40408285c70a1a) (w 0x16640b480a701ae 0x15542b2851b0456 0x167c29985850b4a 0x10ec00b83e5047a)) (q (w 0xce048836106c6 0x19c4023c2490b7d 0x6ac0bf84ec81fb 0x92413a8273020a) (w 0x15a40b3851f0b36 0x5c1f284430b7e 0x46e019809106c2 0x9240b287170239)))))) (q (q (q (q (q (w 0x1744232860b091a 0x146c2d3859901fa 0x46c2d285550aca 0xd8c21d801707ca) (w 0xce019809106c2 0xdd415c803d07a1 0xf1417d841306ba 0x16c2ef81c5076a)) (q (w 0x10d418683870c6a 0x5c1b083cf0872 0x5a01ec0330122 0x18da02dc03d01fa) (w 0x116c21c84350572 0x9cc08281d3031e 0x11c08dc36104ea 0x5c048803300b6))) (q (q (w 0x120c2c84033807a 0x32a01ec1010ce2 0x5c2fa80910222 0x104c1e240478066) (w 0x11c1e78043086a 0x182419f82f10b82 0x34c1a884dd08ca 0x14842ae85110b3a)) (q (w 0x17d40488361087e 0x5c019803d001e 0x2441b1800f03ea 0x75401d4047802e) (w 0x49c0c284d70b52 0x183c2cc83630b1e 0xd8400b803d0a36 0x1044291405b8122)))) (q (q (q (w 0x65c04986d307b2 0x18242fa805b01c6 0x183c34684650c5a 0x163c28d855506c2) (w 0xd8c007803d008e 0x16e04880170066 0x10c21a80a3032d 0x244023805b079e)) (q (w 0xf600b8033007a 0x4140e9822f00e1 0x924098827504e6 0xe2a023c0fd0b7e) (w 0x24c2c8845b0216 0xbec18e86710a4e 0x10c2c8811a80b7 0x24401e804700b6))) (q (q (w 0x16f2019c033002e 0x125a01ec2f102ca 0x17f42724043848a 0x147c2cd85bd014e) (w 0x17bc1b084430ab6 0xd8c0b286c1064a 0x56c2df867106c2 0x9141f282730396)) (q (w 0x24400b803304f2 0xc94292878c808f 0x16e1b083630de6 0x4d40b185a30b7e) (w 0x128c05386130332 0x1a34234845308ce 0x6cc1b1858f0a36 0x183c02b80430b4e))))) (q (q (q (q (w 0x11c2aa851b09d6 0xf9404883610ce2 0x5c0198279048a 0x4bc3c485c08067) (w 0x114c19f819b05e2 0x3e423284690c12 0x13bc069835100ae 0x10fc29085110b3a)) (q (w 0x8e41f2800f0356 0xa3413981c5001a 0xd8400b82350ce2 0x3c0fa80330122) (w 0x10e0488363002e 0x11e13085e701c1 0x16f438f86250ad1 0x16e40b280570412))) (q (q (w 0x147c2cd84ed0a1e 0x9cc0d584430b7e 0x10d42048275020a 0x61c1f282350ce2) (w 0x9cc0e9818f0236 0x19c413a81050086 0xcc11a809106c2 0xd8c02185ef002e)) (q (w 0x8d424b40438122 0x1c600b80430066 0x1194304803d067d 0x143c1df80570e1a) (w 0x173428f859b09da 0x9e41b084430b7e 0xcc11a86710086 0xf940388091002e)))) (q (q (q (w 0x2441b180710bde 0x340e285be807b 0xec2d481e102ca 0x66c097821703aa) (w 0x11a4304862d08a6 0x13ac02b870d08ca 0x9d413981050356 0x14343078599051a)) (q (w 0x9ca01dc2350ce2 0x7cc19286c102b6 0x16c01785a3026e 0x85c04d80a9022e) (w 0xafc09781630436 0x6cc066819b0332 0x114c24b85a70b7e 0x1c3423384690946))) (q (q (w 0xa5c13c84eb00ae 0x1664286803b0242 0x14cc2a2851b0b1e 0xd8c338803d0b3e) (w 0xcc11a809106c2 0x1dd421b4017802e 0xe9c3c28778805f 0x16bc0634033827a)) (q (w 0xf61ec852c8077 0xde4021c5ad04bd 0x1c6073843880b7 0x10e2048c2310df9) (w 0x1e7c02140938ec6 0x8cc2f540438bea 0x31e1b185708147 0xed2065c0570cf5))))))) (q (q (q (q (q (q (w 0x2c408c40cd879e 0x1e9413940e3815e 0xde4003865681fb 0x42e0bf84ee8203) (w 0x1e7a088c6ff0e75 0x9cc10c821b02a2 0x8cc080411b8bea 0x4c62fa867e8203)) (q (w 0x158a099c18f03a5 0x199a069c50701a6 0x51c3bc40a98152 0x41433e41378d12) (w 0x1dcc05f811a827b 0x14a0a3c23504ea 0x81c3cd40538322 0x5fe06d875082cb))) (q (q (w 0x17220c2c00f0b61 0x4a41ed41918106 0xce11d8032835b 0x17620d7c37d0799) (w 0xe1c23041d38f06 0x7863d4826283b3 0xca0f9c1290aa1 0x1e0c20540338246)) (q (w 0x81e14482e883eb 0x1e0210dc18b0b59 0x4ac1aa84370c36 0x8ae11787328257) (w 0x9d211cc18702f9 0x40408d423d845a 0x19140cb41018bea 0x9dc0c380428497)))) (q (q (q (w 0x45a021c23d0b96 0x504154425583ca 0x30e061858884af 0x1e741c283790805) (w 0x146a134c6df086a 0x8cc3d0426b8886 0x1eb4119804284db 0x9be11e827704ea)) (q (w 0x12ea138c1e50f5d 0x5ac2d6427988aa 0xa0e0f487ae84f7 0xa160f386550cb1) (w 0x172a14ac3b30521 0x56413d42978082 0x101a14fc1a70352 0x5ea0f4c1e905ee))) (q (q (w 0x1944201416582ca 0xcfa0bdc42b0cc6 0x171c25582a981ae 0xac61c084ac855b) (w 0x116c15cc2c90999 0xeac36442cb8586 0x7b617b81ec859f 0x194a041c08306ed)) (q (w 0xe3420042d18706 0x9040f642db884e 0x1a8421584010806 0xff425a843483db) (w 0x50412b879d043a 0x5c07580ad0272 0x3ae2fc80f6815b 0xdc416682f506b9))))) (q (q (q (q (w 0xa1c37241398d52 0x87618187188283 0x95e1b982f50e31 0xb9622184470afd) (w 0x20e19080830bc5 0x87416dc2db0645 0x94c23a8083081a 0x162210ec40d04ae)) (q (w 0x87433f83a905ca 0x160c20684270706 0x4e437782d0843b 0x15d212bc40d0282) (w 0x19fc1d482e50096 0xe0c213821d04ae 0x1e2a025c583081a 0x71410ec197087e))) (q (q (w 0x10fc2d242578396 0x94c1f28169018a 0x167421f859882d3 0xc0c041832285d3) (w 0xb341d2838d0522 0x1e7436f869906e6 0x109c33181ed0482 0x30c20684750706)) (q (w 0x1c62025c2530096 0x12c061840d060e 0x12c06183310262 0x36408a85408097) (w 0x2c432c408381b6 0x36408a41318286 0x1062e5865d0082 0x5fc00540d98262)))) (q (q (q (w 0x45607382768017 0x50e16682c30c05 0x5fe181830d08dd 0x7b62da81350ab5) (w 0xc3420786630f6d 0x12c2b042538606 0xbdc1ff80468097 0xb0c16683c285df)) (q (w 0x146217ac2f506ba 0xec217cc6af077a 0xc1c12942fb82b2 0x1cda129c40d0e32) (w 0x9940b58699031e 0xccc3dd80170cc6 0x1034025828d04a6 0xeac1f542538186))) (q (q (w 0xb6c0e380b284cb 0x50438c82d10606 0x92410d82630e16 0xcbc23a86630482) (w 0x3c21a85f5059a 0x30c206804b04a6 0x5ec39b80168167 0xea408883df06e6)) (q (w 0x17d41978427074a 0x1d143ce417b881a 0x5ec33a83d5077a 0x10341ad86410cc2) (w 0x98a0bdc5f50cfe 0x9a410d8111022a 0x109c1d4817b0482 0x19fc19786410cc2)))))) (q (q (q (q (q (w 0x2cc1ad86990bea 0x2ce02580c3081a 0x7a432e84db0b95 0x5ee14b865c822b) (w 0x6dc3d885190441 0x944141811e84a7 0x5c00e82210bce 0xfac09883a304a6)) (q (w 0x79c18982b9052a 0x47e16682c902fe 0x382129c1e70a6d 0x5ec37d8253015e) (w 0xb3409880ad003a 0x452056c17f06ba 0xd7408f80ad06e6 0x12c0bf828d0282))) (q (q (w 0x5c23940ad8166 0x5ec3a586b502fa 0x79c05680410b96 0xa12056c0b30096) (w 0x88407186590276 0x50c1e3801d02f2 0x4e41ae82cd0586 0x5fc189828d05ea)) (q (w 0x94200ec0b3073a 0x196403a813b05f2 0x1042e580b10d6a 0x12c00e835b0562) (w 0x159203ac0b3015a 0xcec19140ad887e 0x1b1c11a83730722 0xbbc13880af03d2)))) (q (q (q (w 0x79c38c8141008e 0x28c02140af82fe 0x1d4057876d04de 0x10e059804b03ce) (w 0x10411e80b10201 0x5d400e876d01b2 0x79c12f8043073a 0x7605980750096)) (q (w 0x124098817b0231 0x106206846f05ee 0x1ed423a80850431 0x11bc0208373073a) (w 0x12c206804903ce 0x2a00ec0b3003a 0x3c2de400b84ba 0x59428940418886))) (q (q (w 0x19dc18b404381e6 0x12e09a80fe8093 0x161c2a7872d0a2d 0x1474396855880eb) (w 0x6c0a440858b26 0x1194304833e8037 0x91c12087348147 0x9cc12086c4815f)) (q (w 0x9042fa827a8167 0x36613987670166 0x136037804d0211 0x15c071c44f01f5) (w 0xc00480b481e7 0x13602680728203 0xc2c0ff80c1012d 0x98401b80f101de))))) (q (q (q (q (w 0xde06d800904c6 0x1ce21f80410b81 0x17e030805f022d 0x4da04bc36d0af5) (w 0xeac211852b036e 0x105c1f7869d07d6 0x9340db80168183 0x1a9c15581590a56)) (q (w 0x10d420b85790da2 0x88c11381ae81b7 0x7e406040ef89ea 0x1a642ba82e50af2) (w 0x3062c18435082a 0x52c22d836f0579 0xb3c29586b30716 0xb2431a85c30d4e))) (q (q (w 0x10e434c85790da2 0x3c621a8415082e 0x1a7413283750399 0x10d420b869901e2) (w 0x15bc17880c681e3 0xfdc269849b067e 0x6b412f80cf03aa 0xdb42958573030e)) (q (w 0x18ac2bd83ab06aa 0x15e41f7869d07d6 0x105c20486990b02 0x15f421c834f086a) (w 0x15d417280c101e2 0xc8c1b240c78b06 0x97c04483470426 0xb3c2958187035a)))) (q (q (q (w 0x18d42e186a70556 0x30406386d1054a 0x1a642ba82e50af2 0x10d420a84170872) (w 0x3bc26840c18b06 0x5c2be855f01aa 0x6dc16586c507ca 0x14ac15f8183030e)) (q (w 0x18ac2bd83ab0522 0x36c1f7869d07d6 0x105c20a80c10a9a 0x10d421c85810812) (w 0x15e42c1841f0d32 0x110c2b685290aee 0x1c9a060c57505ca 0x146a063c2ed05e2))) (q (q (w 0xfd426a82e10a72 0x16641f4858f05e2 0x16941aa84fd06da 0xb1421c80170a1a) (w 0x16a40c381b703a2 0x10340cb829106ea 0x10d42048417082a 0xfac31585a30756)) (q (w 0x16842c183ef0d3a 0x30422384450b4e 0x1b443be858881b7 0x11142d385a10b06) (w 0x306060844701b6 0x36e20a86350b11 0x160c34185c3086d 0x11142d380c1070a)))))))) (q (q (q (q (q (q (q (w 0xe142c180db0aea 0x3042ba84450b4e 0xeac39583f081b7 0x2943dd819681df) (w 0x34427040f18d7a 0x1dec065411583b6 0x6ec0ac85a907ca 0x1ddc1f8840d09d6)) (q (w 0x163c27e83ab01de 0xd842cc851b06c6 0x33c05186648233 0xd3c156856504c2) (w 0xbc0fe8437018e 0x27c08c819707c2 0xd842c7851b0b32 0x3c427e858906c6))) (q (q (w 0x169c1ec83d701b6 0xe142c18575088a 0xa8c14040a38182 0x2ec1b482b5056e) (w 0x112c2598341067e 0x119c23180130c12 0x199407584df08ca 0x193a009c329013a)) (q (w 0x15dc00980cf01ae 0xb941e7857d0a52 0x4e05184470182 0x10142af81150b01) (w 0xd1c1a1850904c2 0x111c009857306ae 0x55c21b834f0146 0x90c27a81fd043e)))) (q (q (q (w 0x111c2c182310a9a 0x111c28a83e10146 0x1af401740138146 0xf84009842b065e) (w 0xb941eb83850b06 0x892009c0a30182 0xc62063c0a3088e 0x754149820b0bee)) (q (w 0xdcc20280db872e 0x28414883090602 0x8ec331854d0c32 0x103410f815902a6) (w 0xf3c1eb83850f0a 0xf64009852b0756 0x160c17284470182 0xd2078c0a30652))) (q (q (w 0x198c284834f0616 0x43420a853906d2 0x15bc3bb86350a2a 0xf5c1c2858305b2) (w 0xb941ec80130a56 0x12a417080b70182 0x160418a849f0966 0x28c194844701e2)) (q (w 0xfd41ca8096806b 0x3bc1f8840902a2 0xc54250862d006a 0x4c29583ab0afa) (w 0x4b4194858307b2 0xbc406082e5079e 0x28c22380f10b02 0x131c217863c806b))))) (q (q (q (q (w 0x15402b84a50a86 0x139c04f867b0df2 0x15ec3bb836d0a2a 0xd414983930ade) (w 0x15cc0788581025a 0x15f41e58329018e 0x4c29583ab079e 0x160c17280c107b2)) (q (w 0xd605184470ae2 0xd204bc6bd0149 0x14ac04b84f502aa 0x111c1ec83d70026) (w 0x3041c280a305ca 0x82428d40138b06 0x166a01ac4eb0b4a 0x1b1204bc59505e2))) (q (q (w 0x75412c40a38e8a 0x2de06584fc814b 0x30609a81db099d 0x69a024c1db0091) (w 0xb8c1f740c78e26 0x3c61d183f081df 0x4360b581b50e6d 0x68a08ac0170671)) (q (w 0x1b8a00dc1a50036 0x4661a9828b0512 0x28a08fc08b03e1 0x1a6405141318e82) (w 0x10d209bc187031e 0x146439c413985e6 0x50e00b81068277 0xf3c26c414b81ce)))) (q (q (q (w 0x55628c87450c4e 0x10dc20281eb0691 0x596209815784c2 0x8fc302417983c6) (w 0x9d40ac802682f7 0x9d4009417f84ee 0x68e11782728307 0x16fa0d6c7550de9)) (q (w 0x920d7c013030a 0x5ac1084025829a 0x7c20a6c32d036a 0x98c13082390d6e) (w 0x6ee02b8612836f 0x4a0e6c5c303e9 0x6410a81dd018e 0x31e109861504aa))) (q (q (w 0x13ac0e8c44309d9 0x25c1fc41e380ae 0x1a143c680410886 0x119c0b1862d0946) (w 0x78c07d80e308ca 0x9ac28f4041801e 0x3c1f28041012f 0x4c020c6eb020e)) (q (w 0x7a60d58409064a 0x5840f481c90025 0x4220b0c2af0852 0x98c21c806d01ce) (w 0x134013818f031a 0x41a026c1dd01fa 0x9cc13a813300e2 0x4c036c00f0ea6)))))) (q (q (q (q (q (w 0x584003c007009a 0x85404d81e703aa 0x185400a80b10032 0x2ac10982ab018e) (w 0x1a026c1dd04aa 0x64026842d075e 0xaac0638615002a 0x77412a80ab0426)) (q (w 0x1bac3d28622800f 0x7940f38273036e 0x1854063801303ba 0x5612a82130156) (w 0x10e43bd815b0265 0x38420480e70082 0x1bac0d587a50222 0x4c0078273036e))) (q (q (w 0x26c0ee81e503aa 0x185412a80b10156 0x540f380c70426 0xa4420a82fc802b) (w 0x84c30a80070576 0x6600a81e706ea 0x185434587ab0c91 0x541ba8213000e)) (q (w 0x2c400c836503ce 0x19fc070401584aa 0x1e7435f86b306aa 0xe641cb83a7025a) (w 0x79c30a8007002a 0x85410981dd03ca 0x9ca003c255003e 0xb1c01c40158e62)))) (q (q (q (w 0x1bc0c4817c8033 0xe60078012803f 0x10619786bd0169 0x162201bc35b006d) (w 0xe4026c58b0886 0x9c005814280e3 0x2e13a82730c2a 0x51c0208037020d)) (q (w 0x2c090815b0ee6 0x9d413986150006 0x79400a82730f4a 0x84c30a800703ba) (w 0x79c11b81ae800f 0x1e9403687388017 0x79c0058273031e 0x5c094812103ba))) (q (q (w 0x1c2df400b829a 0xde411986450236 0x1e00581dd0bea 0x64425884430a69) (w 0x86434f800f0bce 0x12da005c007046e 0x179c0c88535087e 0x1c34f82190016)) (q (w 0x8cc116821c802b 0x62c2ea85be804f 0x17d4013825f030e 0x1e0058015000e) (w 0x2e1af83630039 0x1ec10284310e21 0x2a410c81070102 0x16fa00ac08f03be))))) (q (q (q (q (w 0x14b41ae401d87b2 0xc342df81f30572 0x6d400e84350872 0x16fa00ec43f0b66) (w 0x9b43c5822d0c0a 0xcb200ec43f003a 0x1062df8037846e 0x1040da81290079)) (q (w 0xf6404986d280db 0x1b403dc1af03e6 0xde0da80370082 0x1662020c3630b1d) (w 0x105c305406d8226 0x1b2040c5a7086a 0x1814040408f8b8e 0xdc1368197045a))) (q (q (w 0x10f404885aa8103 0xdc1368197017e 0x40400a40938b4e 0x1a7c0b180a4802b) (w 0x52030c13f00c2 0x1841b180810126 0x12342cc80d70b12 0x146c04d808f08ca)) (q (w 0xdc1368197045a 0x1cca00ac0070aca 0x9b40cb8015037e 0x1cca00ac113006e) (w 0x9b40cb8015037a 0x8f40cb4015806e 0x182a030c03704da 0x14c410085a70f0e)))) (q (q (q (w 0x8b403080150432 0x5601b826d032e 0x14c410087870039 0x18611680150432) (w 0xba040c01d0029 0x24420b831f017e 0x8f4030822d0102 0x1c74136800c805f)) (q (w 0xdc00e841f046e 0x1de200ac02f002a 0x9cc019815105f6 0x1c74003800d001e) (w 0x10200ec237083e 0xbe2e38589013e 0x116c23282b300fd 0x5c27e8035005e))) (q (q (w 0x159428d818f0356 0x70c003801507ca 0xbe036801d0d6e 0xce27581b30375) (w 0xde00e82370e41 0x66c2cd827908f9 0x1de402b8357025e 0x1a6421c84ed020e)) (q (w 0x1adc0d5818f0386 0x110c00b80370ad2 0x541f2802f0306 0xde00e8237000e) (w 0x1c84020c4430a3d 0x8dc00e802f006e 0x92c017c5bf003b 0xdc0e2807a806f))))))) (q (q (q (q (q (q (w 0xde017801d0226 0xf60e2803d00f5 0xf401386450019 0xbc01b843f0b66) (w 0x314085400d803a 0xf9421f856b0b3a 0x159401a8598803b 0x6ac0e78521003a)) (q (w 0x541f28733001e 0x184a00ec007001a 0x26c0ec852109d2 0x85c10c812f071e) (w 0x104c100841b06ea 0x33436a81ab039e 0x49c1f28733001e 0x1c00a800d045a))) (q (q (w 0x5a40564007803a 0x3c061401d818a 0x1e0038361004f 0x1dd43d5835f06b9) (w 0x10d421b86e907a6 0x16fc20b864d0456 0x341168015002e 0x189c2d64007800e)) (q (w 0x39c0f0400d82a6 0x5612f82630c76 0x13ba017c40d0221 0x1b1201ac4eb087e) (w 0xe1410d4037824e 0x1b6039801280c3 0x462013c0270025 0x1e0c0e64073851e)))) (q (q (q (w 0x1fe2fa86d080f7 0xf2040c12702a9 0x4c201ec0130252 0x17d402d408f824e) (w 0x2463cc843880b7 0x18e002800900c5 0x1bda049c3630185 0x1e82005c0930016)) (q (w 0x6a2049c1210b22 0x644023405f80be 0x26e3bf80d2808f 0x119c228853b0f65) (w 0x18b431c81f6813f 0x2a60e38262814b 0x23413e845f08b9 0x2ec17f81fb0046))) (q (q (w 0x119c03c844b0172 0x8e19580fb0982 0x119c008844b0175 0x27436680fb0046) (w 0x197a011c2290656 0xbec3b3407986b2 0x10340ab870506f2 0x7e11c801e811b)) (q (w 0x2ae27680570a3d 0x16a42c780b70a35 0x262056c4eb0b32 0x12204cc013087e) (w 0x2742e3404985e2 0x2d604e80f28163 0x5fa036c06d0b51 0x543ac40b783ae))))) (q (q (q (q (w 0x1c0ba83c90d8a 0x69c0e0810e802b 0x31620d8436817f 0x1a9c03fc07f07dd) (w 0x3360ad86f0818f 0x110c281800f0a01 0x35e27e80d3887e 0xa60968029049d)) (q (w 0x9a02ec02d00b9 0x93c0ae83f10c6a 0x2c0ab82030822 0x17d408680af000e) (w 0x16fc39b825b04e6 0x9cc2fa810d015e 0x175c3a38074815f 0x684057826103aa))) (q (q (w 0x1cdc0b9821f00aa 0x1d6005800704e6 0x54c12d816500b5 0x69a006c5f5001a) (w 0x1cdc005800d00ea 0x4342c88273021a 0x104c3ab400d84e6 0x6e40da805b0e0a)) (q (w 0xbaa006c00d037e 0xe441b082d70282 0xdd40ba805f033e 0x1a6c06f836480bf) (w 0x45c1a380a880eb 0x541dd805f00ea 0x5d4073825f0e16 0x10dc39d83d30d36)))) (q (q (q (w 0x1d640de800d086a 0x10cc0df81b900b6 0x560df81b900b6 0x5740a982d507e1) (w 0x71c3b4805c80bf 0x39c0a08053020e 0x17c02d8627010e 0x9cc2c8827706c2)) (q (w 0x5d40d681730276 0x9cc00380d90146 0xd9202ec00d002a 0x17e3138087068e) (w 0x41c03180dd0e9d 0xfc40d3806906ca 0x17c39a815d02a6 0x16440ba81ad00ba))) (q (q (w 0x9cc13b80d90146 0x342fa8007002a 0x540b58036802b 0x146a006c007001a) (w 0xf9422187250066 0x156c0f680fe802b 0x561f280150156 0x53c042804b0a25)) (q (w 0x504016801f00aa 0x1b400a810305ba 0xf9402181630876 0x110c2aa401f800e) (w 0xd8400f402d8ab6 0x5bc0c2804d028a 0x17d40bf8171025a 0x17742118439061a)))))) (w 0x49c0c587390492 0x1413081d5043e 0xdc0c382730e9e 0x7e090800d000e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1581239),(5,1990871),(6,117660697714863),(7,16712081601),(9,192),(10,594280738807008921462757474326),(11,1425561),(12,111611974221965),(13,8486322025807343861928),(14,1117021362932006955),(15,8929188008111103123610),(17,20106642457449452346289126998009847822),(18,9740205157030922625030),(19,1974478),(20,614091408131751961142068936856),(21,1085494517682217105),(22,16107618358),(23,1121529913986072753),(26,16644177936),(27,1089973926376087722),(28,2040049),(29,1080962878159519856),(30,16644972717),(31,1062978716488294539),(32,16106922014),(33,117659959230487),(34,1117013116661907613),(35,981887535050621079),(36,284753715345052498620337020950),(37,31131869222130632009891854),(40,4746653355894328173782950527434919),(41,130302598029450),(44,108203104088588605979025455),(45,102816418201768),(48,130304208887976),(53,70126220951324129169359015),(54,1982578),(56,2040014),(57,16711901397),(60,16309199005),(61,132505983983792),(63,132506990477488),(64,1085470326950109358),(65,6899875013319594303622),(68,133055739748507),(70,41377150588619934404333561109649129642),(71,9150675034486515089581),(72,120958829871277),(73,869297544165138585),(75,1966110),(76,128650377511009),(77,981886983817388059),(79,86747548793258855467769878),(81,1089973926577488042),(82,126038633780181514431455287),(86,599228873367184140203526389807),(88,10551947470167238500377),(89,75264561364439886183399594),(90,16624501118824501580341265),(91,1121521664494231712),(94,1026941673333424296),(95,72844237739893265418879118),(96,2353044271366085089298874074783786),(97,2031822),(98,14765695157),(99,16175169712),(100,132506923598000),(101,284753715345052492021589286929),(102,127006882013353),(105,106113073422360),(106,163354646046384696539016463816118745096239),(107,12953255960),(108,75264561364439886183399599),(109,4706091010450892527194492555943958),(113,1771099123350428106766),(117,2066283055127776673814),(118,1085469777194246313),(119,1085497266461343889),(120,1085494517749383337),(121,1771099123350428106769),(122,6288294709540321106910483858055195),(127,16624574905800796888285198),(136,134156526633137),(138,977398781112287406),(142,94904624852840169098043423),(143,1089987120515678387),(149,132505849626805),(150,16242262243),(153,8855504605810728960144),(155,9187320823554715820205),(156,129754922918058),(158,869295894494912657),(160,121510666248348),(162,8560329705972183711912),(164,1035927981128999046),(165,995391185966293136),(179,8855491099955487432747),(187,8744810635517526139046),(188,133605025603765),(189,1085473625216508057),(191,1026926829993549984),(192,39216972464638030314626379749688213642),(194,133057081778349),(200,12550594707),(203,98967590600800),(209,8855306451275885166736),(216,11437823592292419944470),(227,119857237680263),(232,131951059804176),(233,72846340956976084891861126),(236,9039990092836063838415),(241,1080943078560489487),(246,8855473083357954695207),(247,1089973376620331187),(248,1089971177462849682),(249,132502963724445),(251,111829918476942290041921591),(259,117112015798416),(270,136351522848936),(284,1053939631262097546),(299,1117025211692515505),(307,1103507265045233832),(332,1040455773166624934),(334,69520909405732027682111622),(335,68915671633582329186009230),(340,12765561280206010277919),(342,3394610782212584628246),(348,132505983885488),(352,10551803352778528759833),(368,3547423),(371,1085494517279621265),(372,16644784218),(386,133605831123122),(403,136353804386393),(406,106115221545133),(407,1121521666105204940),(426,125359158419656),(441,15705358563),(442,16242229475),(444,1026919683100868776),(447,96768768688143),(472,9187573055373639614641),(474,8707921672960638042284),(498,1425454),(526,1117027414004367540),(541,1753174),(548,1288061931101593622),(550,3514649),(552,3449143),(553,3481903),(554,3514655),(555,3547451),(565,1121530459983323305),(566,11142297321521979711530),(572,16624574910307145563291670),(575,3547439),(577,132504104575136),(580,3547447),(582,3416379),(585,132506923581610),(588,9150454355355659141272),(589,3514715),(595,3514711),(599,599233708074473546525510582444),(604,3449191),(609,3416427),(619,1053945129088696492),(624,3209985700644520189978),(628,113259361722383),(642,133605831188693),(656,2031646),(664,1085473625216540847),(670,1085496718316142761),(671,12952477745),(677,129757070450866),(686,16644489270),(691,604188187982262434311193223190),(715,120959232549040),(735,2031856),(738,2941231),(743,1734183115005848895502),(744,10551947485560669921311),(749,837771247731761298),(750,16375980203),(753,136905506832562),(754,132506923581642),(762,229),(765,1876188),(767,3247018808627060531226),(768,106114617548960),(770,132504104665263),(771,569517707998579937309006938246),(772,3416411),(774,3247018808625449869326),(776,16644882534),(782,9150454355355390812312),(783,1085495067438227601),(784,3449203),(794,1085492868750647503),(805,1026942225639637192),(806,136905305702581),(813,136905573728361),(820,2066283061724846407694),(824,106115221397657),(825,16711909557),(826,136905507037410),(828,188568324718606),(831,125359158263965),(835,1044962121707233446),(839,136905506963666),(843,12765561280205473407007),(844,16712098028),(850,132504104468625),(854,1396214294534086678),(856,8633918497494803005611),(866,1089973926376145066),(870,2066283061724846432270),(874,16376537323),(879,16376488109),(883,1288077325875011598),(884,106115221397649),(886,1085497268072095913),(891,16712098012),(892,12618090910408166268950),(894,136903694680245),(896,16309387445),(903,1103514961828012178),(906,1053944573828915243),(912,132504104665261),(914,1035927976296177703),(924,136355684122804),(925,134156526633132),(926,101716571013289),(927,96768768532615),(930,102816753819818),(931,932341891634348167),(935,8929066406522781909138),(942,1950106471098474522),(947,136902151110825),(948,8892272009660383592600),(951,136905507037415),(954,9187577548526832779416),(961,16175112368),(962,136905507012792),(967,995384038738034832),(977,136902151102633),(979,134156593733809),(985,11437499272096421175318),(990,6825687150680040792090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1632550,get4 s1632550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1632550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xce01684e1012d 0xa4c097839703d9 0xca428f85ff01d6 0x13600380d30886) (w 0x3ac09783950e49 0x10c016804d0a36 0x33c1f280070876 0x4b40068185003e)) (q (w 0x9242ee842302e2 0x87c093818b0e72 0x1c01b818704e6 0x61c206861c803f) (w 0x126201bc0070bba 0x1c13a8277026e 0x4cc30e404d824e 0x48400384390dee))) (q (q (w 0x17e006801680bb 0x1c840e1878f00b9 0x98c026800d04e6 0x13600f805f006e) (w 0x49c127800f0065 0x87c13180cf0242 0xdc12f81d5009a 0x1c21d801f00be)) (q (w 0x19d41de808c803f 0x103434c873b0ede 0xce007801f0bea 0x33413081d50029) (w 0xce408382a701ce 0x34021800f085a 0x58c0ad8159061a 0x7c02d87670392)))) (q (q (q (w 0xcc00386c502fe 0x11aa01bc4170bea 0xdc02d876702b2 0x7f43ba404d803e) (w 0x252026c037009a 0x81202ec30f00fa 0x724083405f8482 0x17402f805b0ece)) (q (w 0x98412f80b701ce 0x7c2fa8037009a 0x166c2218598806f 0x13ac079851a809b) (w 0x744079804080bb 0x19cc362816300ba 0x10c007800707ca 0x6ac0198007001a))) (q (q (w 0x19cc02d87670392 0x68a019c01f006e 0xde00386c50146 0x119c0b184510361) (w 0x10609a80fb0b9e 0x9d424c80810b7d 0x176019800d000e 0x10a02fc0330b7d)) (q (w 0x942364063800e 0x98c000816308b2 0x104067803100ae 0xa84008851b01d6) (w 0x2ec18c831700ee 0x114c22684a70172 0x8a41068485090e 0x14cc2c2855509fa))))) (q (q (q (q (w 0xf942d587250b46 0x1c21d8033064e 0x621f8063001a 0x9cc0ae808100b5) (w 0x13ba008c1cf0c3e 0x7c00680110002 0xcc061805f0066 0x9602085208003)) (q (w 0x94018c0570a41 0x15c011860c804b 0x394012851d0b6e 0xf940008065020e) (w 0x10ec019832700ba 0x138a000c063001a 0x10402b84f70022 0x7c00084ff09e2))) (q (q (w 0x18c006805f07ca 0x1c019855c8003 0x135a000c0010023 0x16fc011c53d01b6) (w 0x9cc10f815302ba 0x20413940258392 0x9402d805f039e 0x3421d83270086)) (q (w 0x40038033003e 0x32c2ce40258022 0x15c33c405f89de 0x18e27d84e30df2) (w 0x2b4031843f00bd 0x41c1f280450a42 0xc9c012800d0876 0x960bc806d0066)))) (q (q (q (w 0x9cc10f81530045 0x9402d81cb0746 0x4400f800d0876 0x10c01983270002) (w 0x17401985bf000e 0x4607c85208003 0x600680170001 0x3c0b384430e29)) (q (w 0x13b200ec3e5003a 0x10fc22184ef001e 0xf9400e80f309d6 0x16942218098803f) (w 0x65400e80128047 0x1d140ac805a803b 0x4c241827504ee 0x9dc01786c4804b))) (q (q (w 0x7401285bf0c9a 0x960b18013000e 0x4326800b0d89 0xce00980070b7e) (w 0x3c022c01d02c6 0x514308405d8026 0x2c09c812d07ce 0x1c8413981cb00b6)) (q (w 0x1040ea8669043e 0x15c02e800104be 0x1140b18195000e 0xd2020c013003a) (w 0x82c10f8273039e 0x33c07b846708a2 0x97c131800f03aa 0x58c00e80410026)))))) (q (q (q (q (q (w 0x3c2ae4041808a 0x2f202ec013000e 0x9cc0e581cf0296 0x17d4131825f0e42) (w 0x2c051405f8026 0x104053843b00be 0x58c012804500ba 0x740098007032a)) (q (w 0x35c009401d8a42 0x114007801c804b 0x171402c401d8026 0x11632d804188da) (w 0x27402ec0170049 0x3c2ae81950a42 0x51202fc013000e 0x18e005812d0f4e))) (q (q (w 0x3c0ca801f0a41 0x73c0d580010026 0x18a00fc05f0026 0x3c10e8201000e) (w 0x7c00981cb038a 0x17c23c81350c22 0x654003800f0aba 0x4c0d581d5003a)) (q (w 0x17e1c38266803f 0x1b1438780090471 0x4c00381110c9a 0x19340f74063805e) (w 0x1c2df802f00c6 0x7e00f81950026 0x18e14383d700fd 0x2c264875d0875)))) (q (q (q (w 0x141404d836b076e 0x19614883550cfe 0x1c0f7808f095d 0x18d203ac1fd0026) (w 0x9141f8876900f2 0x1de2fa801302ba 0xf640f981050301 0x9c03b8379049e)) (q (w 0x42ed800900c6 0x3c03a85f50016 0x7f413b8195000e 0x2600f801304e6) (w 0x82c050800b0875 0xdac1db84c90912 0xcc2ed808b0d1e 0x75434c83cb00c2))) (q (q (w 0xb401181fd043e 0x9240128247000e 0x52031c0130b7e 0x110c081851f013a) (w 0x51414d85890282 0x108c191835f06c6 0x1842ee8439084a 0x2cc02d80050322)) (q (w 0x7bc0f8811f0002 0x9240128063025a 0x242df802d048e 0x75400e8195000e) (w 0x4c13981fd04ee 0x26c3de4009803e 0x159421f856a802b 0x115c07a8258803f))))) (q (q (q (q (w 0xa4202dc47f0912 0xf641eb821d018a 0x10e42fd8013001e 0x18441cb83a30742) (w 0x183409781350526 0x10ec02183270b9e 0x15c00b8363004a 0x157400e8195006a)) (q (w 0x3c2908027000e 0x73c2cb40618026 0xa72031c0610026 0x1bc02980190006) (w 0x9404e85cf00aa 0x4d4009813d0dd2 0xeb40ae815f0c22 0xf64031821d0056))) (q (q (w 0x73c30f80ef05c6 0x157400e852100c2 0x9c0098007001e 0x1641cd861e8007) (w 0x16c02b84bf006a 0x15740ed81350096 0x142a00cc013000e 0x112408e81030256)) (q (w 0x1154246827705ce 0x121c24081ab006a 0x3fc107847900ae 0x1c007855d013a) (w 0x4ac00a402b8026 0x1a9417382730206 0x1484003855d039e 0x1b3200ac013001e)))) (q (q (q (w 0xd402b80f30a7e 0x4bc14c843b002a 0x76c00c86110056 0x740ca84d7003e) (w 0x4b401380230012 0x1484003855d013a 0x3c1f98185043a 0x65400b80250026)) (q (w 0x4c0058000802b 0x87420985668033 0xd8401e804305d2 0x1484003800b002e) (w 0x4c0078019003e 0x240ca801500da 0x56001834f004e 0x100c31a843107dd))) (q (q (w 0xb7c032402b860a 0xdcc37680f10796 0x157401185210056 0x72c15c8125000e) (w 0xae009800f0032 0xf600981cb018d 0xe8c1ca815304e5 0xd2021c0130396)) (q (w 0x1641cd861f0062 0x131423f84b9033a 0x4d41b683b70992 0x8c1e580430c22) (w 0x4c003800f0aba 0x54015812d00da 0x7400480270006 0x97a001c015007a))))))) (q (q (q (q (q (q (w 0x110c2b240158d62 0x110c286402b8ad2 0x110c0cb40318a1e 0x78c04b403b8076) (w 0x70c0e4803a807b 0x102402240438026 0xf8c06a80c1043e 0x130c1dc83b704fe)) (q (w 0xdb4020847706f6 0x16d2020c41f08da 0xe52022c5a30886 0xc088404b80d6) (w 0x15e068809680a7 0xf4012809d01c5 0x108c0218671012e 0xc00e8013082e))) (q (q (w 0x15c01881110356 0x65400480150056 0x10c01e40598006 0x114c0cc8053082e) (w 0x12c02c8259091e 0xac0ed8041008a 0x1b40d5801d000e 0x54001802f025a)) (q (w 0x5600981950012 0x11c0a081c70c0d 0x108c0738089028a 0xd8c2a58091084a) (w 0x9840c585dd025a 0x1c000825f0032 0x2c2017c013048e 0x134020c09d013e)))) (q (q (q (w 0x11e009835f012e 0x1b2020c0410025 0x924012800b008e 0x962025c0030026) (w 0x1ecc240848d00ae 0x132029c0a103b6 0xbb41a78343055a 0xf202bc5e30dee)) (q (w 0x14c33480310206 0x25c02b806d03b6 0xac025843b0142 0x92401d8025005e) (w 0x9cc10f82470482 0x654009801504ee 0x8c0018009003a 0xc0098007005a))) (q (q (w 0xab2001c0030b7e 0xea004c0a5069e 0xf4c32540158482 0x10a421a8437055e) (w 0x760098241082e 0x5600982470029 0x1bf4216815b0075 0xf4c00a832f005f)) (q (w 0xe4001838507aa 0xbe00a802e8097 0x182415986970055 0x58c23283c7006e) (w 0x10c27480e301f6 0x10d421c8417069e 0x25c04e8003032a 0x4c0038039005a))))) (q (q (q (q (w 0x13402581ab004a 0x2c0ca80170072 0x5c4059403786c6 0x9cc00a80470056) (w 0x2c012806d006e 0xb40018195002e 0xd7c01c8013000e 0x5e1b080708017)) (q (w 0x134c24d82a9012d 0x5c02682f103ee 0x103421c806d069e 0xb436f83d50812) (w 0xac003843b0006 0xe4009800b0002 0x29c1788008802f 0xec2004c5d108ca))) (q (q (w 0x2404b40378ede 0xac003843b005a 0x134009800b0002 0x174404b40098072) (w 0x4d41c484bf05c2 0x1e14022836b0736 0x24036876f0cea 0x10ec001802d009a)) (q (w 0x2c000802b000e 0xe400b80150026 0xc01b82728013 0xe400b80150026) (w 0xf43748030806f 0x401586e70892 0x25c0538017002a 0x2c21d8039005a)))) (q (q (q (w 0x121c22a8013000e 0x10ec04b80a7041e 0xac01b806d03b6 0xe4016800b0002) (w 0x4d401bc013000e 0xe4003802d008a 0xe94343403d8026 0x9cc039802f022a)) (q (w 0x5400581950026 0xf401b812f002e 0x172004c0090072 0x15740ca8521016a) (w 0x73c01a81ab000e 0xb0c1e381630192 0x17d436a830d0522 0x16fc1e780130872))) (q (q (w 0x9a005c0030012 0xc3400583a103b2 0xc1e784390daa 0xba2005c0090b7e) (w 0x1824067834b0682 0x17c1da847704c2 0x6ac0e281cb08da 0x10e406486d5069e)) (q (w 0x1c2ae81950bea 0x2c30883cf0026 0x1794159849302c6 0x5e00180090b7e) (w 0xdd4064870104ad 0xf3c00580170702 0x4c00180090b7e 0x16fc0df80c68007)))))) (q (q (q (q (q (w 0x26009800307ca 0x28400f804900d9 0x10ec0008327080a 0x9400980070aba) (w 0x41b180268003 0xa441aa830305d2 0xf5c0df821f0f06 0x5ec30282030a62)) (q (w 0xf9400983d9043a 0x600485bf0006 0xe841f882df004d 0xf9400981bf0002) (w 0x80c21b85bf0006 0x241ec821d0c0a 0x16fc00183e50026 0x1c02881768003))) (q (q (w 0x2e009800307ca 0x52439f80210645 0xf9400981bf000e 0x15400840178006) (w 0x13241708017017e 0x39c03d836d076e 0x10dc03680cf0112 0x2c006801904c2)) (q (w 0x4308801b02c6 0x874298817b0406 0x8c13b8605000e 0x4c0df87830192) (w 0xf641e5800307ca 0x81a000c5bf0012 0x47c19181d305a6 0x1d3c13080050322)))) (q (q (q (w 0x1814003807b0f1e 0xfc40348019001a 0xc1f281bf04ee 0x20c08340058026) (w 0x81c0ea874704c2 0x10dc204841d07ee 0xedc2628621000a 0xa4034861106da)) (q (w 0xfc40b1829f00da 0x57439e81530032 0x409180ed0126 0x32401180090796) (w 0x6fc302878304ee 0xc1f280070b7e 0x193401d40018026 0xc1f281b50f46))) (q (q (w 0x160098001001e 0xfcc02080d90055 0x3c016800307ca 0x178a004c013000e) (w 0x119c17684510d5a 0xcc01580b1055a 0x103437b85dd069e 0x9404e800900da)) (q (w 0x1e8c003803b005a 0x924120821f001e 0xf94002800104e6 0x1a62002c0130006) (w 0x3ac036812f02ee 0xac16080d1013e 0x9404e821f036a 0x193401d832d0492))))) (q (q (q (w 0xb400183e50f46 0x4c0038001001e 0xf940b580328013 0xdfc366400b8006) (w 0x10e4036818b03b6 0x2401883570dee 0x924012800b0056 0xec0da832d043e)) (q (w 0x14016804d0c9a 0xc1f287a3000e 0x25c0098001001e 0x160098001001e) (w 0x4c000800f0029 0x400e86fc800f 0xec00380050bea 0x4c000800f0f46))) (q (w 0x13a000c00307ca 0x10e407480670586 0x6940c9803f078e 0x18040da816d07aa) (w 0xc1f280050002 0x26 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1632550 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),Z3574,(R u65 Z443 65)⟩,⟨Z815,(R u98 Z2145 98),Z3936,Z815⟩,⟨Z1075,(R u98 (R u82 Z2577 82) 98),Z4076,Z1075⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z3111,(R u65 Z130 65)⟩,⟨Z522,(R u34 Z1803 34),Z3718,Z522⟩,⟨(R u82 Z906 82),(R u111 Z2209 111),(R Z3979 u79 79),(R u82 Z906 82)⟩,⟨Z1167,Z2679,(R Z4134 u112 112),Z1167⟩⟩,⟨⟨(R u65 Z237 65),Z1433,(R u64 (R u63 Z3271 63) 64),(R u65 Z237 65)⟩,⟨Z604,(R u34 Z1911 34),Z3799,Z604⟩,⟨Z961,(R (R Z2300 u47 47) u61 61),Z4014,Z961⟩,⟨Z1218,Z2745,Z4165,Z1218⟩⟩,⟨⟨Z345,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3437,Z345⟩,⟨(R Z666 u79 79),Z2044,Z3881,(R Z666 u79 79)⟩,⟨Z1021,(R u127 (R u111 Z2422 111) 127),(R Z4053 u39 39),Z1021⟩,⟨Z1265,Z2859,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),Z2965,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),Z3579,(R u65 Z450 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2157 98),Z3946,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1108 82),(R (R Z2616 u55 55) u59 59),(R (R Z4105 u39 39) u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨Z185,Z1404,(R (R Z3119 u123 123) u128 128),Z185⟩,⟨Z541,(R u98 Z1828 98),Z3724,Z541⟩,⟨(R u82 Z912 82),Z2230,Z3987,(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2690,(R Z4138 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1439,Z3317,Z261⟩,⟨Z615,(R u98 Z1942 98),Z3809,Z615⟩,⟨Z967,Z2309,Z4030,Z967⟩,⟨Z1225,(R (R Z2752 u119 119) u125 125),Z1225,Z1225⟩⟩,⟨⟨Z388,Z1503,Z3464,Z388⟩,⟨Z712,(R Z2059 u112 112),(R Z3906 u39 39),Z712⟩,⟨Z1038,(R (R Z2457 u16 16) u47 47),Z4061,Z1038⟩,⟨Z1277,Z2901,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1369,(R u126 Z2997 126),(R u1 Z92 1)⟩,⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3595,Z497⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2163 98),Z3959,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),Z2636,Z4117,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1424,(R u126 Z3220 126),(R u1 Z205 1)⟩,⟨Z558,(R u98 Z1841 98),Z3756,Z558⟩,⟨Z922,Z2257,Z3998,Z922⟩,⟨Z1190,Z2696,Z4148,Z1190⟩⟩,⟨⟨(R Z296 u66 66),Z1446,Z3333,(R Z296 u66 66)⟩,⟨Z621,(R u111 Z1986 111),Z3837,Z621⟩,⟨(R u82 Z997 82),Z2333,Z4039,(R u82 Z997 82)⟩,⟨Z1229,Z2782,Z1229,Z1229⟩⟩,⟨⟨Z403,(R (R Z1627 u16 16) u31 31),Z3489,Z403⟩,⟨(R Z722 u94 94),Z2076,(R Z3919 u79 79),(R Z722 u94 94)⟩,⟨Z1058,Z2525,Z4068,Z1058⟩,⟨Z1285,(R (R Z2910 u119 119) u128 128),Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),Z3007,(R u65 Z125 65)⟩,⟨(R Z510 u66 66),Z1789,Z3632,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2195 u47 47) u59 59),(R Z3970 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2646 u119 119) u123 123),(R Z4124 u112 112),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1428,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R u65 Z227 65)⟩,⟨(R Z588 u16 16),Z1881,Z3787,(R Z588 u16 16)⟩,⟨Z948,(R Z2271 u112 112),Z4006,Z948⟩,⟨Z1213,(R (R Z2726 u55 55) u61 61),Z4158,Z1213⟩⟩,⟨⟨Z314,(R (R Z1473 u31 31) u61 61),Z3352,Z314⟩,⟨Z650,Z2011,Z3861,Z650⟩,⟨(R u82 Z1007 82),(R u126 Z2374 126),Z4044,(R u82 Z1007 82)⟩,⟨Z1247,(R u126 Z2794 126),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1657 u95 95) u128 128),Z3539,(R u1 Z426 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z2112 u97 97),Z3929,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1069,(R u34 (R u18 Z2551 18) 34),Z4072,Z1069⟩,⟨(R u18 Z1290 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),(R (R Z2960 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z3575,(R u65 Z446 65)⟩,⟨Z817,(R u98 Z2148 98),Z3938,Z817⟩,⟨Z1076,(R u98 (R u82 Z2583 82) 98),Z4077,Z1076⟩⟩,⟨⟨Z159,Z1397,Z3112,Z159⟩,⟨Z524,(R u34 Z1812 34),Z3719,Z524⟩,⟨(R u82 Z907 82),(R Z2220 u123 123),Z3982,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2680,(R Z4135 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1436,(R u64 (R u63 Z3272 63) 64),(R u65 Z238 65)⟩,⟨Z610,(R u98 Z1936 98),Z3803,Z610⟩,⟨Z963,(R u111 Z2303 111),Z4019,Z963⟩,⟨Z1222,(R (R Z2747 u119 119) u125 125),Z1222,Z1222⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3460,(R Z348 u79 79)⟩,⟨(R Z670 u79 79),Z2047,Z3895,(R Z670 u79 79)⟩,⟨Z1023,(R u127 (R u111 Z2425 111) 127),Z4055,Z1023⟩,⟨Z1268,(R u64 Z2870 64),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),(R Z2991 u62 62),(R u65 Z29 65)⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z3582,(R u65 Z452 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2158 98),Z3951,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R (R Z2620 u55 55) u59 59),(R Z4110 u39 39),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1420,(R (R Z3120 u123 123) u128 128),(R Z190 u66 66)⟩,⟨Z546,(R u98 Z1836 98),Z3735,Z546⟩,⟨(R u82 Z914 82),Z2233,Z3988,(R u82 Z914 82)⟩,⟨Z1182,Z2691,(R Z4139 u112 112),Z1182⟩⟩,⟨⟨Z282,Z1440,Z3319,Z282⟩,⟨Z616,(R u98 Z1943 98),Z3817,Z616⟩,⟨(R u18 Z981 18),Z2311,Z4032,(R u18 Z981 18)⟩,⟨Z1226,Z2753,Z1226,Z1226⟩⟩,⟨⟨Z396,Z1506,Z3465,Z396⟩,⟨Z719,(R Z2063 u112 112),(R Z3909 u112 112),Z719⟩,⟨Z1051,Z2488,Z4063,Z1051⟩,⟨Z1280,(R (R Z2906 u119 119) u128 128),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1370,(R u126 Z2998 126),(R u1 Z104 1)⟩,⟨Z498,Z1746,Z3596,Z498⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,(R Z3964 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1126 u94 94),(R (R Z2641 u119 119) u123 123),Z4118,(R Z1126 u94 94)⟩⟩,⟨⟨Z218,Z1425,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z218⟩,⟨(R Z559 u79 79),Z1852,Z3758,(R Z559 u79 79)⟩,⟨Z934,Z2259,(R Z3999 u112 112),Z934⟩,⟨Z1192,Z2697,Z4150,Z1192⟩⟩,⟨⟨(R Z298 u66 66),Z1447,Z3335,(R Z298 u66 66)⟩,⟨Z622,Z1991,Z3840,Z622⟩,⟨(R u82 Z998 82),(R u126 Z2361 126),Z4040,(R u82 Z998 82)⟩,⟨Z1231,(R u126 Z2787 126),Z1231,Z1231⟩⟩,⟨⟨Z404,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3495,Z404⟩,⟨(R Z723 u94 94),Z2077,Z3923,(R Z723 u94 94)⟩,⟨Z1063,(R Z2537 u97 97),Z4069,Z1063⟩,⟨Z1286,Z2912,Z1286,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R u126 Z3010 126),(R u65 Z126 65)⟩,⟨Z512,(R Z1795 u97 97),Z3639,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2196 u47 47) u59 59),(R (R Z3972 u79 79) u112 112),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2647,Z4129,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1429,(R (R u126 (R Z3229 u94 94) 126) u128 128),(R u65 Z231 65)⟩,⟨(R Z590 u16 16),Z1886,Z3789,(R Z590 u16 16)⟩,⟨Z951,(R Z2275 u112 112),Z4008,Z951⟩,⟨Z1215,Z2732,Z4160,Z1215⟩⟩,⟨⟨Z317,Z1490,Z3366,Z317⟩,⟨Z652,Z2040,Z3866,Z652⟩,⟨(R u82 Z1009 82),(R u126 Z2375 126),Z4046,(R u82 Z1009 82)⟩,⟨Z1248,Z2795,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1658 u94 94) u128 128),Z3540,(R u65 Z434 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z2115 u97 97),Z3930,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1070,(R u34 (R u18 Z2557 18) 34),Z4073,Z1070⟩,⟨(R u18 Z1296 18),(R (R Z2938 u59 59) u61 61),(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1337 u94 94),(R (R Z2961 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),Z3577,(R u65 Z447 65)⟩,⟨Z820,(R u98 Z2151 98),Z3942,Z820⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2586 82) 98),(R Z4085 u112 112),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1399,Z3113,(R Z164 u2 2)⟩,⟨Z529,(R u98 Z1826 98),Z3721,Z529⟩,⟨(R u82 Z909 82),Z2223,Z3984,(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2681,(R Z4136 u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R u64 (R u63 Z3273 63) 64),(R u65 Z239 65)⟩,⟨Z612,(R u98 Z1937 98),Z3805,Z612⟩,⟨Z964,(R u111 Z2304 111),(R Z4025 u112 112),Z964⟩,⟨Z1223,(R (R Z2748 u119 119) u125 125),Z1223,Z1223⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),Z3462,Z353⟩,⟨Z671,Z2053,Z3896,Z671⟩,⟨Z1025,(R (R u111 (R Z2430 u79 79) 111) u112 112),(R Z4056 u112 112),Z1025⟩,⟨Z1273,Z2897,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R u126 Z2992 126),(R u65 Z31 65)⟩,⟨(R Z484 u2 2),(R u98 Z1740 98),Z3591,(R Z484 u2 2)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2160 98),(R Z3952 u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1114 82),Z2623,(R Z4112 u39 39),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1421,(R (R Z3122 u123 123) u128 128),(R Z191 u66 66)⟩,⟨Z548,(R u98 Z1837 98),Z3739,Z548⟩,⟨(R u82 (R Z916 u66 66) 82),Z2242,Z3991,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1185,Z2692,Z4144,Z1185⟩⟩,⟨⟨Z287,Z1441,Z3325,Z287⟩,⟨Z617,(R u98 Z1948 98),Z3830,Z617⟩,⟨(R u18 Z982 18),(R Z2327 u125 125),Z4035,(R u18 Z982 18)⟩,⟨Z1227,(R Z2779 u62 62),Z1227,Z1227⟩⟩,⟨⟨Z401,(R u64 Z1619 64),Z3467,Z401⟩,⟨(R Z720 u94 94),Z2064,Z3914,(R Z720 u94 94)⟩,⟨Z1053,Z2499,Z4065,Z1053⟩,⟨Z1282,(R (R Z2907 u119 119) u128 128),Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1381,(R u126 Z3003 126),(R u65 Z116 65)⟩,⟨(R Z507 u66 66),Z1754,Z3614,(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2191 u47 47) u59 59),(R Z3966 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2642 u119 119) u123 123),Z4120,Z1129⟩⟩,⟨⟨(R u65 Z225 65),Z1426,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R u65 Z225 65)⟩,⟨(R Z560 u79 79),Z1860,Z3763,(R Z560 u79 79)⟩,⟨Z935,Z2265,(R Z4000 u112 112),Z935⟩,⟨Z1210,Z2699,Z4154,Z1210⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z3337,Z300⟩,⟨Z628,(R u111 Z1993 111),Z3841,Z628⟩,⟨(R u82 Z999 82),(R u126 Z2363 126),(R Z4041 u112 112),(R u82 Z999 82)⟩,⟨Z1235,(R u126 Z2788 126),Z1235,Z1235⟩⟩,⟨⟨Z406,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3496,Z406⟩,⟨Z735,Z2093,Z3925,Z735⟩,⟨Z1064,(R Z2538 u97 97),(R Z4070 u112 112),Z1064⟩,⟨Z1287,(R (R Z2933 u59 59) u61 61),Z1287,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z3015,(R u65 Z128 65)⟩,⟨Z518,(R Z1796 u97 97),Z3642,Z518⟩,⟨(R u82 Z901 82),Z2200,(R Z3975 u79 79),(R u82 Z901 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2673,Z4131,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R u64 (R u63 Z3269 63) 64),(R u65 Z232 65)⟩,⟨Z595,(R Z1900 u97 97),Z3791,Z595⟩,⟨Z952,(R (R Z2297 u47 47) u61 61),Z4010,Z952⟩,⟨Z1216,Z2733,Z4162,Z1216⟩⟩,⟨⟨Z336,(R (R Z1494 u94 94) u95 95),Z3412,Z336⟩,⟨Z654,Z2041,Z3868,Z654⟩,⟨(R u82 Z1011 82),(R Z2377 u112 112),Z4048,(R u82 Z1011 82)⟩,⟨Z1262,(R u126 Z2799 126),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),Z3542,(R u65 Z437 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z2125 34),(R Z3931 u112 112),(R (R Z750 u31 31) u47 47)⟩,⟨Z1072,(R u34 (R u18 Z2560 18) 34),Z4074,Z1072⟩,⟨(R u82 Z1316 82),Z2947,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,(R (R Z2964 u123 123) u125 125),(R u65 Z26 65)⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),Z3578,(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2154 98),Z3945,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2587 82) 98),(R Z4103 u39 39),(R u82 Z1103 82)⟩⟩,⟨⟨Z184,Z1402,(R (R Z3118 u123 123) u128 128),Z184⟩,⟨Z531,(R u98 Z1827 98),Z3722,Z531⟩,⟨(R u82 Z910 82),Z2229,Z3986,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2682,(R Z4137 u112 112),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1438,(R u64 (R u63 Z3274 63) 64),Z249⟩,⟨Z614,(R u98 Z1938 98),Z3806,Z614⟩,⟨Z966,(R u111 Z2306 111),Z4027,Z966⟩,⟨Z1224,(R (R Z2750 u119 119) u125 125),Z1224,Z1224⟩⟩,⟨⟨Z381,Z1501,Z3463,Z381⟩,⟨Z701,Z2056,Z3903,Z701⟩,⟨Z1037,(R u64 Z2447 64),Z4058,Z1037⟩,⟨Z1274,Z2898,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),Z2995,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z486,(R u98 Z1742 98),Z3594,Z486⟩,⟨(R Z829 u112 112),(R u98 Z2161 98),Z3957,(R Z829 u112 112)⟩,⟨(R u82 Z1115 82),Z2624,(R Z4115 u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨Z194,Z1423,(R Z3123 u128 128),Z194⟩,⟨Z554,(R u98 Z1839 98),Z3741,Z554⟩,⟨Z917,Z2252,Z3996,Z917⟩,⟨Z1188,Z2693,Z4146,Z1188⟩⟩,⟨⟨(R Z295 u66 66),Z1444,Z3328,(R Z295 u66 66)⟩,⟨Z618,(R u98 Z1950 98),Z3835,Z618⟩,⟨(R u18 Z983 18),Z2329,(R Z4038 u39 39),(R u18 Z983 18)⟩,⟨Z1228,(R u126 Z2781 126),Z1228,Z1228⟩⟩,⟨⟨Z402,(R u64 Z1621 64),Z3488,Z402⟩,⟨(R Z721 u94 94),Z2065,Z3916,(R Z721 u94 94)⟩,⟨Z1057,Z2511,(R Z4067 u39 39),Z1057⟩,⟨Z1283,(R (R Z2909 u119 119) u128 128),Z1283,Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R u126 Z3004 126),(R u65 Z117 65)⟩,⟨(R Z509 u66 66),(R Z1769 u39 39),Z3620,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2193 u47 47) u59 59),(R (R Z3969 u39 39) u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2645 u119 119) u123 123),Z4122,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1427,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R u65 Z226 65)⟩,⟨Z565,Z1872,Z3765,Z565⟩,⟨Z936,Z2269,Z4003,Z936⟩,⟨Z1212,(R (R Z2722 u55 55) u61 61),Z4156,Z1212⟩⟩,⟨⟨Z308,(R (R Z1471 u31 31) u61 61),Z3339,Z308⟩,⟨Z634,(R Z2007 u119 119),Z3849,Z634⟩,⟨(R u82 Z1000 82),(R u126 Z2365 126),Z4043,(R u82 Z1000 82)⟩,⟨Z1236,(R u126 Z2793 126),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3538,(R u1 Z415 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2106,(R Z3928 u39 39),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1065,(R Z2539 u97 97),Z4071,Z1065⟩,⟨Z1288,(R (R Z2934 u59 59) u61 61),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1394,Z3071,(R u65 Z129 65)⟩,⟨Z519,(R u34 Z1802 34),Z3716,Z519⟩,⟨(R u82 Z902 82),(R u111 Z2203 111),(R Z3977 u79 79),(R u82 Z902 82)⟩,⟨Z1161,Z2678,(R Z4133 u112 112),Z1161⟩⟩,⟨⟨(R u65 Z233 65),Z1432,(R u64 (R u63 Z3270 63) 64),(R u65 Z233 65)⟩,⟨Z598,Z1905,Z3792,Z598⟩,⟨Z960,(R (R Z2299 u47 47) u61 61),Z4012,Z960⟩,⟨Z1217,Z2736,Z4163,Z1217⟩⟩,⟨⟨Z342,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3434,Z342⟩,⟨Z664,Z2043,Z3875,Z664⟩,⟨(R u82 Z1012 82),(R u127 (R u111 Z2420 111) 127),Z4050,(R u82 Z1012 82)⟩,⟨Z1264,Z2802,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),Z3543,(R u65 Z440 65)⟩,⟨Z814,(R u34 Z2126 34),Z3934,Z814⟩,⟨Z1074,(R u34 (R u18 Z2561 18) 34),Z4075,Z1074⟩,⟨(R u82 Z1322 82),Z2948,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
