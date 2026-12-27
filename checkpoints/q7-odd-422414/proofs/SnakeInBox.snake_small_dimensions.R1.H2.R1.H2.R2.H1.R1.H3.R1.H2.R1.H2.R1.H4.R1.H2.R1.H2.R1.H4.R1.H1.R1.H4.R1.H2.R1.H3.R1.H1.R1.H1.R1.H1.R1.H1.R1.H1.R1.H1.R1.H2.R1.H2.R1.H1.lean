import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 837769598330101906) (lf 1777753) (lf 3449251)) (node (lf 10403094675) (lf 33539064487963) (lf 1843407) (lf 3424615)) (node (lf 121506840682645) (lf 5302181895) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 12550774955) (lf 13893197967) (lf 136905641320629) (lf 131957099724906))) (node (node (lf 13355901063) (lf 16443154581) (lf 136904298930329) (lf 3522871)) (node (lf 1677910035) (lf 35738222026805) (lf 15101206689) (lf 3309941)) (node (lf 53330676293657) (lf 13490512009) (lf 132507057873069) (lf 105565330604086)) (node (lf 11611234445) (lf 132506252353743) (lf 13872528070710125199448) (lf 11611234445))) (node (node (lf 10403045515) (lf 101167352037526) (lf 990912328639266970) (lf 3293509)) (node (lf 88520954929301) (lf 139100906021037) (lf 1612345298024710182) (lf 3539327)) (node (lf 1482921) (lf 12175328513094859710474) (lf 16175177961) (lf 119859653066816)) (node (lf 1384593) (lf 7718199315) (lf 68727329235005) (lf 1384593))) (node (node (lf 9731956875) (lf 136902151184567) (lf 139103322218715) (lf 3391835)) (node (lf 120407060603027) (lf 1441222253865271328) (lf 132506789404841) (lf 100065759117336)) (node (lf 1035927981128999046) (lf 14027432139) (lf 134156727894194) (lf 126458467762266)) (node (lf 63225878454323) (lf 14295916693) (lf 8658067569) (lf 63225878454323)))) (node (node (node (lf 9799024774) (lf 7852171315) (lf 6510288969) (lf 3383707)) (node (lf 12013723795) (lf 1414163272303001626) (lf 53332555800657) (lf 3391851)) (node (lf 8117414157133615939724) (lf 127007083520135) (lf 129207851638955) (lf 1490998)) (node (lf 129205167038635) (lf 53331750412361) (lf 139104933028053) (lf 133057014022256))) (node (node (lf 92919001391241) (lf 31339772698647) (lf 1558296054712647754) (lf 3506491)) (node (lf 3691175943) (lf 68723570860085) (lf 63229100089443) (lf 3449251)) (node (lf 106113677893785) (lf 15638143177) (lf 139104396091597) (lf 128655075131446)) (node (lf 1941677) (lf 123709085556881) (lf 136905641238745) (lf 1941677))) (node (node (lf 13624369291) (lf 35737953558569) (lf 68725987057755) (lf 3162443)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 127008828350631) (lf 102264245534736)) (node (lf 56628540153895) (lf 113813212455051) (lf 1990771) (lf 131954281152576)) (node (lf 1974417) (lf 133605361344659) (lf 14020102025498824769596) (lf 1974417))) (node (node (lf 13892706443) (lf 106115288703129) (lf 121510733389981) (lf 3539291)) (node (lf 120409073868947) (lf 106115490054304) (lf 136905372803241) (lf 131951596797976)) (node (lf 7046897705) (lf 14832771277) (lf 2007157) (lf 136354072559706)) (node (lf 63225878437907) (lf 16443482325) (lf 8658034785) (lf 63225878437907)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 5973286937) (lf 3178789)) (node (lf 14161436819) (lf 103916399648923) (lf 12987084341976316444704) (lf 3457393)) (node (lf 18143888220177) (lf 126457663250566) (lf 1062978719843958954) (lf 1785946)) (node (lf 15771984011) (lf 62127843434513) (lf 1135043461982863540) (lf 138555109113976))) (node (node (lf 1812062219) (lf 1396146674501730326) (lf 14832853203) (lf 3408193)) (node (lf 100065759912082) (lf 68723839311901) (lf 15705358563) (lf 3391869)) (node (lf 123705863905425) (lf 1663051) (lf 1135039063399416012) (lf 105565599039546)) (node (lf 1400999) (lf 8265082710607389065360) (lf 136905574121688) (lf 1400999))) (node (node (lf 95118293049483) (lf 35737953542169) (lf 68725718605853) (lf 3342675)) (node (lf 7969822190145161560200) (lf 7084401006900703232156) (lf 127008761233574) (lf 123154966773776)) (node (lf 15503532199) (lf 129207314768011) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 12953395345) (lf 1744981) (lf 139104664395965) (lf 12953395345))) (node (node (lf 9731940489) (lf 136902151184553) (lf 139103322218701) (lf 3408225)) (node (lf 981886983818403978) (lf 1679561) (lf 1117024664621465768) (lf 1277980)) (node (lf 15637749927) (lf 15906480269) (lf 68727329415253) (lf 131956428636256)) (node (lf 133602945179827) (lf 5973368903) (lf 8657838145) (lf 133602945179827)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 123709622493337) (lf 3162419)) (node (lf 117108525703317) (lf 103366643826842) (lf 15101305041) (lf 3424627)) (node (lf 53328528777233) (lf 7047094345) (lf 68727060930637) (lf 1966192)) (node (lf 7315234859) (lf 132505178595533) (lf 2039929) (lf 7315234859))) (node (node (lf 5033517067) (lf 100617327796375) (lf 121510733373595) (lf 3522881)) (node (lf 31338296188951) (lf 139101174472891) (lf 57731273252903) (lf 3408255)) (node (lf 1008911880453062800) (lf 58829979639883) (lf 13577380161132188991568) (lf 131953878499386)) (node (lf 1581229) (lf 6107603027) (lf 1121530463204868280) (lf 1581229))) (node (node (lf 918828891648401546) (lf 106115288719541) (lf 68725987057693) (lf 3473751)) (node (lf 50031738707987) (lf 35738222010401) (lf 66528037642313) (lf 133050571571216)) (node (lf 12282290311) (lf 5436448843) (lf 134706483716275) (lf 133054732320846)) (node (lf 1080969475229286544) (lf 7852499029) (lf 139104597278908) (lf 1080969475229286544))) (node (node (lf 1204243) (lf 9150449853405433594024) (lf 139103053652125) (lf 3514795)) (node (lf 51131384569869) (lf 1630279) (lf 1925227) (lf 113260167282716)) (node (lf 15637881001) (lf 1504246261309063182) (lf 13724936101522781667380) (lf 128658296356966)) (node (lf 102816619585683) (lf 188022394601542) (lf 3227907) (lf 102816619585683))))) (node (node (node (node (lf 1138823) (lf 1089971177462849682) (lf 6510288981) (lf 3482023)) (node (lf 12013707411) (lf 33539064422427) (lf 1794255) (lf 3457383)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 130307900334283) (lf 133051376877596)) (node (lf 11611234443) (lf 936862535504150670) (lf 139104664576213) (lf 133056611369066))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 136903761928345) (lf 3359035)) (node (lf 1677910023) (lf 35738222026781) (lf 123709890961569) (lf 3252619)) (node (lf 53330676293649) (lf 14564335817) (lf 139104127639757) (lf 113261912113206)) (node (lf 15906218155) (lf 123709085573265) (lf 13872528070710125199416) (lf 15906218155))) (node (node (lf 11476787339) (lf 100617260679318) (lf 1810525) (lf 3342661)) (node (lf 119307280507029) (lf 139100906021021) (lf 128108608643271) (lf 85771570872336)) (node (lf 1482925) (lf 12175328519691929477130) (lf 16175177937) (lf 123158187999296)) (node (lf 1974441) (lf 12470512453668838203410) (lf 68726792364093) (lf 1974441))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 139103053766869) (lf 3440987)) (node (lf 102814874558603) (lf 12953559225) (lf 136904835915977) (lf 105563317338136)) (node (lf 1384489) (lf 14832738507) (lf 134156727763122) (lf 128657491050586)) (node (lf 32439284424723) (lf 14832836821) (lf 8658067553) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 8120967257) (lf 3522833)) (node (lf 14161207443) (lf 1414163272302936090) (lf 53332555800609) (lf 3457387)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 129758144512202) (lf 1523770)) (node (lf 129204227498123) (lf 62127843434569) (lf 139104933028021) (lf 136355548954736))) (node (node (lf 110511187435657) (lf 30239992635415) (lf 1558296054712647706) (lf 3522875)) (node (lf 100615582834835) (lf 68723570860061) (lf 194620672491619) (lf 3187075)) (node (lf 123705863938201) (lf 14564270217) (lf 139104396091565) (lf 131953610063926)) (node (lf 12684992653) (lf 132506252353737) (lf 136905641238713) (lf 12684992653))) (node (node (lf 13624500363) (lf 35737953558553) (lf 53332555816989) (lf 3457359)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 127558852821190) (lf 105562780467216)) (node (lf 56628540137479) (lf 129207314784459) (lf 64329148555315) (lf 133053792796736)) (node (lf 12953428113) (lf 119860996235410) (lf 14020102025498287898684) (lf 12953428113))) (node (node (lf 13892706439) (lf 136902151184565) (lf 139103053766813) (lf 3178845)) (node (lf 120409073868939) (lf 696393) (lf 132506789159081) (lf 133051108442136)) (node (lf 1384615) (lf 15906513101) (lf 68727597867123) (lf 138553095848026)) (node (lf 11289920813158069854226) (lf 14832803989) (lf 8658034753) (lf 11289920813158069854226)))) (node (node (node (lf 10134560903) (lf 12148170901) (lf 8120901657) (lf 3309861)) (node (lf 86321931657363) (lf 102816351084699) (lf 12987084341976316379168) (lf 3482023)) (node (lf 35736342732825) (lf 1646665) (lf 129207784521898) (lf 1835104)) (node (lf 129205167022219) (lf 62128917192781) (lf 1117027414004367540) (lf 129205167022219))) (node (node (lf 5033287691) (lf 1396146124410372118) (lf 14832853195) (lf 3440961)) (node (lf 100065759912070) (lf 106115557187765) (lf 16242229475) (lf 3416479)) (node (lf 123708011454617) (lf 50033081294923) (lf 1080994218401956012) (lf 113262180548666)) (node (lf 1400975) (lf 8855378520966094717072) (lf 136905574121656) (lf 1400975))) (node (node (lf 95118293082253) (lf 35737953443865) (lf 68725987057749) (lf 3359063)) (node (lf 1269787) (lf 9298023808194401697964) (lf 1908841) (lf 126453501706256)) (node (lf 100616656707719) (lf 981897982156300426) (lf 1666395641519816754) (lf 123159127523406)) (node (lf 16174817449) (lf 6241820755) (lf 139104127525053) (lf 16174817449))) (node (node (lf 14026940557) (lf 136902151184537) (lf 123709890863261) (lf 3440993)) (node (lf 981886983751221386) (lf 1745097) (lf 1080992019110232232) (lf 100066027552796)) (node (lf 1515689) (lf 1695823) (lf 68727597867093) (lf 133055940280416)) (node (lf 102816485367955) (lf 5973368855) (lf 3162371) (lf 102816485367955)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 136903762026649) (lf 3408183)) (node (lf 954862087250813074) (lf 103366643761306) (lf 15101304993) (lf 3506547)) (node (lf 53330676293661) (lf 14027399367) (lf 68727060930605) (lf 1982578)) (node (lf 7315365933) (lf 114912858316945) (lf 66528306077753) (lf 7315365933))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 14698569931) (lf 3547567)) (node (lf 48930482233367) (lf 103916399665309) (lf 1612345848116297798) (lf 3441023)) (node (lf 1008911880453030032) (lf 50033081278475) (lf 1657395039200706664) (lf 133053390143546)) (node (lf 1417361) (lf 7718215763) (lf 2072701) (lf 1417361))) (node (node (lf 1171471) (lf 101717107974297) (lf 105181121531399715324264476) (lf 3490135)) (node (lf 50031738707979) (lf 1441222253865304120) (lf 66528037642281) (lf 136349106503696)) (node (lf 15503646887) (lf 6241755211) (lf 134706483585203) (lf 136353267253326)) (node (lf 1466419) (lf 14564368595) (lf 139104060407996) (lf 1466419))) (node (node (lf 5570224147) (lf 9150418326558640242840) (lf 8265136760400524181660) (lf 3539297)) (node (lf 121506840682651) (lf 5302198343) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 15637749897) (lf 1504246261309030414) (lf 13724936103172250435636) (lf 131956831289446)) (node (lf 133603213631667) (lf 188022394601494) (lf 3293443) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 1089973376486105234) (lf 8120901717) (lf 3514795)) (node (lf 14161191059) (lf 32439015923739) (lf 15034171598) (lf 3506535)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 130307900334251) (lf 136349911810076)) (node (lf 15772000427) (lf 1712209) (lf 139104664576181) (lf 136355146301546))) (node (node (lf 84122371432583) (lf 1499191) (lf 1008925627771322520) (lf 3391803)) (node (lf 3691192343) (lf 68723839311931) (lf 1013430876934635680) (lf 3375481)) (node (lf 10625756950164750401552) (lf 15638077641) (lf 139104127639725) (lf 119858981978166)) (node (lf 1548461) (lf 132505178595473) (lf 13872528070710125068344) (lf 1548461))) (node (node (lf 13624270987) (lf 1515577) (lf 53332555817045) (lf 3162439)) (node (lf 119307817394327) (lf 106115557138589) (lf 128108608643239) (lf 1179664)) (node (lf 12081004712) (lf 120410416455883) (lf 16175145169) (lf 126456722931776)) (node (lf 1581201) (lf 133605361361107) (lf 14020102025498824900700) (lf 1581201))) (node (node (lf 9731956871) (lf 136901614297257) (lf 121510733455517) (lf 3473755)) (node (lf 120407060603019) (lf 12953559201) (lf 136904835915945) (lf 119856968712216)) (node (lf 3825541159) (lf 15906480331) (lf 1099011914909499570) (lf 131956025983066)) (node (lf 63225878470707) (lf 16443449557) (lf 8658067521) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 7852236853) (lf 6510288921) (lf 3244315)) (node (lf 12013756563) (lf 1414162721943142426) (lf 53332555735073) (lf 3285391)) (node (lf 8117414157133615890572) (lf 113263121064070) (lf 129758144512170) (lf 1572928)) (node (lf 12550758539) (lf 62128917192783) (lf 136905641074869) (lf 138554572243056))) (node (node (lf 110512261243017) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3350935)) (node (lf 100615582834823) (lf 68723839311925) (lf 194621209362531) (lf 3219847)) (node (lf 123705863938193) (lf 15638012041) (lf 132507057627309) (lf 136351656640566)) (node (lf 15906349229) (lf 123709085524113) (lf 136905641107641) (lf 15906349229))) (node (node (lf 7453250302387237781643) (lf 66524816023607) (lf 68725718605909) (lf 3490127)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 127558852821158) (lf 113259361976336)) (node (lf 1324114368224616454) (lf 129206375243915) (lf 64329148424243) (lf 136352327729216)) (node (lf 16174817453) (lf 133055135768722) (lf 139104664527069) (lf 16174817453))) (node (node (lf 927820697673220230) (lf 136901614280857) (lf 139103322218709) (lf 3318163)) (node (lf 981870491076804746) (lf 696397) (lf 136904835670185) (lf 136349643374616)) (node (lf 12416524455) (lf 14027432077) (lf 66528306159701) (lf 126458870415456)) (node (lf 102816619602099) (lf 16443416725) (lf 8657969249) (lf 102816619602099)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 66526963769369) (lf 3326245)) (node (lf 99516071190675) (lf 846779546229620890) (lf 12987084341976047943712) (lf 3506545)) (node (lf 53328528777241) (lf 5436416071) (lf 1941613) (lf 1884262)) (node (lf 1053944578930204810) (lf 62128917192777) (lf 1135041812513849524) (lf 1053944578930204810))) (node (node (lf 2885902347) (lf 101717107957927) (lf 14832853147) (lf 3473729)) (node (lf 100065692762246) (lf 106115557187757) (lf 16242262243) (lf 3359103)) (node (lf 123708011454609) (lf 58829174317131) (lf 1135037413930401964) (lf 123157785346106)) (node (lf 1368207) (lf 8855446076609772716176) (lf 136905573990584) (lf 1368207))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 68725987057741) (lf 3408215)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 66528037642343) (lf 128652524994576)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 1666395641519685682) (lf 128656685744206)) (node (lf 16174620817) (lf 6241853525) (lf 139104597410012) (lf 16174620817))) (node (node (lf 14027071633) (lf 136901614182553) (lf 139103322218653) (lf 3473761)) (node (lf 1286173) (lf 1745101) (lf 1117020816129196200) (lf 102265050841116)) (node (lf 1384585) (lf 44535523139655) (lf 68727597867061) (lf 136354475212896)) (node (lf 133603213615283) (lf 5973270551) (lf 3187075) (lf 133603213615283)))) (node (node (node (lf 13355835527) (lf 12685058197) (lf 136904298930377) (lf 3424567)) (node (lf 954862087519248530) (lf 102816283967642) (lf 15101272273) (lf 3539315)) (node (lf 35736342700049) (lf 14564270279) (lf 139104396091627) (lf 2031736)) (node (lf 1417387) (lf 132505178595529) (lf 66528305946681) (lf 1417387))) (node (node (lf 11476770955) (lf 101167352135846) (lf 14698569883) (lf 3178821)) (node (lf 48932092846103) (lf 139100906021045) (lf 1612345848116297766) (lf 3473791)) (node (lf 160532187676712) (lf 58829174300683) (lf 1657395039200706640) (lf 138550948364346)) (node (lf 1974445) (lf 7718264915) (lf 68727329366109) (lf 1974445))) (node (node (lf 43431850270731) (lf 136901614297269) (lf 123709890978005) (lf 3539287)) (node (lf 10404224881745549475850) (lf 11806492703664571351072) (lf 136905372803303) (lf 138548129792016)) (node (lf 15503515783) (lf 6241787981) (lf 133605898215603) (lf 138552290541646)) (node (lf 32439284441139) (lf 14832804051) (lf 3129472) (lf 32439284441139))) (node (node (lf 5570256915) (lf 9150449853405299277976) (lf 9298154428528259072156) (lf 3309923)) (node (lf 121506572230805) (lf 6912811079) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 1400875) (lf 1504245711217672206) (lf 139104933028083) (lf 133056342933606)) (node (lf 133602945163411) (lf 188022394503190) (lf 3326211) (lf 133602945163411))))) (node (node (node (node (lf 1204363) (lf 1482805) (lf 5973385241) (lf 3547567)) (node (lf 10403111059) (lf 1414163272303001642) (lf 1843297) (lf 3359083)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 130307900137643) (lf 138548935098396)) (node (lf 102815948431499) (lf 62127843434573) (lf 134706483601589) (lf 138554169589866))) (node (node (lf 110511187370119) (lf 31339772796951) (lf 1794139) (lf 3440955)) (node (lf 3691175955) (lf 33539064504349) (lf 1859683) (lf 3424633)) (node (lf 88521223381137) (lf 14027399305) (lf 130307900154029) (lf 123157516910646)) (node (lf 1417357) (lf 132506252353741) (lf 13872528070709319761976) (lf 1417357))) (node (node (lf 11476885643) (lf 35737953558581) (lf 53332555817037) (lf 3211591)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 128108608413863) (lf 100065222246416)) (node (lf 1368103) (lf 129206509478091) (lf 132506990739664) (lf 128655746220096)) (node (lf 1974465) (lf 133604958691475) (lf 14020102025498824900668) (lf 1974465))) (node (node (lf 13892722831) (lf 136901614297241) (lf 139103053766861) (lf 3490139)) (node (lf 120409073885339) (lf 12953526433) (lf 136905372803273) (lf 123155503644696)) (node (lf 7046766631) (lf 13758980237) (lf 133605831098546) (lf 133055537627226)) (node (lf 63225610002451) (lf 14564368533) (lf 8658034801) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 12416622771) (lf 8120901705) (lf 3326241)) (node (lf 14161240211) (lf 103916399648939) (lf 12987084341976316444752) (lf 3375473)) (node (lf 1318945) (lf 126457260597382) (lf 129758144315562) (lf 1687630)) (node (lf 15772115115) (lf 53331750412305) (lf 139104664330421) (lf 138554706460786))) (node (node (lf 900812294115631238) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3375425)) (node (lf 83573018345606) (lf 68723839311917) (lf 133606435250403) (lf 3375485)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 139104127393965) (lf 138550679928886)) (node (lf 15906218125) (lf 132506252353681) (lf 136904835801273) (lf 15906218125))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 68725718605901) (lf 3162451)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 127558852591782) (lf 119856431841296)) (node (lf 12282306727) (lf 129206509461643) (lf 63228563054643) (lf 138551351017536)) (node (lf 16174653585) (lf 133055538421906) (lf 139104664527037) (lf 16174653585))) (node (node (lf 10035389081661512728588) (lf 106115288604825) (lf 123709890928797) (lf 3375457)) (node (lf 981886983818403986) (lf 178126521466952) (lf 1117024664621465800) (lf 138548666662936)) (node (lf 11342766217) (lf 15906611405) (lf 66528306159669) (lf 128657893703776)) (node (lf 100617462112403) (lf 9003002018649834406036) (lf 8657969217) (lf 100617462112403)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 136904298930389) (lf 3211559)) (node (lf 99516339658901) (lf 103366643826858) (lf 15101305049) (lf 3391859)) (node (lf 35736342732817) (lf 5973286983) (lf 68727060930667) (lf 1917034)) (node (lf 1417261) (lf 62128917192721) (lf 1135043461982617780) (lf 1417261))) (node (node (lf 5033385995) (lf 101717107957911) (lf 121510733439131) (lf 3506497)) (node (lf 1253401) (lf 106115557187741) (lf 1892455) (lf 3383707)) (node (lf 1008894837687255184) (lf 58829979623499) (lf 1135039063399170220) (lf 128655343566906)) (node (lf 11409866894) (lf 1728595) (lf 136904768684216) (lf 11409866894))) (node (node (lf 112711552966797) (lf 66524816023577) (lf 53332555702301) (lf 3424599)) (node (lf 50031738724379) (lf 1581121) (lf 62129454243913) (lf 131951059927056)) (node (lf 127004935774343) (lf 1679437) (lf 1666395090623021106) (lf 131955220676686)) (node (lf 16174817425) (lf 7852466261) (lf 139104597409980) (lf 16174817425))) (node (node (lf 7674566190327676371080) (lf 7084382990303170461848) (lf 139103053717661) (lf 3490145)) (node (lf 51129237069837) (lf 14228750536) (lf 1117024664621220008) (lf 105563585773596)) (node (lf 1908905) (lf 1504246261309063238) (lf 13724918087124272185396) (lf 138553498501216)) (node (lf 133602810945683) (lf 5570617367) (lf 3195139) (lf 133602810945683)))) (node (node (node (lf 11208417415) (lf 16443220149) (lf 123709622395033) (lf 3506487)) (node (lf 1237015) (lf 1548349) (lf 15101272225) (lf 3277173)) (node (lf 53328528744465) (lf 15638012103) (lf 132507057873101) (lf 2064508)) (node (lf 12684992683) (lf 114912858284177) (lf 66527500640313) (lf 12684992683))) (node (node (lf 13624254603) (lf 101167352135830) (lf 14698504347) (lf 3260741)) (node (lf 48932092911641) (lf 103916399599773) (lf 1612345848116068390) (lf 3506559)) (node (lf 1417385) (lf 58829979607051) (lf 1657395039200673872) (lf 113262583201856)) (node (lf 1581225) (lf 6107586579) (lf 68727329366077) (lf 1581225))) (node (node (lf 43431850270727) (lf 106115288719529) (lf 123709890977997) (lf 3359067)) (node (lf 102814874558611) (lf 1441222253865304096) (lf 132506789404873) (lf 1245208)) (node (lf 127005875298439) (lf 7315628109) (lf 134156727894226) (lf 123159932829786)) (node (lf 63225610018867) (lf 16443416787) (lf 8658067577) (lf 63225610018867))) (node (node (lf 10134659219) (lf 1531963) (lf 1843419) (lf 3342691)) (node (lf 121506572230797) (lf 6912860231) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 58827831877675) (lf 14027448523) (lf 136905641320661) (lf 138553901154406)) (node (lf 133603213598867) (lf 188021991850006) (lf 3350935) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbda3c9c38d06ed 0x1adc31747958646 0x18e630386388f2f 0x1aa4353479985c2) (w 0x132a319c6330f37 0x1aa4339479d895e 0x169424a86a78d4e 0x1e8626a85a08f3f)) (q (w 0x182630486b50bb9 0x19bc3d1c6b70d69 0x1e9e24a87a58bba 0x1b4a311c6b70c45) (w 0x1b123d4c77b072e 0x1eb638c87ab872e 0x4f4320866d0c25 0x180c34147af85de))) (q (q (w 0x8fa3d8c4c10d07 0x1a923d9c24302da 0x1ed62ee87a38f46 0x5c427b47b78f42) (w 0x1eee17883548f73 0xe6e1cd839f05ed 0x9021cfc18f036d 0xa5a3dec0ad02b2)) (q (w 0x112c38047bf83f6 0x1afc2ee47c18eca 0x177430386c08d7f 0x1f160c7870a8f87) (w 0xb8424a859f0a7d 0x1f1e317866f0d1e 0x18623e4c1ff0011 0x4f40f586110d56)))) (q (q (q (w 0x186615282da83d7 0x8023e5c21b0b2d 0x68c2eb47cd841e 0x14742a347cf833e) (w 0x1f4e28e850a8fa3 0x19c635886b30ce1 0x1c4a3eac4e70b61 0x19e433b47d78256)) (q (w 0x124c3edc6370fb3 0x1f7e349864a8fbb 0x1f8638985f10e19 0x1872326c6790c99) (w 0x1acc31846018c02 0x394004461d8d62 0x1adc32f40e181c2 0x18a630286288cbf))) (q (q (w 0x199a312c6b30c49 0x38c00446298c52 0x197c35747e381be 0xba40d282d48fcb) (w 0x1aee35d85dc85ab 0xbda3e1c7c30c41 0x176a3f3c47108da 0x1fae16487e98352)) (q (w 0x3be078800701dd 0x195a078c6050c3d 0x1adc32946058d52 0x90a329c6a50c3f) (w 0x119c17b465782b6 0x1fb6205871c88cf 0x102c39647ef8e26 0x187c33747f18e4e))))) (q (q (q (q (w 0x1fd635986b08fe7 0x6fc3fbc1b90289 0x1fee31e82ee8ff3 0x18523fec26f0289) (w 0x6da2ffc13d0bfe 0x8d400486158082 0x60414d8297011a 0x20062be85b48fff)) (q (w 0xad4401c19d052d 0xa640238296900b 0x20263ed82de900f 0x1432405c18f0a1d) (w 0x1acc330480d895e 0x20462ef871e901f 0x16c2409c5eb0e39 0x177c3ba48158afa))) (q (q (w 0x17b43ba48178bc6 0xef438848198bce 0x54427084ce9037 0x207e3418658903b) (w 0x8f2410c1770289 0x208e0ad87f90422 0x6da412c15b099d 0xef43b0482782b6)) (q (w 0xa8c38348298efa 0x1e5c35a482b854a 0xac435ac5dd05be 0x20b626a84be8f2f) (w 0x18560c686150535 0x1c6c417c4a90e2d 0x1dbe254876e9063 0x412419c2130139)))) (q (q (q (w 0x17a43c5483588d2 0x8fa40cc8190ee2 0x1a4241bc0ab03f2 0x20ee29f88398c06) (w 0x1bf43bb84510ebd 0x67c0d6850e8dfb 0xbcc17a83b4907b 0x1a1e35b8686907f)) (q (w 0x9e234cc6a90d31 0xb7235bc13f0286 0x186a30ec5c90c3a 0x76c14b461b8d66) (w 0x83c10b82989083 0x211635585f29087 0x184609e80010c22 0x1a5a423c56b0e39))) (q (q (w 0xf9c04e46978d66 0x212e195802e9093 0x2423c8470e3d 0x6522f9c5f50be6) (w 0x21360db85f5833a 0x213e125824d0dd9 0x18aa1cec39d05ed 0x15ac2e446078c0e)) (q (w 0x214631186ae8c57 0x214e02380490a25 0x10e02180450a25 0x154a42ac24d05c1) (w 0x180c31a48578ad2 0xa7c2ec46038d22 0xe5c29f46358ad2 0x216e28e85d490b3)))))) (q (q (q (q (q (w 0x155a42ec24d0e19 0x118c233485f83ca 0x119e1f2859288c7 0x1752345c6930d15) (w 0x176a430c5db043e 0xa22431c1a9034a 0x1acc344486583ca 0x219e2a185328d13)) (q (w 0x193a434c607050d 0x134c25d464f8d56 0x1926355864890d7 0x1762436c56b0eb9) (w 0x145c2e5486f8572 0x21ce127874c90e3 0x1a0243ac5170a79 0x117c17b46818d52))) (q (q (w 0x1aa615586f688bf 0x76237bc3e305ed 0x5dc27a48778286 0x107417b44f58a8e) (w 0x186e30d866090f3 0x16c42db821b0b29 0x117622e845e8cc3 0x16da22fc4130b49)) (q (w 0x83c13b487b89a6 0x16d40bc84f290fb 0x5dc2db487f8b62 0x220e0c881b69103) (w 0x18f2442c68b09fd 0x18f61778001108a 0x21160ee81e30c21 0x11f2443c21f0b2d)))) (q (q (q (w 0x9ea444c2b9056e 0xbda13dc2e902e6 0x7ec14e488b8756 0x223e0d282e8911b) (w 0xc32448c3e50ba9 0x20242484893863a 0x22561cb84949013 0x90a34ac6790d29)) (q (w 0xfa42af489783f6 0x16c40bc85b49133 0x22760fd85669137 0x169244fc1ef047d) (w 0x15ac3d1c5dd0f46 0x228e3d284909143 0x10a4452c80f0d71 0x186c11748a78bba))) (q (q (w 0x186e1de81e50856 0x22a6199833b0c79 0x22ae192831b099d 0x155a456c36f0a69) (w 0x13ea142c501050a 0x1fcc24a48af8a2e 0x4a417448b187fa 0x1af635e85dc9167)) (q (w 0x106417b46938d26 0x95c17048b5883e 0x21e620b8878916f 0x22b2445c3a71115) (w 0xa5a456c5470352 0x10b245cc215043e 0x5ac0db48bb8892 0x19de34a8676917b))))) (q (q (q (q (w 0x196a34ac7c3045d 0x1a4c32540f181e2 0x13245fc37d0c97 0x138426648c1809e) (w 0x1772462c1551187 0x1ac435986b98d72 0x1ace22c88a28d63 0x902463c6b10b89)) (q (w 0x228a464c15304c6 0xadc45948cb8892 0x190e32182ee919b 0x230a459c2cb1165) (w 0x230e0a2853702ae 0x14e4348c6930d21 0x29409088b08d27 0x196e33c865a919f))) (q (q (w 0x1b02468c1930f91 0x177414688d38c0e 0x188631d862091ab 0x16d246bc7a5091d) (w 0xaac14448d984ce 0x237609982e891b7 0x90246fc7e70bb1 0x16da470c0230042)) (q (w 0xc3c1c148e384ca 0x239626a84ba861f 0x8fa473c1730481 0xcc428948e98116) (w 0x13340b685b691d7 0x55426648ed89ca 0x7c42b048ef89ca 0xc18648f18b02)))) (q (q (q (w 0x8c18648f386a6 0x23de26588f5899a 0x134247cc30b09a1 0xa623dcc4cb0f72) (w 0x13742d848fb843e 0x23fe2be85d491fb 0x16dc480c17109e5 0x16040f885629207)) (q (w 0x190632082ee920b 0x157c2b382150b2d 0x1a9e35385a0920f 0x199a484c49f05d1) (w 0x234c2ee46678cf2 0x234e04c83ee8cf3 0x1434285804b06a5 0x19e633c82889217))) (q (q (w 0x160c486c46d0ba9 0x2446198850a921f 0x10aa3d2c7a50925 0x1752452c5dd114a) (w 0xbfc1bb49138fce 0x245e17f8792922b 0x8f248cc4dd0a8d 0x16d248dc23f003e)) (q (w 0x20c419491d84c2 0x1e862f387a09067 0x2252464c0ad1191 0xb8c41148958bda) (w 0x20262f8880885c7 0x1f1a411c40d119d 0x17ec00047c78bd6 0x17f62fe80008bf7))))))) (q (q (q (q (q (q (w 0x22fbc5f70001 0x184c09e40018bf2 0xbbe31f82ee827b 0x182a2eec6c10bb9) (w 0x1aac32245f98c76 0x17de35685f68c17 0xbba000c6a30001 0x19b42fd42ef8d1a)) (q (w 0x184e33686408bf7 0x17f2307c62d0c1d 0xdac43345fd8c5a 0x18ee2f286188c5b) (w 0x12ea31fc5e31195 0x10143094641903e 0x2441e54645881e 0x1a3619c89148cdb))) (q (q (w 0x236a29ac1a90a69 0xa8c16e46a381ae 0x1ab619c88a68d57 0x1582360c5291225) (w 0x13d240fc3cb0122 0x182431748678a52 0x232e348853c914f 0x194e2d2865307f5)) (q (w 0x159a44cc3dd1131 0x151a467c56107be 0x6b429945358a6a 0x243648688db8bb2) (w 0x17fa48ac03d0209 0x1f94216491f855e 0xaac22880d70b96 0x248617c87b88fcb)))) (q (q (q (w 0x18f2491c57f11f9 0xf2a492c30105f6 0x57c12049278116 0x9040bc84f69253) (w 0x24b645382e09257 0x169a497c62f05bd 0x151c26982e10c66 0x24c61db85628c67)) (q (w 0x5fc3d7493383b6 0x16cc262823c926b 0x22b626e88ac926f 0x232a49cc2b90bb5) (w 0x105c491493b8a2e 0x24f635885c89247 0xb72329c0a50ca5 0x1534215493f914e))) (q (q (w 0x142a4a0c5c90d46 0x68c29b49438a2a 0x194a4a3c513128b 0xbec4544653849e) (w 0x252e2b485509293 0x16924a6c51d1215 0x18e435282dd0c6a 0x3224a7c65d0c3e)) (q (w 0x14643d74951815a 0x145c29c451b8a36 0x236e46d85d492a7 0x137447b49558b12) (w 0x25662b485b492af 0x1ad24adc5c9048a 0x35c4a0495d854a 0x180c29f494188a2))))) (q (q (q (q (w 0x87c2ed495f85c2 0x258e10f859292c3 0x26a4b2c6990cc5 0x259e08681090102) (w 0x258e2ea89630bb5 0x25a648583630a15 0x235a4b5c11b1011 0x11e417b496d871a)) (q (w 0xf8c448447788ee 0x25be0b584cc9123 0x15424b8c4db0a7d 0x12bc4834973877a) (w 0x25de257850a92eb 0x16842d3820b0af1 0x25ee2c2856092f3 0x25f61ae835b06ed))) (q (q (w 0xddc019800d0bf9 0x1ec1e1400d86f6 0x19424bfc3f907fa 0xff403d83c3001a) (w 0xd2c285407b87f2 0xcc1a143c38a3e 0x1242019c37b06ee 0x13321a1c2dd0fb6)) (q (w 0xa6a328c4d1063e 0xa8c4b549818572 0x25dc1b1890a92d7 0x8441014983895e) (w 0x1f424c2c29d0536 0xa6a4c3c3230652 0x262e0c9898981c6 0xf2a4c6c2550c75)))) (q (q (q (w 0xfe24c7c353000e 0x95416d499185fe 0x17242ba85730a36 0x62429b42558b96) (w 0xa6a4c9c5130a16 0x146429c49958312 0x137c29a4997870e 0x14a44b1453585e2)) (q (w 0x266e0fd823c9333 0x33c068807f0139 0x1e8c31a82dc933b 0x11a423282f68c6b) (w 0x144c1b7894488cb 0x19243fd44698a16 0x83c10240338066 0x16d24a2c2430482))) (q (q (w 0x142a4cfc2450802 0x138c26549a18a3e 0x114c201848e9347 0x132c18e88f6934b) (w 0x108c20d82f6934f 0x26ae1f486609353 0x1e524d6c4dd11fa 0x19823cac3e306d2)) (q (w 0x151a4d7c2f309ce 0x20f42ed49b18a3e 0x148c17b483d8a4a 0x26d613985b69367) (w 0xb7a4dbc2a505b9 0x13744d349b9854a 0x162c12e85b29377 0x149416085da937b)))))) (q (q (q (q (q (w 0x270615e85d8937f 0x23410149c38b16 0x19824e2c2970536 0x15424e3c2f3064a) (w 0x250a4e4c6bb0d32 0x9742da49438662 0x149416785da9397 0x273e25388ec939b)) (q (w 0x16da4e8c4e511c5 0x275627489d382e6 0x275e27981410b29 0x20224ecc88b0fa1) (w 0x8444949db854a 0x196c1de89909127 0x222c4d849dd8d7e 0x272e2c089ca9363))) (q (q (w 0x277e0fd8189052d 0x23fa4f0c3c90acd 0x6b42ec49e388c6 0x24a6056892893cb) (w 0x254a4f3c1fb0531 0x7d42b14953871a 0x1a0c25d49e98b02 0x27b632c84a713d7)) (q (w 0x23fa4f7c1a5052d 0x157a4f8c2f70a52 0xaac4a0481f903e 0x27ce0bb84f29283) (w 0xd063fd86490681 0x15442ab82090af5 0x19264aa82f68413 0x23ea01bc0370681)))) (q (q (q (w 0x19dc29e4341842a 0xfe4007830291f7 0x148c4b1400f87f6 0xd1c4d0430385ee) (w 0x11ee179847a92ab 0xbda4d0c2b9052d 0x134c29d49f5878e 0x98417449f78b66)) (q (w 0x184c350857693f3 0x27ee1b186f68aef 0x27f610683d70aed 0x17124ffc57f0abd) (w 0x5324fec5cb13fa 0x536117822d0152 0x207a1ccc3990739 0x224417b439d8962))) (q (q (w 0x19ea448c51d130e 0x5401747998f32 0x1f2c10f82e8930f 0x7fc14e4a018b2e) (w 0x28163da85a69407 0x1252503c6130d41 0x1252504c5390cee 0x57c47c4a0b8816)) (q (w 0x283e0b584ce941b 0x1a6a353c6a70929 0xbd44cc4a118cb6 0x139413a85b69333) (w 0x285618289a29427 0x14fa50bc2f50a65 0x19de1cb88950cee 0xfe250cc3bd07f5))))) (q (q (q (q (w 0x1f2414c4a1b877a 0xc0e3f38302943b 0x176250fc58b0b69 0x148c2ea4a218b16) (w 0x28962c285d89447 0x151a513c6070515 0x1752514c2f706de 0x28ae29485470b52)) (q (w 0x175a516c2710b6d 0xf942ca4a2f8352 0xe5c47d88949463 0x28d60bb84f69467) (w 0x15cc28d4a378652 0xd9c02c4a398aea 0x28ee06b842a86cf 0x28f641c84d30a7d))) (q (q (w 0x2251fc4af0f71 0x276a520c01f0116 0x64428749db8892 0x1cb612b872c9487) (w 0x20ea522c18f0539 0x1f744dc483b89aa 0x12bc28947dd8892 0x292615585ca948f)) (q (w 0x292e26c84db0a35 0xd0a301c60310e9 0xbda1a1c41504ae 0x25aa20ac47308de) (w 0x94416e496b8896 0x84414e42a18542 0xa8c4974a4d8536 0xf6c2af492f8c12)))) (q (q (q (w 0x6440264a4f87ca 0x294e25384ca94a3 0x202a52ac18f0535 0x12bc52745438a86) (w 0x29661ed83ca94af 0x296e45e8161036d 0x21e252ec2cd0bb1 0x249a52fc4171362)) (q (w 0x7d414b492787b6 0x14341b2835294c3 0x281c4bc4a638a26 0x281e13482e892f3) (w 0x7fc14c4a65858a 0x29a616282e894cf 0x29ae08480810219 0x251a536c17102c1))) (q (q (w 0xbda4a3c977095e 0x295c4d38a6f8652 0x16042b04a71895e 0x23414b4a7383ea) (w 0xdbc27a4a758536 0x41c0d5805894ef 0x51c0db4a79820a 0x29f608c86f094f7)) (q (w 0x16c253fc2ab0de1 0x275c43f49ab9356 0x22400449d78cc2 0x157c10a82009503) (w 0x6344c24a838ace 0x180e30189b8950b 0xb7a543c15b0481 0x14da544c2a3022e)))))))) (q (q (q (q (q (q (q (w 0xca42674a8b86de 0x2a3e0f28554951b 0x1552548c5150a1d 0x7941164a938d2e) (w 0x2a5e10a85d6952b 0x2a6600d801d09a1 0xa1a548c17d1521 0x176a154c1dd0552)) (q (w 0x12a42a9452f8a5e 0x2a7627385469537 0x2a7e3e68a6f0b65 0x844288828f0401) (w 0x148c2ea85d706c6 0xa3c21885d89543 0x16cc3e6843b0a26 0x2a8417b8329103e))) (q (q (w 0x15f42b0855f0122 0xb042eb4aa1949e 0x1f3410781450a4a 0x24455085b51136) (w 0x2a862be85610abe 0x2a8e28683650a25 0x802552c3910a7d 0xca42798141031e)) (q (w 0x2a9e2b0855f0122 0x28262f6838d1411 0x2a8a554c63f0e81 0x293c19482f7154e) (w 0x149c0c48510954f 0xd2c2128275028a 0x264a288c20f05e2 0x2a8423f85110876)))) (q (q (q (w 0x2a9c2d987cd149e 0x207c2b0855f0122 0x20e429d4511949e 0x11642484aa78cea) (w 0x17b43ae86f9154e 0x134c38987191412 0x8400b80c7021e 0x644004815d09a2)) (q (w 0x51410882130216 0xbc42d784e5084a 0x269c28a83710a4e 0x120c4bb89470a26) (w 0x10ec21e843108fe 0x157c0488aa1103e 0x144452784010ac2 0x2a9e0b985b28a23))) (q (q (w 0x6240a282f709da 0x10ec54f851314e6 0x293c288881f0786 0x14462b0855f0122) (w 0x143254fc5210a19 0x2ab60c48aab8352 0x1f3444d820f028a 0x14442b080910b6a)) (q (w 0x21a42ee45118abe 0x110c49c4869854a 0xfa42c94aaf8a2a 0x2ace2ed8ab18bae) (w 0x90a55ac1810289 0x1f2a55bc159015a 0x32255cc561119e 0x67c14c4abb805e))))) (q (q (q (q (w 0x19441864abd853a 0x2b0625784d0957f 0xa5a561c2ff0e89 0x2ac44df4ac5842e) (w 0x1342558c2c10a4a 0xb044e24ac785f2 0x2b2e1ee83ca9593 0x21324f2c9e50ba9)) (q (w 0x1432566c1b7030a 0x2b460c28acf8a4a 0x2b4e0c081a50535 0x1d5a562c20f1589) (w 0x1c1a56ac38f072e 0x6da56bc4490896 0x83c1214ad982b2 0x17fc33f84ac95b7))) (q (q (w 0x2b7e19c837695bb 0x2b8613582710289 0x2b5c37d84590ed5 0x21b643687588df7) (w 0x2b8e36e856b0db1 0x31a572c57d0bad 0x14ca424c0cf1092 0x175c0c78ae786de)) (q (w 0x86c5628ae98bb2 0x2bb60c78a6295d7 0x24c2577c18f0a25 0x5cc0a249318ad2) (w 0xbc4179847c95e3 0x1bf637d86fc95e7 0x299e533808f0ac5 0x176257ac5170e2d)))) (q (q (q (w 0x86c573c5d715ce 0xacc57582e895ef 0x2be621b8aca95d7 0x1bc257dc47f0795) (w 0x1840044afd88b2 0x11fc3884aff80ca 0xea41d682f69603 0x2c0e0d181448753)) (q (w 0x70c582c1bd0289 0x2c260c28a9e960f 0x16cc2da83291201 0xf9417989029203) (w 0x294a481c9010b2a 0x11c14c4a5385f2 0x2c2e10a821f1172 0x14ea586c38d0925))) (q (q (w 0x7540a24b0f89aa 0x258442d41d5839e 0xaf42eb49618a3a 0x1e642484b118b16) (w 0x1b7c38685f10242 0x10044d4824504d6 0x110c2c585b10b66 0x1f9c20e85b08f33)) (q (w 0xdbc2a087990e26 0x2c462c589c31622 0x2a9a589c1730b71 0x2c445834aa789d2) (w 0x2c560a08b069623 0x124258bc58b0b61 0xb7431b87d9081a 0x110c23b86f10546)))))) (q (q (q (q (q (w 0x1c4c2f881210bb2 0x9b438686df11be 0x162c122821704d6 0x162c58b85b509ce) (w 0x2c443858b15028a 0x1b0636088788c6f 0x5fc12982fd0f5d 0x1a0c27e82dd0976)) (q (w 0x228c1ae86890c5e 0x1e9c35c86090d7a 0x1bc438681130be2 0xa7c16682c71062) (w 0x1b7c1e885d9149e 0x145429489a905ee 0x81c26984010baa 0x12c427386c10e26))) (q (q (w 0x1c542d4885b0e2e 0x25ac38647af89ba 0xbdc29485d7058e 0x11dc1f187110de2) (w 0x1b0438987af08c6 0x13a427385a9028a 0x18dc2008b110e16 0x21e43cc87128d83)) (q (w 0x2c1c3ca85470a52 0x16ca31bc6c10c6e 0x2c1c2c585d9042e 0x1c4231bc6c10c6e) (w 0xce421646c18672 0x1ebe2b4893c8f33 0x1a4e2f085170d25 0x16bc0bc832909ed)))) (q (q (q (w 0x25ae224871091bf 0x2c46194831d0f39 0x160458ac1510289 0x2c66257855f162f) (w 0x2c6e048848314b1 0x2c6458d8b170ac1 0xd1c4bb8527095e 0x158258bca5705ee)) (q (w 0x133258dc55f1636 0x12bc58d85a9162e 0x13944b74b17860a 0x160458ec1451637) (w 0x120c40f4b1f895e 0x512590c4af05ea 0x251c55081f111de 0x244004834f1642))) (q (q (w 0x2c5c58f856111fa 0x27d258bc30b095e 0x62c4bb8009068e 0xc141858b170346) (w 0xbdc1e3800893eb 0x27d42898aa3069e 0x27d6182830b095e 0x2c640a284e50999)) (q (w 0xbdc1a389770a4e 0x27d42af857f0b02 0xda4fac305095e 0x10a42158405081e) (w 0x1abc30f865f07f2 0x42c37884510b8a 0xedc1e4808f0e22 0x2c5e24183ca806f))))) (q (q (q (q (w 0x15a42cb821f006d 0x2c5c1e48085103e 0xdc4291871f120e 0x25dc2f3851506de) (w 0xd5c4aa83470e32 0xdcc25784f905ea 0x64428940378e3a 0x2458cc34f162f)) (q (w 0x25ba1e3c4af078e 0x68c4b7c14509c2 0x12bc4bb8513128e 0x6b408586f0963f) (w 0x145429b87e5035e 0x5dc2664b218e3e 0x2c960a28b2382a2 0x2c1c590880d030a))) (q (q (w 0x243e4808d0e16 0x177c58f8331069e 0xfb42c187110e3e 0xf1c2af84830b0e) (w 0xdc17b8899119e 0xc2c18289f50e3a 0x2afa01bc2f9095e 0xdc257814502a2)) (q (w 0xf1e00281f7030a 0x176c4fac1a50289 0x5e41204b1f89c2 0x80458f892a9643) (w 0x19b4483881f0b0a 0x141c4c1835305ea 0xc2447b80210046 0xdc02583c70012)))) (q (q (q (w 0x42c53f466d895e 0x29fe0c281449257 0x157c2c382011642 0x19b41a582f7078a) (w 0xc24011802111ee 0xdc25783c70012 0x9fc3e243c78096 0x141e543c7878e)) (q (w 0xbdc1a5866d861a 0x242c1e48008963f 0x233c58f82f10612 0x141c02583c70ace) (w 0x221e3c037095e 0x263c590c3c906a2 0x8542928b14931f 0x263c2af8567120e))) (q (q (w 0xdc17983090ca2 0x12bc1e38aa30a1a 0x2ca6002830c964f 0x23dc09f8a9f09ed) (w 0x160c59480091186 0xd441e2855f0b0e 0x2c9c17b850d006e 0x23cc25783c71546)) (q (w 0x12bc1e38aa3164e 0x12bc58b83c7806e 0x19b42918906962f 0x251a593c4af05ee) (w 0x2ca617a89770a82 0x14e41c5838712f1 0x196430f88390d4a 0x33436f841307f2))))))) (q (q (q (q (q (q (w 0x179c0bc83b707c2 0x160c38c84f70abe 0x295c59485bb0a3a 0x5c0108b2707a2) (w 0x152447b830d09a6 0xdc38782f9095e 0xf1c4bb85150e3a 0x161c2c188c2802f)) (q (w 0x230e17a83c50abe 0x230c17b83c31469 0x68c01b88f7061a 0x12bc1e3851312ee) (w 0x17342204017802e 0x157c2b38907011a 0x104c32948c38792 0x68c2c28b14946b))) (q (q (w 0x2c9e257851312ee 0x104c329823f0e11 0x290404280cd0dbe 0x1f2c2ef83b70122) (w 0x15a4593871f120e 0x2c5c00488c3103e 0xc7418483210ca2 0xf1c4bb801705e6)) (q (w 0x51200bc4af0e3a 0x144c0d1808591da 0xc74184898f12ee 0x15fc01b84af05e2) (w 0x2c0a190c0170b02 0x23dc551897709ca 0x12bc19082f7163e 0x5c2c0857f006e)))) (q (q (q (w 0x5c2578b1c8643 0x194e1208200878f 0xbdc5518185078d 0x12bc00b85810afe) (w 0x171c221892a878f 0x6bc0d686af0b8a 0x14342f086090a2a 0x12bc58481850e32)) (q (w 0x234041870b010a 0xc7418480090f92 0x16041908567078e 0x1c7c00b84af0ad2) (w 0x15840f88510810b 0x14421e3c4af0643 0xf1c0a28acd03f6 0x2a6401188f709ca))) (q (q (w 0x158404880090612 0xdc25780850abe 0x1f3c4064085802e 0x7c447781450a4a) (w 0x12bc2be8aa10ac2 0x2140c58aaa8613 0x51425780170612 0x12bc00b81f111de)) (q (w 0xf1e0d481448317 0x2a8c17b831d11da 0x160410088d10a1a 0x1c00184af0afe) (w 0x62c00b8309010a 0x5c257818b0a22 0x144c551898e8317 0xc240428003006e))))) (q (q (q (q (w 0x62c4678567002e 0xc240428191095e 0x137c17b4017802e 0xbc44a340378a3e) (w 0x2162c2803709ee 0x1584048815d0011 0x137e2c0818b8abe 0x137c0c585870109)) (q (w 0x5c40d18507028a 0x5c3ce84af09a2 0x1f5c08340858322 0x35c22184490de2) (w 0x1c323ebc42f0852 0x93406587130266 0x16842d184010816 0x1b7c3eb86630f36))) (q (q (w 0x2c840478711146a 0x1c240ae87c50012 0xedc52085df047e 0x8842c289070e3e) (w 0x161c10a821f0436 0x137c0c5871d0ad2 0x1e7426984af09a2 0x25dc1988191002e)) (q (w 0x110c2ed4085810a 0x5c40428a7e8317 0x5c3ce84af09a2 0x1824347853a810b) (w 0x147438e87190bce 0x5c3ce84d30612 0x12bc042850d0a2a 0x2a8c0d485368613)))) (q (q (q (w 0x12bc042850d0612 0xfc024810a89bf 0x1f94378815d0012 0x157c38583c50e22) (w 0x177c0fa82110426 0x51444c88cf0b0e 0x137454f80370e3a 0x5c4184871f09be)) (q (w 0xcc400b879d09a2 0x21428685150a26 0x7dc4674309895e 0x5c454f8037028a) (w 0x143400b879d09a2 0xde18484af010a 0x137e179857f147d 0x241c3ebc4e305ed))) (q (q (w 0x157c0a2852509be 0x13440b8809103ee 0x2a8c28680170f3a 0xdc18484af010a) (w 0x51429285968613 0x50c2c2853689bf 0x233c17b84e309be 0x2a8c01b83090ac2)) (q (w 0x13440b880850a1a 0x5e25780170f3a 0x102c01bc5b70e39 0x17a43c840858802) (w 0x24b2184c8170eee 0x137e09085f10496 0x1ec625487b10d79 0x16da3f2c32509ed)))))) (q (q (q (q (q (w 0x104c373481784c2 0x10343ba48c38816 0x6da376c8c30dda 0xbd41d948c38306) (w 0x85411e48d185e6 0x241e347853891df 0x90411e80890409 0x263e1b880589257)) (q (w 0x41c08685db0076 0x29060e68144947f 0x9ac0a24a7f83a6 0x2c7600b871a962f) (w 0xef450c8a110aad 0x2c8613988dc963f 0x2c9e20085b70dd9 0x2ca613982b705d1))) (q (q (w 0x2cae36281230e25 0x176a596c18f1171 0x7440a24b2f8a46 0x2cce009802e9663) (w 0xbda59ac09701a1 0xbd42124b378b1e 0x18b259dc2f11673 0xfc1b3462d8352)) (q (w 0x2cf6595870c86cf 0x2ca2532c12914c9 0x17944dc41298252 0x21d62f088749373) (w 0x21c2315c5df0c55 0x17b458648718bc2 0x2ac60a18ab0961b 0x180a4a9c5ed12a5)))) (q (q (q (w 0x50c57546038bde 0x1ede2f387b695d7 0x25b2450c5df1141 0x179c4b8496d8bda) (w 0x18762f2861c92e3 0x28ca1a1c5e90685 0x17a43534a338bda 0x18ce2f586328d4f)) (q (w 0x22da4a7c5eb129d 0x1405948b78bd6 0x178c4d240b18162 0x265e2f089968167) (w 0x208a4d2c1ff14cd 0x1c54248238be2 0x1f762f887dc94cf 0x25721a1c1210685))) (q (q (w 0x1794434495d8bca 0x2a160d1853290d3 0x2ca646785970ac1 0x187259fc1591289) (w 0x12bc47a461d8562 0x12a425e48f58f3a 0x8c2638a6c9683 0x1d741c786dc898f)) (q (w 0x1b0c1c786f894db 0x12c0d181949687 0xd841a94b458a0e 0xec659c83b0968f) (w 0x2ce63ae82ff0efd 0x9045a4c15b1201 0x133432884f69697 0x134c17c8824969b))))) (q (q (q (q (w 0x1c4c09a86c4969f 0x2d461c68391026b 0x1c425a9c899103d 0xe443a94b558906) (w 0x1a400446d18da2 0x16cc10a823e8ea7 0x2d66155862a96af 0x2d6e2868aa30a6d)) (q (w 0x13425aec1bf0289 0x21c14c4abf957e 0x2d860fd8ab896bf 0x266c59481550961) (w 0x68c14b4b6383f6 0x2d960ad8b4c8347 0x1d625b3c1ed0289 0x1e223acc6d90722))) (q (q (w 0x3b25b4c78d0ad6 0x2dae53a829b0092 0x12ca5b6c4d50b45 0xacc5984b6f82ba) (w 0x1432598c2e9056a 0x2cc43624b718966 0x46c386810f0232 0x2cc603281b68233)) (q (w 0x7ec4cd801f047d 0x54c5b3823e96e7 0x39c3784b75803e 0x2de62098a1896ef) (w 0x85c5bdc2c10289 0x2dfe21b83ca96fb 0x164a5c0c47501d9 0x285e5738ab3142e)))) (q (q (q (w 0x90221cc43916d5 0x16da5c1c01b0032 0xe0a5c2c3250646 0x841864307860e) (w 0x2e26043823e970f 0x2d6a5c5c043073d 0x56c11e4aab9556 0x2e3e0aa8abe971b)) (q (w 0x11642288b010e25 0x177c358862a9723 0x10ac49885c88c57 0x182433386af1263) (w 0x9bc36f4b938d7e 0xadc37881150232 0x46615a82b3028a 0x1ea5cac2ff0e1d))) (q (q (w 0x102c451407b85fe 0xacc0e98144972f 0x1ebc2dc41d3856a 0x2e662f188a28b73) (w 0x2e6420081770b71 0x1c722dcc5e304e2 0xa7c08c85b9172e 0x178c15a82b3028a)) (q (w 0xae438f871308b2 0x1c5a08cc2b70de2 0x16e638d82b7802e 0x28c62d98a310b6d) (w 0x16825ccc27109ca 0x177c28d8a4b081e 0x292e13885b28a37 0x2bc25cdc1e5045d))))))))) (q (q (q (q (q (q (q (q (w 0x292c58b4b9d958a 0x9940a24a4b8b66 0xaf414c4b1784ba 0x2e86241830c973f) (w 0x2e8e131814f0481 0x8f25d2c18114e9 0x15f42d94ba783de 0x2eae25487609753)) (q (w 0x1625d6c2b90bad 0x2ebe08681070076 0x1bc25d8c5e90f4d 0xb1c1744bb381ae) (w 0x2ede2f086bc976b 0x2b3a5dcc1f512f5 0x82c09e4acf8312 0x2d7c004416582ca))) (q (q (w 0x8fc00f821f1616 0x82e10a821b047a 0x1de2547c3bd151d 0xdec1bc82ff0672) (w 0x2ef600382009777 0x5125dfc24d1259 0x2f0e1368bc184ea 0xdea5e2c1fb0ac5)) (q (w 0xab448f4bc785fe 0x11542298642855b 0x247e1a8851288ab 0x24aa5e4c0ad0481) (w 0x15d456e4bcb8a92 0x57447c45758ad6 0x2b760f9829891f3 0x2f3626681771699)))) (q (q (q (w 0x14ea5e7c18d13dd 0x29422dfc5a30b7e 0x3941a88061009e 0x294654c8abe809f) (w 0x16ca5e8c06b1099 0x10842da4bd389ba 0x2c6e2578b1a97ab 0x143a513ca270bb9)) (q (w 0xf2a5ebc51f0696 0x8ca5ecc567119e 0x248c4454bdb828e 0x1fd4407893097bb) (w 0x160413585b49263 0x50c5e981d897bf 0x14540c54be18282 0x34404980b48317))) (q (q (w 0x17ac5df4be3819e 0x2f964d485b6977f 0x2f9e10882150bb1 0x10842c483a90949) (w 0x2fae2be85d897d3 0x1842134c26911b9 0xdbc17b4bed89b6 0x2fc613582e897df)) (q (w 0xb6a45dc65f1175 0x16241cc4bf38c5e 0x2a862578aa08733 0x215a5fac0910401) (w 0x9cc5ea4857894e 0x2fe62578abe97ef 0x2fee0ce81a90a1d 0x2ff610d82170bad))))) (q (q (q (q (w 0x27ca5ffc4a90aad 0x27ce4008ba90652 0x162c27983290b69 0x51c25f4c01937a) (w 0x84410b823c9807 0x13ae27582f6980b 0x1d3a603c14f1255 0x11243b44aa99552)) (q (w 0x263c0854c098f22 0x302e1de8554931f 0x1d6a4c4c18d1311 0x1244249840b071e) (w 0x303e0ad8abe981b 0x1102608c4830d9d 0xbe41c143cd879a 0x305603488bc9827))) (q (q (w 0x143a60bc03d0215 0x63c59845278a4e 0x156c2ae85109663 0x10241c488b08ab7) (w 0x624293455d85f6 0x306603581b69163 0x3034248840b0db5 0x1c145a18a0a981b)) (q (w 0x1e445368a0a9687 0x282e6068b4308b2 0x1b5a536c32d005d 0x1b3656a86cd071a) (w 0x90256acb0b0289 0x102c3c54b0b82e2 0x2d0e2498491072e 0x1dc2606c4e5099d)))) (q (q (q (w 0xca42124c1b8bc2 0x16d42d983e3183b 0x3086224893c983f 0x1b86427872d0dc1) (w 0x1cb642788730dc5 0x239a427c0a50dbd 0x9b42da4873829e 0x15f440f48e78b16)) (q (w 0x309644d81449847 0x2dec4034c278afa 0xb0415e814496f7 0x98c12d81449853) (w 0x68e16081a29857 0x2652615cc2b047d 0x134c04249958582 0x1b6c12686c6985b))) (q (q (w 0x30c61a8850e985f 0x30ce36e84490d9d 0x30aa4b5c96b0e3d 0x76c33c4c2b96ce) (w 0x30de0e78636986b 0x24fa61cc1551255 0x30ee38e8709049a 0x51261ec4dd0b6d)) (q (w 0xd642164c3f84da 0x111c35c87a5101e 0x31065b9800886b3 0x3b2621c1870535) (w 0x2e7a622c003000a 0x310a623c14516ce 0xab422a4c43857e 0x312e10a81449893)))))) (q (q (q (q (q (w 0x3136001800501e5 0x412627c63f0e5d 0x13a42db4c5180aa 0xb3c23c852e98a7) (w 0x5be0b7824088f3 0x14be29282cf15c9 0x15da62ac0970195 0x246c00445778632)) (q (w 0x37c0044c57900e 0x8fc0558bd898b3 0x31762578b8e98b7 0x1c3a62fc1e50cf1) (w 0x183406e4c6196aa 0x14145a940018002 0x2aca06ec5d70bb2 0x2ac004460d952e))) (q (q (w 0x2ace13a8c52952f 0x9b45a9c5810b69 0x93420585a698a7 0x2acc0a245a78be2) (w 0x319615d814498c7 0x46c37c4c67857e 0x7941de855698d3 0x17c408d892e98d7)) (q (w 0x1e1c224876298db 0xb4c0d5810498df 0x158404887cc98e3 0x2fd42b047cd8abe) (w 0x232462e4bf58abe 0x31ce06d85fa98bb 0x145414b85590bad 0x12d428084fb02fa)))) (q (q (q (w 0x5bc0674c75894e 0x6b4286416f84c6 0x31ce06c8c7298ef 0x110263cc5810b65) (w 0x51c5634c7b876e 0xeee1dd863c958f 0x51263ec4330bb5 0x32060bb8c7f833a)) (q (w 0x320e0a182c715cd 0x1586108821f0ac1 0x32162f685e30f19 0x1b12503c2b3140d) (w 0x2a9439c4a7d94fa 0x8fc48d8a968e73 0x50c2c28ae6990f 0xa6440380ec9913))) (q (q (w 0x322e60f85d8900f 0x24aa646c1210dbd 0x323e0aa84e51752 0x45636f81150de1) (w 0x287a648c2ff0ef5 0x20c04d4c9384ba 0x1be422c875c992b 0x325e20686ee8df3)) (q (w 0x1b7a64cc2b70e29 0x24aa64dc6c5023e 0xfac04d4c9d980a 0x109264fc1030212) (w 0x2ea44008a4f09da 0x25e61ec89789943 0x1e9a651c019112d 0x50461c4ca5871a))))) (q (q (q (q (w 0x329e5178ae69873 0x812654c4d51409 0x16f44834cab842a 0x13543db896d0c12) (w 0xe544bc4907871a 0x228c3db86a50726 0x25e626a86091762 0x2c3a44fc0ab113d)) (q (w 0x1b7436a86d70a2e 0x1e045b48a9a961f 0xe5c43a4cad8f12 0x32c628b88c6995f) (w 0x1ba23d4c7a910e9 0x11fc3894875881a 0x310e0718c429967 0x2d5a65ac5ef1549))) (q (q (w 0x2245af4b5784ba 0x2d7e0a08b988113 0x323a486c46d1219 0x17a43cf4b9984ca) (w 0x19de2f686768f3f 0xa6a610c5e31841 0x5045b144398872 0x31d627c8c7496c7)) (q (w 0x157a12ac5ef04a9 0x160c4864c8f895e 0xc8e19189c6921b 0x24ea4e3c1411731) (w 0x32b43bd493b8bc2 0x112c3614b998f16 0x135433b46c38d9e 0x2ed612c8bb4995b)))) (q (q (q (w 0xa525cacb950e29 0x1d8214ac0d303b6 0xe445e34cb785fe 0x32ee0fc80089973) (w 0x1c4a65ec4130dbd 0x102c3bb4cbf94fa 0x330e1cb8c329983 0x30e2603c141180d)) (q (w 0x964534425f84be 0x2d662288b5894d3 0x1b7c37881110d89 0x4440e581448223) (w 0x1c4c65686c48223 0x32f438e4c398e3a 0x32f65da87f8995b 0x1c42662c44b0ed1))) (q (q (w 0x6c414b4cc79766 0x2c3a664cb67047a 0x1de242cc4d510b2 0x1de642c877f0f52) (w 0x304a3d4cc8d0e19 0xb046234859870a 0x61c6234b0f8536 0xa40a24b0f961e)) (q (w 0x247e0c8891e988f 0xa72665c1270205 0x512666c18f03f2 0x46c3784ccf829e) (w 0x212c0634cd18e1a 0xac03b484b8196 0x27860fe89e099a7 0x225ffc3bd17fd))))))) (q (q (q (q (q (q (w 0x4ec0834ccd999a 0x335e31f871e99ab 0x336638786ad0e2d 0x512433c86705ed) (w 0x33764b08cdb8386 0x18d20b2c61302c9 0x9f231ac6090c5e 0x2444744cdf82da)) (q (w 0x23a65f382048123 0xf3a670cac30e7d 0x3a40044ce3811e 0x339e09d8bae99cb) (w 0x33a6046808f0acd 0x33ae38b87990e1d 0x2cf2676c3db05ed 0xf041dd4cef8392))) (q (q (w 0xf0600c884c8777 0x2f425b0cb6116e5 0x5cc55a4cf182b2 0x148c4894cf3836e) (w 0x63414e491385e2 0x33d627688e2853b 0xa6267bc2c716b9 0x2dde14f82b116ee)) (q (w 0x21c25b5cb6b0a25 0x32d43954cf98562 0x1592363c7230d8e 0x296a2b2c3dd07d2) (w 0x86404e4cfb831a 0x1c8267ec0c9019e 0x177c3c64cff8e5a 0x17843c54d018bce)))) (q (q (q (w 0x33643884d038bbe 0x326e64d871299b3 0x21c2162c2c517e1 0x1abc27f87990506) (w 0x1afc304868b0cce 0xce428b85e1176e 0x2fc661a8b928507 0x29da61ac58111f9)) (q (w 0xd8c5fd436986d2 0xb1616281449a0b 0x2fc615580d717e1 0x220257acaf50e31) (w 0x34043c84d0784e2 0x342653287f89a03 0x1c4a457c339115d 0xbc423d4cd199a2))) (q (q (w 0x1c3c1c6871888f7 0x1c742f387189a17 0x343e47287149a1b 0x326a688c5cd0ac5) (w 0x2ecc1444d13838a 0x31a6634873e9a2b 0x25b43a4811b0e01 0x22ba08dc8a318d2)) (q (w 0x44c378496d894e 0x157a089c70d0dbe 0x34024b6c3b712da 0x17943a04c699a06) (w 0x7d455a4d018ed6 0x28764c48a1c956b 0x2ad614d8ab50531 0x1efc4f3804718b1))))) (q (q (q (q (w 0x30360a88c0c9a07 0x28764c48c591439 0x1c7c38b88af0e31 0x345e0b684ce98b3) (w 0x202a68ccc430289 0x2f1268dc36f06c6 0x1dda68ec3dd07d2 0x1b1260dcc851836)) (q (w 0x1c5a08bc6f1022e 0x5cc4f946c18d82 0x3216274854693e7 0x1d6a4efc2c113bd) (w 0x2144351475b90da 0x2b1411f46a396b2 0x2146439814516ce 0x1852436c01915b1))) (q (q (w 0x28ac43c4ad9834a 0x347e10f814496b3 0x21f2516c4e91459 0x2f4c5258b1702e6) (w 0x14b428f84b109ba 0x348632d83fc90fb 0x1d1425d80a50d0a 0x348e67086e30e42)) (q (w 0x7c469185e50e3d 0x27c42108401160a 0x12040e384a7083a 0x24642a384d309d2) (w 0x157c445887910fa 0x1c2243ec4210ac6 0x19041fc4d23909e 0x2ce659c877f0c83)))) (q (q (q (w 0x179467086410e89 0x120426981c71672 0x129c20084b114be 0xce423f8d008c83) (w 0xfec32c868b09f6 0x1cfc3908659814a 0x1d7259cc6e30e8e 0x1e1c377872f0cb2)) (q (w 0x2c5c2408b390bca 0x12bc28a852d1496 0x190448c84dd17a6 0x1004253888b10f2) (w 0xedc20e89f10842 0x11fc40f464190fa 0x17943a246418c82 0x14b466d46598efe))) (q (q (w 0x160444588790a8e 0x1292320c6410b52 0x2d4c0a246ef9116 0x28b437781cd05ce) (w 0x207c2c08144839b 0x1dfe61a81448ddf 0x27c20e6c6410399 0x2bc23eac57d0faa)) (q (w 0x6a42d885b70b02 0x51243eca9d09ce 0x16dc2a381730a5a 0x2c12296c87d05ee) (w 0x160429684e90b02 0x1cfa296c6411116 0xffa3aec75d0bca 0x9b42b18d23076e)))))) (q (q (q (q (q (w 0x27c60a28b17041e 0x12ec342865b037a 0x134c342c4a705fe 0x226c2da881f0cb2) (w 0x11fc29688fd0b62 0x12040e687d50eba 0x179438641cd8c82 0x85c613452d8e3e)) (q (w 0x23fc5f5852b0c83 0x1f54173852c8fab 0x105c2bf85b5094a 0x15142d8452d839a) (w 0x73420b857f0a5a 0x1a142da41cd8e36 0x14b623e88990afe 0x207c2588d0513e1))) (q (q (w 0x5142c082f50b6a 0x1a161b78d05190a 0x11f4296857f1135 0x12c40de86ee88fb) (w 0x142c4f686848a5b 0xd8c2a384e90a5a 0xbfc23e82f506de 0x2fba23ec75d0cb2)) (q (w 0x14b62d885470afe 0x14b426984dd08f9 0x126424b887d082a 0x73438d847f0902) (w 0x1f9c43c887c88fb 0x14b623684711116 0x19662d884e70fcd 0x11f45ef8a2d1481)))) (q (q (q (w 0x125c38d81cd0a5a 0x127c2da41cd839a 0x14b604583ce88fb 0x1a1638f85e10e31) (w 0x512377c18f16d5 0x86c13b475d8b16 0x71c0b982768fab 0x23bc2da487d8436)) (q (w 0xd7c29e48ef84ba 0xe4c337868f0926 0x27b623b810c86bf 0x301a4f8c1af0215) (w 0x142425a4a2d82e6 0x2ba520c38309a2 0x18f2525c003000e 0x246203ec3d300fa))) (q (q (w 0x102c46b43d38352 0x3fc03b48d78bd2 0x18e4357825481ff 0x179415285dd0c12) (w 0x2d4e19884689673 0x232a5b5c60917e5 0x63c45e4bef8a2a 0x4c445a84a497e7)) (q (w 0x6cc0d88a40980f 0x2fec0d28c7c9483 0x33d43f34c358a4a 0x10e42874c7d892e) (w 0x33d60ac839e990b 0xfea680c21b19e5 0x28643a0461f8c3e 0x349660c87529a0b))))) (q (q (q (q (w 0x2f3a693c86d015d 0x32ea5e7cad9046a 0x34a6120823f02b2 0x8fa695c18f14b5) (w 0x56c2684d2d84ca 0x34c63c987489a5f 0x8fa699c3bd1149 0x3a42424d3584b6)) (q (w 0x2bb44c486ee81d3 0xffa69bc48108fe 0x18043028233158e 0xbe42658ac2958f) (w 0x34e64d48ab29587 0x238c2d8887d0b6d 0x12745ac487d89d2 0x219a43ec87d092e))) (q (q (w 0xbd41d389b109c2 0x13ac4ec43a785e2 0x219e1de842e89d7 0x162c2da82170bb1) (w 0x162c5fe85b493b3 0x198c30283fa96b3 0x154450883fe9a77 0x23b426784a705f2)) (q (w 0x1c72508c5b702da 0x10845594d3d8c6e 0x12744e9487d90fa 0x27624e9c4e90a8e) (w 0x34f269fc14510f2 0x350638685eb035a 0x5126a1c8610289 0x6946a1849716b2)))) (q (q (q (w 0x1f84386881313a6 0x2a743f349d39a82 0x19625acc5db0932 0x21f443c8d3f0b9a) (w 0x274c5ac85290a56 0x1c6438687e11026 0x179438f870d0bde 0xd8c1a946598e1a)) (q (w 0x203c069842a8fc3 0x2b144e248138532 0x274e2be856290fb 0x2c4a5acc33110cd) (w 0xbe46974b1389d2 0x66c0cc828a9a7f 0x66e3708cfe8333 0x1d72370c3bd0855))) (q (q (w 0x16dc2d8852b02e6 0x13a40a2452b8a8e 0x18da295c1bd0a56 0xffa295c52b0286) (w 0x914496475d877a 0x35061de89c899ff 0xe9459e83850f49 0xe8438986590742)) (q (w 0x279431b43a18a56 0x14ac1d084430732 0x142c1b0890a8733 0xe961cc870e8743) (w 0x132a295cac50b69 0x14fa6a1c8f70636 0x173440f46918d22 0x11fc240898308da)))))))) (q (q (q (q (q (q (q (w 0x294c50d4983895e 0x134c2cd859f1392 0x1af432d88390a7e 0x1f822cfc3bd0d7e) (w 0x2fec4df89950092 0x294e3e58bc4937f 0x1c3a5f8c45117e1 0x158458a4d458902)) (q (w 0x298c69b8b8b034a 0x63c23f8481095e 0x24c62288930962b 0x133269bc9090b6d) (w 0xffa6a3c147094e 0x1ac42e34d498cb6 0x125c51188789a97 0x2e246204a238b6a))) (q (q (w 0xb044014b8983f6 0x310638f81fb1007 0x2e923b5c8030ed5 0x353638f88038582) (w 0x203c35c88050cb1 0x1e3c19c83bd085e 0x2af40698d450f0e 0x68c5c085da8f0f)) (q (w 0x35343c382c116f6 0x1dac55e8c4108fe 0x60414d41a388fe 0x1e1e23a87ea8ed7) (w 0x138c32882350b6d 0x1dae076876a8f1f 0x34c3cc8d330f05 0x1ae4407876b161e)))) (q (q (q (w 0x19646a2844308ea 0x68c0fc847f0582 0x50c2dd8b011882 0x2a4c35c41a3827e) (w 0x87c10885628ed7 0x20160c28c768f33 0xacc0dc81bf1991 0x2e060978a689527)) (q (w 0x31062428133111d 0x2dbe59881f516dd 0x31de12088930b6d 0x353616b865905c1) (w 0x3142442c8850d79 0x11242484c5188e6 0x233613788cc9a9f 0x31e204ec3eb0139))) (q (q (w 0x1f542db4c7984d6 0x17846a547d58b62 0x10f41e54d4b8a2e 0xa642b388cf011e) (w 0x1a526a8c1f50ac2 0x26a44004d539a46 0x355e1cb84929aab 0x6740d48ae510f9)) (q (w 0x356e32c86089ab3 0x2c826aec15d1831 0x2abc29e4d5f853e 0x2b9a557c3971aae) (w 0x158a6abc1430b16 0x5040fa8ab515f2 0xce44424af9934a 0x159c6748b7e910b))))) (q (q (q (q (w 0x23c1e54b7f8532 0x12c221bc3dd086e 0x1c726b0c297031e 0x1b1c39048119022) (w 0xef419c842e8e43 0x1c3c38887170e36 0x359635885ca9ac7 0x359e20184090c85)) (q (w 0x22da6b4c64b0d19 0xe1c32148b78c5e 0x286439243878716 0x35b60b98c7e9ad7) (w 0x11643d24d6f85d2 0x348435f4d718bc6 0x27b26b9c2ff1a43 0x35924f6c02b00e2))) (q (q (w 0x15ac4634d65854a 0x223e44786589aeb 0x1e8a6bbc4af14c5 0x5126bcc2570826) (w 0x21ec25d4d7b84c6 0x1aec6b986810802 0x2d2243dc2ff0952 0x196435c4b49843e)) (q (w 0x27444498c0c9afb 0x274650d87109127 0x35fe32c892d0e19 0x36060a282b304d1) (w 0x360e2a986971af9 0x1afa46ac1e511a9 0x9645494d858bc2 0x3c45cd4a938ff2)))) (q (q (q (w 0x3c620980a507fa 0x13ca1d2c8910749 0x86c0a24d878652 0x362e0bb87d09b13) (w 0x34203cc0790bf9 0x4c43f388b50056 0x32c19586f69b1b 0x107c181432b818e)) (q (w 0x23ec24946f78832 0x3fe07d80fe91f7 0x1fda504ca090e25 0x28c26c7c1bf03da) (w 0x8dc0f681fb02ee 0x364e0f68b069b23 0x8e40f68ad90289 0xe3449d4d919b22))) (q (q (w 0x176c1c88bee9b2b 0x365e21287e71a8a 0x120c32c811b0e25 0x327c2ed844308f6) (w 0x107402c8a850276 0x10041f28d9705e2 0x16dc2d98a310e32 0x7040bb81c30d8a)) (q (w 0x196414782930302 0xe7c3fc886d18fe 0x8e40f681f903f6 0x8dc65d80ad1706) (w 0x1c642f687128237 0x1c5443d871683f3 0x34da518c6590e36 0x1b1269bc2b902ee)))))) (q (q (q (q (q (w 0x1c4a6cbc719154a 0x1dbc3b64d998f52 0x1dcc58f875e8edb 0x1c644a9871e8edf) (w 0x1c3a4a9c7170e1e 0xbfc3ae4a319462 0x3416682874a963f 0x2a6e3b38a9b0ec5)) (q (w 0x366e6b9882907f5 0x1db63b9876d0edd 0x2a6a3b7c8750ee1 0x18522aac555077a) (w 0x46a30ac11b0472 0x2e2c51847739b22 0xa4458788930966 0x8e404f81fb0c2a))) (q (q (w 0x363c3b9811b046e 0x21d60c98c848473 0x143a449ca090e31 0x25ac389434d869a) (w 0x1b3436887709413 0x1c544188d828da3 0xdb41c147718e36 0xa4460a8b0e9537)) (q (w 0x46c11c8615051e 0x56c481411b8ee6 0x6344288ad9179e 0x364c08d81ed03f6) (w 0x2ed40878b96831b 0x1fdc2ed84430bd2 0x10c440f4239837e 0x33da148c8990abe)))) (q (q (q (w 0x8e611c86158592 0x17a405686ed1145 0x110c5da8241021e 0x1dce12c823d17ce) (w 0x1a4428c6cd11f5 0x17a43b980091106 0x2e9c0e2810f0a2a 0x71c10a8c83176a)) (q (w 0x8f45f384430472 0x1dce0e3871904b2 0x1fc11185cd131d 0x227c11f8137010e) (w 0x232a03fc00903de 0xdac1b2830f0d9a 0x5640e285e905e2 0x71c3b981b502b6))) (q (q (w 0x8e428a81bf028a 0x247c58c848483df 0x22662ec85850966 0x88c08080c1026d) (w 0x30611f88990b9a 0x12cc2218b1910a1 0x14cc06081f117ce 0x56c08785e903de)) (q (w 0x1dcc0ac81c700fe 0x5145da8259038a 0x8e430a8515037e 0x1c740dc81c70e32) (w 0x3060e28a7c80ff 0x6fc0608a690fed 0x7c469a40c1821e 0x7be2b58c0a8203))))) (q (q (q (q (w 0x2e5a11cc4490e3d 0x8e403f871d0612 0x1c7a060c0c100fe 0x12d45b2423995fa) (w 0x2e34477888303e2 0x2e62184c25902b6 0x1aec41c86990ef2 0x7140d88b5b0d7a)) (q (w 0x12cc03f871d1032 0x71c10a81f11696 0x90411f8a8703b6 0x173612c87130372) (w 0x14fc36683971821 0x1af441c871909aa 0x1c7406088190e2a 0x3060e281c70e26))) (q (q (w 0x31e41e280c51839 0x2eda30ac9051396 0x325c3b78b27147a 0x14fc3c0476f9836) (w 0x1af437c887b1072 0x134c36687a50e36 0x1dbc40b8b5b14ca 0x1e9c20088ef0362)) (q (w 0x120c36686150966 0x71412c87130372 0x27c06081c71836 0x1dba30ac10f0b9a) (w 0x1e943d386fb14ca 0x1c4c38c87ab1836 0x43c0e281c704b2 0x31464546158c2a)))) (q (q (q (w 0x1c5237ccc930b16 0xb9406086f90c2a 0xf3230ac5cd04b2 0x143c29b82f506de) (w 0x1a402284b5090a 0x10403f8b650366 0x31400488ef0612 0x50438981b90f7a)) (q (w 0x56c0e38ba70b9a 0x96430a8b8d03e2 0x2b8c33b8b6880ff 0x1f9418386cd0d4e) (w 0x1c4c38e86ed09ee 0x1ce436440c589a6 0x181c41c828d0e66 0x34c24a867b0cea))) (q (q (w 0x164520810b0d9a 0x100421282f5107e 0x31448e8c1f09c6 0x141428485d71836) (w 0x5f441284d109a6 0x349c5c18021109a 0x6e454980af1496 0x2e9c17181410e26)) (q (w 0x84c10a81db038e 0x1fc09b8b8d03e2 0x56c0e2810f0b9a 0x30203fc2590c2a) (w 0x301410f82e31202 0x96403f81c705d2 0x27cc495407f8ff2 0x2f741e940c182d6))))))) (q (q (q (q (q (q (w 0x6ce1c8837a818b 0xb8e0b688430289 0xc1e12e858117a5 0xc2613384210b6d) (w 0x2afc0018a991599 0x2941fe43cd82b6 0x173643c85b68a6f 0x26045f380fb0871)) (q (w 0x1c6221cc2b91342 0x1856304868f0a7e 0x27e233bc57d194d 0xba2353c12f0596) (w 0x1fa12cc259180a 0x46c12046f99a8a 0x1cce00d8ca28df7 0x1c7a39cc41307f9))) (q (q (w 0xb8a3b7c2b71276 0x1c7a0cfc88d033e 0x18c438886f11262 0xb8c16e870c85c7) (w 0x67c4f342e38cb2 0x67e0fd823f0486 0x14cc318c1431591 0x5743284773950a)) (q (w 0x1bee37d823c8ef3 0x99437d47ab829e 0xf142b1415382a6 0x86c13d48518b06) (w 0x220e08b870c90f7 0x26c244cc07f0cb1 0x2b454b48cb85ea 0x24762be855e91f7)))) (q (q (q (w 0x2a7a495c1c70cb1 0xbd448649318312 0x227e12d889e921b 0x353a4c0c5e5136d) (w 0x4b462849a18bc6 0x44608881129363 0x26fa1afc5ed06bd 0xbc41b449b7986a)) (q (w 0x3c612780f086d3 0x35621d2c1c70749 0x108437b49bf834a 0x14c63b985308def) (w 0x1aca3b9c5e11961 0x17bc4af46b38bc6 0x17be2f782de92bf 0x2dfa51ec4711b19))) (q (q (w 0x17b448345658aca 0x17c62f8892c920f 0x16fa43ac98b10e9 0x139450845bf8bce) (w 0x17ae2f586349423 0xb7e16b865905bd 0x35d22f3c5e71951 0x17946b245df8bbe)) (q (w 0x290612e8c008c6b 0x2fa22f6c5ed1949 0xcc43c94a698262 0x101c20886428f27) (w 0x2a1627284b094fb 0x187e31784010c3d 0x158a4a7c94f07f5 0xae414c886f086e))))) (q (q (q (q (w 0xa76075829c886f 0xbdc2ec836f15c9 0x15f427284e31852 0x217642e87089527) (w 0x2ea254bcc290bb1 0x11fc03f4a9f9a2e 0x2b8e69f87149593 0x2d441728bef0bb5)) (q (w 0x343424d86f90e32 0x1c6a172c07f038e 0x1c543d1876f0b3e 0x136c26a84d91472) (w 0x20e438e853d154a 0x104c172871f0d7a 0x71c686871916a2 0x1c7438881350dbe))) (q (q (w 0x4cc56484870df2 0x32dc1bd42e580fe 0xb1c51244db9776 0x71c65e8c688b3f) (w 0x2e544164a2585ca 0x1a0c38e87190e2a 0x9640a3815b0d7a 0x1be41b981bf028a)) (q (w 0x6e40e382e5144a 0x1c440f7871c85cb 0x1d9465c876083df 0x5f44754a258d9e) (w 0x28e6520814491d7 0x50417282610181 0x13945d4825e8183 0x30606082e504c2)))) (q (q (q (w 0x2f9a12fcbb5028a 0x287c5208b8d0946 0xb9413080c1028a 0x30638f81b91132) (w 0xb5412ccb4904b1 0x3044fc888f04be 0x3062f082e504c2 0xae40dc816b1991)) (q (w 0x178406086fb0e3e 0x1c6407a82e504c2 0x1c1c2f087008183 0x30435386f084bf) (w 0x51216ac89905ca 0x4bc5c081bf111e 0x30444c82d504be 0x512060c2e504c2))) (q (q (w 0x27e413081a504b2 0x205a12cc1bf05ca 0x30430a84d3093e 0x1c641c8825905ca) (w 0x96424381350df2 0x9660ad86fa826b 0x32e203fc13500fd 0x192c26d41358c96)) (q (w 0x1fe0e3807e84bf 0x1dac34b85551051 0xb5603f870884c3 0x512021c04317e5) (w 0x10c57642e597ce 0x128e584896e8087 0x2b446bb8bbd1651 0x5145b28185155a)))))) (q (q (q (q (q (w 0x151a251c4af0946 0x2a8c28f83a11902 0x43c08381128aab 0x298c429829a8c2b) (w 0x3bc01d810c8d4f 0x31c4083403b81e6 0x1be612787a281df 0x1fa2380c2c31439)) (q (w 0x214c07947078582 0x43c01d8614902f 0x10602080f29053 0x6da447c8c31099) (w 0x1e9244cc05b0302 0x1ad438648c39412 0x27e642e871c92df 0x290638a8b6d0e39))) (q (q (w 0x2902552cbb3144d 0x1c644fc87b58f6a 0x25362aa894c9593 0x2bf615a8d6f052d) (w 0x23fa1f2c3e50b2d 0x24fa0d6cbeb035a 0x230c3894b0f848a 0x53c0b9899a9187)) (q (w 0x2d260bb8546964f 0x201a424c1391091 0x7d41598b51934a 0x86c10b8b5096cb) (w 0xac439e4b5183ea 0x297237ac82b0dea 0xec083473d8b0a 0x297669281b69057)))) (q (q (q (w 0x2da664d8a65197d 0x2c0e2858b030a25 0x195a4b4c9690949 0x12cc2ab8b7f83b6) (w 0x225c0c549094e 0x2e2e12d889f0f7a 0x26723abcc910ead 0x1e545144b97805a)) (q (w 0x23b4581479587c6 0x6fc59e4a29895e 0xc862c083209733 0xca5d3c4d31805) (w 0x158a019c37706b6 0x5142c28be719da 0x2ed65ca83f886b7 0x2eee36f82570e39))) (q (q (w 0x2ef637882a31a29 0x2f3e0dd81c10289 0x41c14c83ed1929 0x2dae32c8b6a97d3) (w 0x92c6a94bef8e1a 0x5f44424c018e12 0x348c2098d729807 0x44c15d8bce9823)) (q (w 0x5045e74c15838a 0x76c0f68c009837 0x71438686590dbe 0x11d44304c01979e) (w 0x307628a8af50e3e 0x20c426984cd0e29 0x1a2441c84fd0a76 0x1c5c25a86b90d7a))))) (q (q (q (q (w 0x5f44428d4498a3 0x314455a80e70e22 0xa5c0be81b1183a 0x1c6432c8d991802) (w 0x1c5c0e481c5179e 0x8b2600cc151836 0x1c240a3824b0f86 0x1c340ed81ed1662)) (q (w 0x37c14b80090cb2 0x29544c581c5179e 0x1b7c13f8c010f8a 0x71408947c3982a) (w 0x1ac443847c38f86 0x1c5c358cb0108a2 0x1c7c15887190cb2 0x211a600c1c50e1a))) (q (q (w 0x1ae434b855317aa 0x129c0ed81f50e36 0x2d6c14b8ac51172 0x196413f8c010f8a) (w 0x84c51e4c01838a 0xa5c56288b9152e 0x221260ac27f0f8a 0x28f40be89630a2a)) (q (w 0x86c11088b90b1e 0x1c5c6538c891aae 0x300423f8711182a 0x6ec0e481c50cb2) (w 0x28f6240870f179e 0x1c7c32c829f0d61 0x1c5c38c81c5057a 0x2c02358c1c9179e)))) (q (q (q (w 0x1c74315871b1726 0x34c5ea8b910cb2 0x85c38f86b1148a 0xa7c108821f057a) (w 0x1bc46688bcf147a 0x84660d87c3038a 0xa5c0048b6f1555 0x262c53a81c9179e)) (q (w 0x1c4a10fc27f0f8a 0x108449d8871091a 0x27c11789f905b2 0x1fd43008b35018e) (w 0x2435c86bb004a 0x7b40f9820f0e12 0x1c3432c810f03b6 0x23e438a41f3812e))) (q (q (w 0x1a2438784fd1062 0x1c5c25a86b9110a 0x16fc1df8bec891b 0x21745f788a5055e) (w 0x120438e8b611412 0x13fc253833f14e6 0x20e4352870f09fa 0x1af430488850d12)) (q (w 0x71438686590d72 0x2bd438c82070e2e 0x306c633821f0e3e 0x123400587110422) (w 0x39c06f87110012 0xa5c14c817d01a6 0x196438c8af503e6 0x87c38b871f038a)))))))))) (q (q (q (q (q (q (w 0x84460d8c671312 0x2e5e781c90f86 0x1e8a0f9c5690ee5 0x15a420080ad13f2) (w 0x196411180d1018e 0x355c0a18af70e3a 0x31c04f8694843f 0x83c111c70913f2)) (q (w 0x2410f81db03da 0x25c4c4865901be 0x88a10fcc671aae 0x2e7c42181db03da) (w 0x319c32c8d57043e 0x7c598421f812e 0x29d45628009018e 0x27b410f827f0f8a))) (q (q (w 0x319c4c481c50392 0x8440058bcf012e 0x2e08787c31836 0x1c32063cc110dbd) (w 0x2042108c70b12ba 0x1fd46be41cd839a 0x1c7c221871919f2 0x1c3420a86f10fce)) (q (w 0x1e544718144843f 0x87c18384dd018a 0x26b2111c07f056e 0x17ba157c4dd0f2a) (w 0x19642108113114e 0x1bc403f870d0562 0xabc38c871f082a 0x44a183c7e70446)))) (q (q (q (w 0x17242f7856911b2 0x35f430487f50c5e 0x1fc38682b10cb2 0xabc38c83070de2) (w 0x1c7c20a84430446 0xac431542238fce 0xcfe03f83078e1a 0xefe38e871f0de2)) (q (w 0x12365c681f1160d 0x1c6c15b821f048a 0x1f9c20a8223077e 0x2daa111c07f0886) (w 0x1c7c378870d0562 0x88c03f87e7082a 0x17242b48bd28447 0x2dac3fa824513f2))) (q (q (w 0x1794158821f1afa 0x1f9c38f844305ae 0xadc11184150de2 0xefe0e3870c843f) (w 0x25b466c421f843e 0x15a434484810e1e 0x1c642f087730d72 0x110c15b8017043e)) (q (w 0x1f9c38f845d0e22 0x21f4601870e843f 0x1c2c14f89f70902 0x181c407894110e2) (w 0x15a4423868f0d5e 0x1dcc30485dd0d72 0x1c44221871715ea 0x1c6c20a86f108ba))))) (q (q (q (q (w 0x1c642f08223043e 0x186a27fc7e70e3e 0x18a443245bf9766 0x17961558bb31476) (w 0x25ca30dc1e50d45 0x21d43f08469094e 0x18ac2ef829f0a2a 0x1a5c221871d108e)) (q (w 0x1ae440789410e16 0x1c4430486af0e36 0x12042ee860708ba 0x1f9c38f87190bc2) (w 0x13fc20a86f1043e 0x10a41ba853e88d3 0x26ac1de83ff09a6 0x1c3459084971a46))) (q (q (w 0x1c3c221829f0562 0x1afc32d868f0902 0x182438d86b9101e 0x1c7c2f0845d0e22) (w 0x1bc4111821f0fce 0xcc44054223882a 0x203c4a0870b0852 0x181c22e87110d72)) (q (w 0x1c6c20a86f10bba 0x11a411185cb0a2a 0x87c27f86090d5e 0x1f9c38f87190bc2) (w 0x117438883bd0886 0x1c6a111c21f0e36 0xabc38e84430c56 0x1f9c38f8223043e)))) (q (q (q (w 0x4cc0e982e8843f 0x9144fc824f0dbe 0x28d2157c71d0e12 0xac41df4375877a) (w 0x1f9c38f8223043e 0x187210fc4150de2 0x88e378870d0226 0x88c0e387b50e31)) (q (w 0x105422186df049e 0x204438e821f0e3e 0x1c2438d87e7108e 0x1c3412288dc8447) (w 0x1a9414f82b10b46 0x1c6c26a86090c56 0x74c1348a7e877f 0x88c1df8719060e))) (q (q (w 0x110c384861b0e16 0x1bc438f845d0e22 0x1c7410f8715082a 0x1c6c3f388471022) (w 0x1c7c221871d067e 0x1c6c20a86f10fce 0x196422187ae83a7 0x1054378870d0562)) (q (w 0x2f52111c7e70e3e 0x2c3c2da430784ce 0x88c1838113092e 0x1c34158865903a6) (w 0x1c7c20a86f100fe 0x244421442238fce 0x172c38b8515077a 0x1abc6c2866710e2)))))) (q (q (q (w 0xcfe38c85e10c12 0x12cc19f829f0ddd 0x199c4a0870b0886 0x1824357871b1b0a) (w 0x1774303845d0e22 0x1f9c38f87190bc2 0xefe20a86f1043e 0x5f4699829517fd)) (q (w 0x1c5c57a883109fa 0x1c2c19f829f077e 0x181c34486971282 0x177435c86670d5e) (w 0x1c642f08d850c12 0x1c7c22e87110886 0x1c6c20a86f10fce 0xa5610f87150966))) (q (w 0x1c441de848119b1 0xcfe38d845d0886 0x2c4c0a282b30ddd 0x2bbc1b182f707d2) (w 0x12cc20a845d1262 0xcfc24b81d3043e 0x1d3852a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,12550545441),(6,123624987840968476690931730),(7,103375185313602399072010312),(11,16309379303),(25,6774587279018832520536411041497158),(27,127557845844088),(29,544759510679549847462451773586),(32,981886983751221391),(33,8670987648019868377257),(39,1058466319492587659),(60,224859992965126),(61,6937411062853300212682058814324815),(62,28110587807869520008265734),(63,1581239),(66,127555697647705),(68,103366643605651),(72,116010826260627),(78,995394484165582994),(88,12215058583),(89,1585335794821406800),(96,131954348843137),(98,9187573055923462873261),(99,6715299460350502297679),(110,76473561196237182259921067),(112,120407060603014),(116,1008919578779279507),(119,5111711971772808855189187672096916),(120,4464630018281725943833),(127,66800826086393288456257672),(128,1094475326912929942),(136,810740302373650465),(137,105563586494497),(138,85772108308513),(139,85771571175457),(140,123158255870139),(141,1121499123834839191),(148,1121502422637977753),(154,4722875446257688649742),(158,222104838832168),(166,93702598165047054264844328),(169,1121499123834757255),(178,35364179619045444489150503),(183,7969817691493806317718),(197,139100838273117),(198,9298280512273448853643),(204,1414190210337841178),(205,1116998272919207993),(207,1094477526070411414),(209,626468390340880109158291398829),(214,1139547611231649965),(217,12322933991431280402446),(230,1135039612349063282),(233,73148314116923716133150848),(234,16174710929),(245,34456378341592113233592338),(247,13651707627107813056562),(249,1103450635766685788),(252,16107962497),(260,921139219441970303187357958226),(261,134702725259445),(264,105565599539232),(271,127008694313160),(273,1089994819714482359),(284,138548934877277),(298,7708107968796173888456230609363004),(300,1121523313359126711),(303,70730646931584805994356750),(304,8458364038432407622423863372963890),(308,1013416031648391321),(317,74960522106096258303393944),(321,37783101309053563839307835),(322,7505387856700126030729720984199195),(328,134156727894237),(330,1090003066320298184),(334,120409074057355),(336,96718788228419618550841369),(340,11585118260682304167978),(342,1842040971433844776),(343,9150670551777742864441),(347,16309346410),(354,9187347838004714799261),(362,1581110),(367,175926223011872),(369,41875611032558429487893728408874778650),(370,1139531664017686696),(375,220457719136328),(385,76473708765686172778922184),(387,1121530462734835865),(388,1121523865665069209),(391,69520909405732027682111622),(400,1121529913650462901),(401,1135044011537080521),(405,66800678634040638034854036),(416,134702725243034),(417,4464548965583463874585),(422,1062978718434410635),(428,4722803382066446860314),(429,626471110239488793536271581352),(431,1855545175393804320),(435,111611974123661),(436,1117025214175879373),(442,38690090862214756103020569),(451,1837530776011939919),(460,9335174030109896728768),(461,116562259992721),(462,9003105611338009493716),(463,129205166981262),(464,8707921672962785812686),(466,9335174030111171772494),(467,76473708761182573151494313),(468,123709286916241),(472,67707852726712808970059920),(477,4243124977508542398470),(480,8633913987296360743047),(481,1085496717980950733),(483,15906275496),(486,8523413688831779987629),(489,1121528813870252205),(498,1135043461982658740),(522,123709890822301),(539,9335151513209727836338),(540,76472048338016765945921697),(554,1837537373954220104),(558,123709890977992),(559,13872528070710124806169),(561,139103053766856),(562,121510733349021),(563,1117027414004408500),(571,139103053611165),(572,139101979648157),(573,1008927827197239452),(574,1121530462734844065),(582,1094507216105832631),(593,614091710400100371090334187688),(611,128106460790951),(621,100953940049995798590119950),(623,53330676473881),(629,76473450479738445022986409),(634,9150670557827942711496),(648,9187577560622870315190),(653,7626495532557135621407211329585192),(659,1058458625931321514),(661,9187577545776241746090),(662,133055538421911),(663,9335174031210683146397),(664,73148867591322213893497014),(666,9298244509318174605513),(667,1540279455770402841),(673,1085496716839960763),(682,72846451619429427644571828),(685,9187573052623585460403),(686,4722803375469108658198),(688,133605830926517),(690,8966135554847280685234),(698,37783396502000237560561704),(699,297140974715045566830726447156),(719,1139544311153041589),(723,13872496536165609381943),(732,15503081578),(735,386272052268963335925299339286),(742,1121523865665241272),(750,3539072),(751,563016481593196636),(754,3164365417939493855907297339301917),(755,544997684231733304),(757,76472675203001665288863776),(758,508960090113040416),(759,1441214007528095776),(760,53330676482080),(761,213856219643910),(762,128655344099466),(763,216055242899462),(764,3547409),(765,222652312666118),(766,224851335921670),(767,224853617901608),(768,3449143),(769,37783101309046965024546848),(770,3449175),(771,3547451),(772,3383424),(773,3187015),(774,9335169527061367193779),(775,3350817),(776,1918659564040838266886),(777,222656742391880),(778,66498004475290311619412001),(780,11806492736650255753272),(783,176486179553302),(784,3547447),(785,3383611),(786,3416379),(790,15906717905),(792,9335142475223409205418),(793,596758433233301074223644999712),(794,563009333223759931),(795,139104932995244),(796,3547457),(797,1441220604597854264),(798,3099395317538511470598),(799,563003285842886688),(800,76473745663667472048791724),(801,224306009833544),(802,222659225526348),(804,76473745650166570851860680),(805,2744448),(806,3514703),(807,3187027),(808,127008761258150),(809,56221839824645732097507474),(811,127005875388566),(812,1572993),(813,3514711),(815,3383643),(816,9298280542513307254996),(819,3514715),(822,8043735295270669844679),(824,3121505),(827,9335174031211019190460),(828,576493741612089370),(832,3449191),(833,3481959),(834,16913399937),(835,3383659),(836,3416427),(837,3481963),(838,12322906983029065515087),(840,70376328331344),(841,563012083009781840),(842,576491542320398358),(843,3416435),(844,3449203),(851,71032730812578761813745834),(852,7084252354570109820987),(853,96718788228419618752167965),(854,4722848418613416312911),(857,563003285641101341),(858,70373106745376),(859,1116998273120780461),(860,3408000),(861,3440768),(862,3473536),(863,3506304),(864,128657490829387),(865,8043483056850581823504),(867,911196412064095052748571549750),(870,1080977169931051089),(872,1080987069696835665),(880,1558308699163549722),(886,136354475475033),(887,8670987648018660417692),(890,1135009371148263485),(891,9335142501614574313625),(892,4722911482202137485337),(893,1121499123901980838),(894,1135030266030686301),(896,1139544308938154118),(899,139102986395821),(912,911196412064140109638250856502),(918,1116998270905163831),(921,1094477526070321287),(924,1540297597712015382),(926,1139544311152943261),(937,113809252540550),(939,1080990368231456839),(940,8929151952371149840465),(941,9298276038911934242894),(942,1540294300586786838),(949,576524531696025650),(950,4908922549543589551587588256972822),(951,1135040712263213136),(952,8929278100444950724658),(953,563013732679901276),(956,127008761258119),(959,75264598474125007253766312),(963,1139534413736288413),(967,75264155684704996470218931),(969,12323339334091253866566),(971,576529476142497821),(972,133604757184693),(973,3449209),(974,1094503917638443206),(975,36574286124865180886564896),(976,13872496542763753201752),(977,576527280542253112),(978,576514084792041504),(979,576514084523606048),(980,105563317608481),(981,1121499123901980841),(982,131951059804241),(984,4722884455657577693222),(985,100617260703894),(987,544999334170386520),(988,9150666051479267770566),(989,1053962173196869770),(990,101167351931015),(991,1094478076094898346),(992,8855419025868775497821),(993,102814538932257),(994,15771983930),(995,124523824041332732282282016),(996,1094477525801844870),(997,1135043461982617785),(998,9003105606937009922230),(999,139104596893867),(1000,1139543212648366288),(1001,1139543212648317130),(1002,75264192533143952200892568),(1003,1121524415823773900),(1004,3514721),(1005,2892097),(1006,37782510941179012280967200),(1007,3481935),(1008,995415378242396298),(1009,102814874558598),(1010,1117024664621293736),(1011,139103322218696),(1012,139102986404013),(1013,139102986444973),(1014,16643792985),(1015,16644833369),(1016,1117015865104736310),(1017,2892119),(1018,3416445),(1019,12953485480),(1020,1581236),(1021,213310893555784),(1022,869296444989079705),(1023,6936818046562217599110),(1024,1139547611231617208),(1025,139100771688595),(1026,129207784415405),(1027,8043627195683594010770),(1028,3579082729848245288992),(1030,1094504467595583658),(1031,3416411),(1033,126037453512867799282442322),(1034,1139547611231748312),(1035,8670987648018525937810),(1036,136355549806721),(1037,14630674515),(1038,132506654916777),(1039,1099011914909565140),(1040,15637840044),(1041,3579028676757112152089),(1042,127558852591799),(1043,127005875323022),(1044,4462669912695872074095269986320417),(1045,544759510679549847462585991314),(1046,13208413754460270542886),(1047,128650578813027),(1048,133056611278947),(1049,116560246309013),(1050,66196252509633430609363084),(1051,842274297670213779),(1052,3481969),(1053,15680308989933459923024),(1054,1139539913106604205),(1055,1080987070167130256),(1056,103366643761203),(1057,102816753819802),(1058,17833685210871661313736710),(1059,138555109056627),(1060,37222278560237887437003879249375002760),(1061,455612715245090992391564951686),(1062,1053944578527314058),(1063,10200997911),(1064,1139544311086096562),(1065,129207784136843),(1066,11806492734451232464928),(1067,1666466567536140338),(1068,932356183070220359),(1069,1139544862318485724),(1070,105565331071033),(1071,13651108582383788974135),(1072,139104060407989),(1073,16980345005),(1074,11585073225236054728730),(1075,1558308699096301594),(1076,562985691509047338),(1077,1612416766616289350),(1078,100616723685511),(1079,1139544860908855483),(1080,14020088508102268911676),(1081,12282306710),(1083,1080969475833266320),(1084,136904298930380),(1085,614092313313290003285789638808),(1087,9187577558973267247304),(1088,136903694680233),(1089,105563586428961),(1090,4722852930459380867114),(1091,1135043461982617789),(1092,66801195268999683409158331),(1093,132506252378321),(1094,1094477526070542490),(1095,1053944578997272718),(1096,1139543212648243404),(1097,72543813804668712628379680),(1098,12987016787981636993041),(1099,1094477526070509718),(1100,102815948390415),(1101,136905573990569),(1102,1094498968359362743),(1103,100617461899411),(1104,563016481593032760),(1105,576514084792107040),(1106,576511335945879578),(1108,27506161805062804009533446),(1109,127007620407462),(1110,76171514199766513923891408),(1111,109412398870107956041179215),(1112,1058458625931436205),(1113,1139516820946133145),(1114,123709622419609),(1115,1855549571292463129),(1116,134702725243050),(1117,15237573608169932406810),(1118,11409891470),(1119,576504187979350030),(1120,61057026490673648194666635),(1121,9298167939321503023136),(1122,1085494518957400233),(1123,576529479565672540),(1124,100616656593031),(1125,1085496718383653069),(1126,869297543762387097),(1127,133605831123122),(1128,1080981022584717456),(1129,73752592536779443454320793),(1130,4722884429266077171738),(1131,66526963794000),(1132,1121530462130856089),(1133,9335151511563212128460),(1135,131957033476281),(1136,109413756493959),(1137,1121523865061089449),(1138,13208413754460270772294),(1139,1139547609419391129),(1140,9335142493365619548306),(1141,129207783481387),(1142,1121523315976634537),(1143,1121515066753458342),(1144,1121529913046130869),(1145,8043708269824413597895),(1146,8966176093294126809288),(1147,1044962122311254216),(1148,127008761307271),(1149,100615582834826),(1150,1121530463808970968),(1151,1139547611231781084),(1152,9187577558973266985127),(1153,623997044361407791257462669479),(1154,1121529911972389045),(1155,37783396483986388673036367),(1156,1013429226123526328),(1157,8707921672962785788108),(1158,9335147007963584798933),(1159,1139544312227045589),(1161,1139544861915750605),(1162,66497229585940075653529739),(1163,12322934004627232383050),(1164,1121528814205984976),(1165,101167352135815),(1166,1139547611231699154),(1167,129207784661131),(1168,9150666051479267770439),(1169,9187573055923462873301),(1170,3099408830539973672970),(1171,119861331779735),(1172,1040432681274515591),(1173,1974401),(1174,70373106712608),(1175,576496490391011357),(1177,134156726722611),(1178,264944558653512676857186967592),(1179,75264635322574957228515506),(1180,1139540462862344379),(1181,68727060914256),(1182,576529479565541436),(1183,576496490458316832),(1185,129207783759947),(1186,8929061901822569136274),(1187,76171292834334579537576138),(1188,27506161805062803942424582),(1189,1666466560019808338),(1190,76473450479738995181469876),(1191,5131994359914411224210022936608790),(1192,65288746488181016082055303),(1193,111230473644551600941629537),(1194,1085496717980852429),(1195,9187564043226314293448),(1196,136903694680181),(1197,940909693458729988909940834361),(1198,68723839295520),(1199,4169432579004432842784),(1200,1139543212648267957),(1201,9335169527061367455956),(1202,3039579),(1203,544757697290793403921059741836),(1204,4787230566592869173743951543910560),(1205,138553095626845),(1207,105561706692640),(1208,1657391190909780009),(1210,76171477315286115515269330),(1211,1094504467595583690),(1212,2596455474971368998528150712025120),(1213,1139544311555596466),(1214,1504253408134668358),(1215,103375628089504463544025158),(1216,11806479192865622130720),(1217,9335147005214604402909),(1218,8929066404872709161106),(1219,900812295659192457),(1220,103366643654795),(1222,11806479223652350386217),(1223,4807475826508591366795195292188810),(1224,1540287703315791951),(1225,76171182131347189529133243),(1226,1139539910891774106),(1227,13577366650333038239821),(1228,9335169527061703000269),(1229,1094477526137757862),(1230,534854176828936409132123234440),(1231,136905572950073),(1232,12987070831177367224352),(1233,1121523315976511686),(1234,1099011912359174291),(1235,1044962122311344334),(1236,136903761952921),(1238,76171514204273961841959128),(1239,9298280542513911234761),(1240,8301958157414907936913),(1241,1139541013624946888),(1242,1121523865061171353),(1243,1139539912166957229),(1244,1441220604597854240),(1245,9187564043226314383566),(1246,1139547610493149365),(1247,9335174000421002199213),(1248,1139544860908806325),(1249,1139547609687875765),(1250,8929070911221921120426),(1251,9335174024610325127337),(1252,576524531696156754),(1253,1121529912375042229),(1254,1139539913106366621),(1255,1121523315305160803),(1256,1540350927046377542),(1257,1139547611231568050),(1258,136905372663977),(1259,623997044361407791259610415304),(1260,1139547609688113333),(1261,37782510941183410327478304),(1262,4722884453457749278799),(1263,9335147005211651268781),(1264,1094498968963309715),(1265,9335174031210750632136),(1266,139104597278893),(1267,1094478076094898330),(1268,1121529911972421813),(1269,1914087023150121030),(1271,102816283992234),(1272,71636972226331059042861204),(1273,9335174031211019157673),(1274,12685050024),(1276,136352328237113),(1277,121510599155912),(1278,63140926257734053179022696360545189960),(1279,1121529913046376658),(1280,9298276040561604960416),(1281,1094477525197996179),(1282,576527279736946744),(1283,869297544567718041),(1284,138553499271261),(1285,7140032177226189398194074076061728),(1286,1040455772629557383),(1287,127558852591785),(1288,616563962999956733693547659286),(1289,1121523315305160857),(1290,1121523315976560841),(1291,626472622208523650349258932396),(1292,1540294300586934294),(1293,1540294300586934342),(1294,1094478076094685318),(1295,1139547609419415733),(1296,1139547609687883957),(1297,9335174031760439386296),(1298,827016490278295039179135508494),(1299,576493741612023834),(1300,75264598447103409489789108),(1301,76473745654662473696542925),(1302,133053390708905),(1303,139104597016749),(1304,616567288210318229637783027734),(1305,4169450602750334468113),(1307,136355549880537),(1308,76473745650164369345314984),(1309,12765561280206010277917),(1311,626464157735231702525732356240),(1312,113648177664733993184927800),(1313,129758144315531),(1314,129205167079578),(1315,1094503917571096746),(1316,114852675792881974466011165),(1317,10201784459),(1318,102816485294234),(1319,133605831155925),(1320,1040455772562309263),(1321,623996742166720263963106812087),(1322,129205234262170),(1323,1094503917571219669),(1324,119861331779730),(1325,1035927981263011974),(1326,113810863341714),(1327,9187564045425740357849),(1328,1094478076094881962),(1329,8670987648019868237962),(1330,106115020071065),(1331,1089973926375932043),(1332,76473745672679621185970321),(1333,8117414157133615882380),(1334,1049431081818857606),(1335,128107668996300),(1336,8966176092743431471308),(1338,103366643761299),(1339,74962293182699961126068424),(1340,544755278406032920444406988938),(1341,11409670183),(1342,224306345377817),(1343,16174817460),(1344,98416425255046),(1345,8966135548799832473746),(1346,1121524965713928361),(1347,127005942538390),(1348,11806492703664504021009),(1349,1135039063399309484),(1350,1040450824424702118),(1351,13651113095329869160503),(1352,129206173147179),(1353,76473745663676820716421307),(1354,11437499272096421175334),(1355,1139544860908806312),(1356,127008760782983),(1357,7637875395503328444557),(1358,1121528814205796553),(1359,76473745663676270960492713),(1360,9335174031210683621558),(1361,129207784546474),(1362,5755960661781489606698),(1363,136905574195369),(1364,76170370280882236046180384),(1365,1135039063265132714),(1366,129207784399021),(1367,61151627840742612990421985610577477649),(1368,9335169527061300076717),(1369,1121528812863299737),(1370,1094478076094775450),(1371,100617260572807),(1372,9298276039463032791218),(1373,4381495701185263034733794614706310),(1374,102816283992218),(1375,1040455772562309254),(1376,1094503917571063974),(1377,8560307169275436130368),(1378,102816753819818),(1379,127247965928060373904539670),(1380,74962256289195869042901108),(1381,121510666330258),(1382,837764649587949706),(1383,1139539913509134509),(1384,139103993348269),(1385,12550774938),(1386,1103484724587069579),(1387,1134992874514653275),(1388,102815948390539),(1389,833266548525547670),(1390,846779546430816403),(1391,12322906976431257542726),(1392,136902151184556),(1393,124257095696455),(1394,1139547611231781052),(1395,9335151511563211866284),(1396,76473561182700542774050987),(1397,9335133471323024957600),(1398,8670987648019868377226),(1399,129207784521915),(1400,12416614572),(1401,1135028616763613340),(1402,131957099831405),(1404,9003105604188365086901),(1405,123709286932626),(1406,7121285484550198501536),(1407,9799082127),(1408,1843290),(1409,1058470170803470504),(1410,16174710952),(1411,1974452),(1412,132506923581613),(1413,1049439880529387670),(1414,12987016787981905813536),(1415,833236304170287136),(1416,1094503917571219657),(1418,1094503917571285179),(1419,136901614297260),(1420,129207784562827),(1421,1121529913650503849),(1422,15772475506),(1423,12618090917005437296662),(1424,1121520015226929305),(1425,15503999145),(1426,127008761086124),(1427,133603213631657),(1428,9298276039463032750258),(1429,123154966519841),(1430,134705946517685),(1431,1139539913106628796),(1432,1058448727910523015),(1433,900812294585450633),(1434,65288783476248604570755208),(1435,1139545409590984885),(1436,37783396483980339681173563),(1437,123159866613912),(1438,123158188392481),(1439,8929061901821495361671),(1440,13208386729564038815782),(1441,871584749912737490003191660561),(1442,130305752514731),(1443,981899631557959818),(1444,132506990543017),(1445,9187577558970179969174),(1446,9150666051479267508390),(1447,127005874790471),(1448,8966099507358362673308),(1449,9298240006267967610955),(1450,1695834),(1451,1121523862846480534),(1452,1558357079218675738),(1453,9298240006267967209642),(1454,12953485484),(1455,9298280542513239957673),(1457,623996742166819330510323900585),(1458,73753441096003036688851100),(1459,842273747646120104),(1460,1008912431550955553),(1462,113643749955257346237980728),(1464,1090000867968204970),(1465,1094477526137757831),(1466,6899911046515666509959),(1467,8080516175280025903165),(1468,12618117945200270843926),(1469,9334894773395344654475),(1470,1139514622124433576),(1471,127005875159091),(1472,13651613032275862511698),(1473,101167351849095),(1474,136903225057464),(1475,113263121064087),(1476,8965959894120512315530),(1477,100617461899402),(1478,127005942538418),(1479,8523413688831578546310),(1480,8389369885),(1482,15436726343),(1483,4381525421720729461004257048363161),(1484,123156644888609),(1485,11437499272096421175318),(1486,102816753746090),(1487,1139513522210095258),(1488,120409946644614),(1489,100616656593046),(1490,103366643785875),(1491,1612416770911297606),(1492,1139547611231748280),(1493,8486484121854260568154),(1494,1139544861982597307),(1495,544755279439118145865691332752),(1496,544988887132012576),(1497,85768014356507),(1498,1540357530223050834),(1499,28455182449),(1500,1139544311555645621),(1501,136349642924089),(1502,11585257889863609835570),(1503,66524816007200),(1504,1121498024121827481),(1505,136901614207129),(1506,1099011913835569335),(1507,1504258905759932430),(1508,828762947891437703),(1509,6863017558368784269427),(1510,1117024664487215270),(1511,1474705),(1512,8634008573884658434183),(1513,1121530463808970936),(1514,1121530462734844057),(1515,1085496717511073962),(1516,1094498968896159890),(1517,1396207697397170198),(1518,9187573055923462873297),(1519,1121529912375124149),(1520,75264635322555715775013008),(1521,534845714274322056791045767302),(1522,1121523864255791257),(1523,139102986346675),(1524,4969735103338358236095075157491864),(1525,1139547611231649980),(1528,8965694149300729634845),(1529,129205167005838),(1530,9003105606937009897652),(1531,1121530462734917785),(1532,8966176092742692946054),(1533,15772237997),(1534,139104060121269),(1535,13651108587333000847410),(1538,103916131229862),(1539,8302025739450220486801),(1540,9298276025712023183453),(1541,1666395641519759410),(1542,136904701427881),(1543,1040455772562448518),(1545,936862535503691847),(1547,66497856824778177679360139),(1548,113810863341703),(1551,9187577550176569983128),(1552,563013731606028348),(1553,9335174031210079535316),(1554,1121530462130831532),(1555,9335174031209408135340),(1556,139100906021032),(1557,6899906536868456636566),(1558,101162116980825),(1559,9150404794861318774800),(1560,1062978719373934731),(1561,9298140877039728304144),(1562,139103993290925),(1563,139104932995217),(1564,74961665606032506372161568),(1565,9150404786065225777184),(1566,1121528813870317752),(1567,1121498023584923801),(1568,8043708263775824355481),(1569,102815948316811),(1570,119857237680263),(1571,810742501195522185),(1572,37782510950181813489213480),(1573,134702188298408),(1574,119859250946183),(1575,76169041687463665823301664),(1577,1121529912375025817),(1578,65288783476248604570755222),(1579,6936818046012461826194),(1580,109417084915129649931706447),(1581,73450582451795925199634585),(1582,73450914551748141755211929),(1583,4722884429816101527578),(1584,737358),(1585,9187564034976889798809),(1586,851283145454321821),(1587,103916399558813),(1589,13651108582384392953911),(1590,53330676506653),(1591,9298212975316300472413),(1593,1824007880823758854),(1594,109417121750045719400374346),(1595,75264192488111804352225446),(1596,1121529913448865973),(1597,990912328102002771),(1598,9335174021314139054249),(1599,12080996520),(1603,828762948696744074),(1604,9335147007963584495797),(1606,83569393803297),(1607,1099011915513651410),(1609,1139547609419407541),(1612,16308322406),(1613,123155504037921),(1614,8929075414271926919334),(1615,465519862336850895076083253388),(1616,626472924476808986261361860760),(1619,1139544862251368636),(1621,1103514962096447634),(1622,16644243545),(1623,13577366650333239713809),(1625,1794144),(1626,13577312602188029632529),(1629,842273747645841542),(1631,123155772473377),(1632,1135030259722166361),(1633,76170370064718250629636177),(1634,9150566911255912357917),(1635,119857236893723),(1637,56825306493165181198278796),(1638,8670811988389457379462),(1639,100617394946215),(1640,123158188490785),(1641,62871558931738411075223692),(1642,4543804502870635766708869174296720),(1643,1134960438518939680),(1644,8634058124473125273682),(1645,16174710956),(1646,1139543212648267948),(1647,9150449853405299269784),(1648,1035941176878358592),(1649,133055538421915),(1650,986391133134340230),(1651,37222846517228019213326997614924824720),(1652,133605830647955),(1653,12766200854575686836250),(1655,132506185105441),(1656,8634008573885799284871),(1657,842274847224807566),(1658,1058448729051349127),(1660,114852565058373786924490781),(1661,8486344547101800751238),(1662,534854175943384603354314457224),(1663,101713416036384),(1664,1103484725459468430),(1665,8965964399369407144070),(1666,103372086783072747649499158),(1667,136903694753961),(1668,12953297049),(1669,131955220553809),(1670,16644964481),(1671,13208904651218371756102),(1672,9335147006313444819122),(1673,123158255566881),(1674,11585257889863274291250),(1676,842272097640358027),(1677,129207449002171),(1678,1094496219781619895),(1679,134702859387048),(1680,70374650331158),(1681,12215058455),(1684,842274297670189194),(1685,8671005645374336647302),(1686,1121496924475957398),(1687,127008761233591),(1688,827016488875797518287096037440),(1689,576523980396781594),(1690,824258249557745814),(1691,76473745582590034238177449),(1692,1121528812057993369),(1693,190771173670934),(1694,139104395559032),(1695,127008761110599),(1696,576524531696156763),(1697,1044962122311278798),(1698,1843278),(1699,127558851780647),(1700,235850747658262),(1701,563013732679901244),(1702,175926222979104),(1704,133605830910133),(1706,9335174031208602861721),(1707,9335174029561348718773),(1709,3383488),(1710,127007485935751),(1711,1121520015226642493),(1712,1035952721482965170),(1713,12766236898774325248026),(1715,224306882355276),(1716,4722848424660730249295),(1717,103371201177185291807932438),(1718,12416614571),(1720,563003285104230429),(1721,576517383058481174),(1724,576527280542064665),(1725,833266548458487961),(1726,3408064),(1727,12885360672),(1728,8301904130713262031001),(1730,28723617905),(1731,1080992019110371496),(1732,134702590951592),(1733,1139543212648169641),(1738,563012083009724495),(1739,13577884581334226894927),(1740,123158188458017),(1741,846824135369770922095881609238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c38583bd0bc9 0x1c7c22e87110886 0x1c6c20a86f10fce 0xa5449582230e12) (w 0x172c4a1842883a7 0x1ae466c86af101e 0x110c24083bd0c12 0x12cc38d845d0e22)) (q (w 0x1c341588659043e 0x1c7c20a86f103a6 0x27ac35e41d38fce 0x134c5ca8223894e) (w 0xe7446584810a16 0x117417a836f06c6 0x15243f381cd0e2a 0x88a14ac21f03a6))) (q (q (w 0x16c45ca829109a6 0x1c5414a88790902 0x74c2a487e7039a 0x29fc3864223843e) (w 0x160449e82958562 0x129c1d0433f8ad2 0x110c19f822286c7 0x73420a86f10e3e)) (q (w 0x88e0e985490fce 0xaac5528a911491 0x1c5c19885430e16 0x1bc41c28d6906ee) (w 0x1c2c0fa8294867f 0xf7452485cb0ac6 0xda427a82f70a2a 0x1f7c5ca833f0de2)))) (q (q (q (w 0x1c3c30486af0d7a 0x74c2a481cd0446 0x1f9c38f821f0e2a 0x110c20a845d0e22) (w 0x222c53b41cd8902 0x88c0e683e905ee 0x346c38541cd843e 0x172417b87170556)) (q (w 0x110c2b483e90ee6 0x182435784150de2 0x1f9c38f87190bc2 0x129c2884223839a) (w 0xa5641684c10e3a 0x1c2c68d8d1d05ed 0x1e457f433f97e2 0xdf436283870676))) (q (q (w 0x16c1e8813506f6 0x1e668d839f05ee 0x66421680391089 0x2ecc5528d151492) (w 0x52c03c870b0556 0x1c2414a81470292 0x12043878b95067e 0x1bc422e87110886)) (q (w 0x3614333864d082a 0x1824357821f0e2a 0x1af434185dd0c0e 0x1f9c38f87190bc2) (w 0xe611181d3039a 0x87c01c84b10521 0x129201cc22303a6 0xffa03cc41d170a))))) (q (q (q (q (w 0x2f61de8a1b017a 0x148c38d84b11845 0x100420b88791436 0x196449641498e22) (w 0xb1c134419985ae 0x74e497870a839b 0x1d1c39488550f09 0x1d145b6874c843f)) (q (w 0x1824352892d0e92 0x11b43eb42238cb2 0x1962134c86308e2 0x203c35c82958372) (w 0x110c6a283390852 0x1cda19fc3bd10c6 0xda606980d70536 0x1bfc1b482951a65))) (q (q (w 0x69423a819d067e 0x351219fc8630886 0x1af434184bb05fe 0x1d8425484d3052a) (w 0x118419f876304d2 0x18c439d429590c6 0x10b432c80c101ae 0x1d62060c6650d7a)) (q (w 0x3043ef868d0376 0x110c0ce83730672 0x1c0c23087670f12 0x1e0c6a2886308ea) (w 0x6940d48ae50efa 0x9a43f384e7052a 0x138c5b840c190c6 0x2b940ce80c10fce)))) (q (q (q (w 0x30643181a50352 0x6a4134cae50e35 0x7943b54295834a 0x11d4378433f877a) (w 0x35c699436990c6 0x19641b487110886 0x218c23082950372 0x218c230871086d3)) (q (w 0x34c14d870a86f7 0x302c420873086fb 0x198c31c869905c2 0x4441be842b0cd2) (w 0x4fc0a1837b077a 0x15a423a8443033a 0x6940d488630bae 0x91403f86590612))) (q (q (w 0x18c2060c0c10b6e 0x6a45728111833a 0xda4060870b034a 0xce41bc40c1852a) (w 0xbfc25488e4852b 0xda65cb814485c3 0x7d464480dd052d 0x25440340dd857a)) (q (w 0xdee4ce80d11066 0xdf606782190191 0x1c6c0be8d110a1d 0x33ac14581db0662) (w 0x2ef421683b7077a 0x1c3451d80d70546 0x188c22186f10e16 0x30a452a428b8cbe)))))) (q (q (q (q (q (w 0x336469980d30382 0xe1e32c871b077a 0x6744ce87bf0d6d 0x6760a180c1034a) (w 0xda60a2817306d1 0x7d41cec089100d 0x6741b4837d057a 0x110c23f8481070e)) (q (w 0x125c24d846d08ea 0x1c6a0cec0391602 0x2541e585631a66 0x3444ce82211066) (w 0xda412282da86d3 0x67438580d70546 0x110c23f86f10e1a 0x125c24d846d08ea))) (q (q (w 0x356c3178b010cb2 0xa2c3178a88833b 0x1c3437886590e16 0x267410e837a86d3) (w 0x26fc13c437b81a2 0x5cc1078237028a 0x8de0b98b7d073a 0xdf467e8c7f14e9)) (q (w 0xdec0b98b7d046e 0x11fc24086c506d2 0x125c24d846d08ea 0x1aaa0cec19d1602) (w 0x1c34385828b0c5e 0x1b1211bc6590de2 0x11d4240802b06d2 0xa2e3f3819d1602)))) (q (q (q (w 0x11d4441802b0071 0x2440181448057 0xe4016802706d3 0x32a1bdc19d0516) (w 0xaf404a808919fe 0x125c24d800906f6 0x9c015828b0cb2 0xcaa015c19d0072)) (q (w 0x20cc5b3820f016a 0x2260a182bd100e 0x2d43df8ab10345 0xcb424b832b0b6e) (w 0x5140c382c1013a 0x126c01380070112 0xb423f846d08e2 0x674145803908ea))) (q (q (w 0xb0401387fe813b 0xa2c01c802d028a 0x205413c41a3833a 0x61c04e81a30c62) (w 0xac0038089028a 0x11c4236847508fe 0xb414584970936 0x67401c8027065a)) (q (w 0x7343fc40278e1a 0x30413d4027804e 0xae03f81430592 0x19e445289330e35) (w 0x1c2c6868bb30b7e 0x17442e988891692 0x1c7413d824f053e 0x1c4422181451a0e))))) (q (q (q (q (w 0x22603f87090dbe 0xedc3858d3b1475 0x195204ec563086e 0x16fc50c870b1026) (w 0x104c04e871b077a 0x9ac107821b0e3a 0x22416382e9048a 0x1c4437886df0e12)) (q (w 0xac03f8d230886 0x11c4236847508fe 0x9c24b849b0932 0x35c4ca870a8057) (w 0xef466c8d3301a6 0x120437881450e36 0x196423a844308fe 0x22623f87110056))) (q (q (w 0x92c38e8c7d0e11 0x1b7c386819904ae 0x9c01581130112 0x2c9c11b408988ea) (w 0x1c3463e871d04ae 0x1c4401381130dbe 0x120423f84750056 0x158c2e88c74813b)) (q (w 0xedc34481db0ace 0x336419c86b90d2a 0x1c3c38884430e2e 0x61e276881481af) (w 0x260c063c0c70e29 0x348c384823701ae 0x61c38e809d10ba 0xac0898659092e)))) (q (q (q (w 0x11fc3888475004e 0x27601c84810e1e 0x207a06bc481136d 0x1e8c344856918ea) (w 0x35c38b83390d72 0x104c12b82370582 0x11d4089865908da 0x1b7c387847f0e22)) (q (w 0x1204015870d004e 0x12c44ef823681af 0x308c271824504ee 0x35c38e88151002) (w 0x1c4401c809d028a 0x125c236847f0902 0x11d4013802b0226 0x15f444d40898112))) (q (q (w 0x35e1258198813b 0x44c36f870d0e12 0x61e23a80270056 0x7b40cec18f052d) (w 0x61e04482bd030e 0x34c0d1c6671ac5 0x1afa145cb9f0d7e 0x221439441a38346)) (q (w 0x8bc28a87250e46 0x76c32c819b0c1a 0xdec4218a1e86f7 0x34c5cf829b02fa) (w 0x19642ee86210346 0xa2a1bdcd23057a 0x11fc240837b03da 0x9c0158659092e))))))) (q (q (q (q (q (q (w 0x2be20c3c1870112 0x22415e81870b0a 0x8de11b8710830f 0x11fc2408a1f048a) (w 0x9c0158113092e 0x2260c3808908ea 0x1c3438e8257046d 0x61c04481130dbe)) (q (w 0x120423a80270056 0xbfc472402788fe 0x301a015c7610ed2 0xebc60340898752) (w 0x220c32c81d2830f 0x7240e9c6f10e1a 0x158c2c28bce846f 0xadc19c842f076e))) (q (q (w 0xa2e32c86bf0cce 0x2394253897b179d 0xdee38a87190e3a 0x23fc0a489d905a1) (w 0x2e541bd8beb035a 0x74c240870f0516 0x1a0435f865b046e 0x2ecc33c81db0d76)) (q (w 0x1bc438582a30e22 0x11fc01386590e1a 0x44c03088fa8293 0x12cc5c085ef104e) (w 0x10bc38483310a26 0x1c6c6b183bd18be 0x18e434c817d0292 0x177435d8a270cce)))) (q (q (q (w 0x120411b87190d7e 0xa8c3888bb30cb2 0x74c38686f10e16 0x357c686414988fe) (w 0x181c35c8d230512 0x19a4331880f158e 0xef42408d63096a 0x1c6c0f2847f0e22)) (q (w 0x8de03f87090e16 0x9c0e687eb1649 0xa34475842e8517 0x348c56386270cc6) (w 0x7941de807f0516 0x21e450881448517 0x348c29185690b16 0x2c842ed85d9107a))) (q (q (w 0x10bc686829f0662 0x181c33386b90512 0x31ac34e869b0d2e 0x71c11b828b094e) (w 0x11fc38883bd004e 0x1c24385871b03ca 0x15a4511423780fe 0x1a5c1178a8f048a)) (q (w 0x1c7432e86550c42 0x1b7c69180f107fe 0x79423f8711077a 0x2672078c7090e16) (w 0x744137817511a2 0x7343f584a5028a 0x9c07886f70266 0x8dc5ca871b00fe))))) (q (q (q (q (w 0x11fc388870b1766 0x2ffa0bac4810292 0x1c4438b8d6312ca 0x7344a6426f8e36) (w 0x12cc13780f102ea 0x79411b8b950e2a 0x1fc38484810e36 0x1c443858bb30292)) (q (w 0x1fac5ae40f188fe 0x9c078859f004e 0x5445e640f18292 0x21e404e4149895e) (w 0x8de25589c882eb 0x116c1ec840713ba 0x17cc2fd866b0cfa 0x10bc21583330676))) (q (q (w 0x9be05180a1077a 0x8fc10b89c70289 0x15b40ed85d90e3a 0x15442ab86430ad2) (w 0x286c38a84ab05f6 0x1fc32c83bd13ba 0x85c66f428b94fa 0x16642ec823f0486)) (q (w 0x155c104856903b6 0x25f417f84ab0aa2 0xa2c17683330852 0x31cc2fe867d0d42) (w 0x1c5c4e6826f01b6 0x3d401384870b76 0xef4240870f01e2 0x27c32c847f0e22)))) (q (q (q (w 0x193436f80a30142 0x35f434b86670cb6 0x34fc4be426f80fe 0xf645bf876a8517) (w 0x1c54335828b08b6 0xa1406d84a90be6 0xce43568d63096a 0x1a2434b826f09f2)) (q (w 0x3d424385bb1afa 0xef4240870f01e2 0x196438d847f0e22 0x28c050809f00fe) (w 0x9be333864d0dbe 0x162417b84b51345 0x5144f28479139a 0xbe45ca89c71926))) (q (q (w 0x28641ff871d0802 0x1afc137865b16f2 0x1c6c1de807f0cb2 0x120438887090dbe) (w 0x9be078802708fe 0x15a4142cd790e39 0xa12145c9e5035a 0xffa142c5690afa)) (q (w 0x24341db88c5172a 0x11fc240881f0abe 0x1c5c19c84fb094e 0x1a24387847f0e22) (w 0x145403f84811afa 0x1c72146c0270baa 0x5c0ba8b950e72 0x5e240828d1226)))))) (q (q (q (q (q (w 0xa1400b809f10e5 0x1afc32d828b028a 0x1b7c03f86590e1a 0x3c4137873d0e12) (w 0xb2c13d4017804e 0xb2c0978beb00fe 0x1fa2137c0270e7a 0x3c4013827b859e)) (q (w 0x1b7c22f871c850b 0x196439686bb0f36 0x236c1ab82ee8517 0x133c2bc84e10d3e) (w 0xfec17c831707ae 0x158c25883b707fe 0x51c145856917ea 0x1a5411881db03ba))) (q (q (w 0x152411285bb0e5a 0x1afc32d85dd0c42 0x2a7a0eec84f0cb2 0x12c41fe84e505f2) (w 0x15f444d8bf50802 0x89435f865b03ba 0x5d20eec659109e 0x5d601388ff0a46)) (q (w 0x244c2b481491591 0x5140ba8659074e 0x9bc11280270e7a 0x243c275428b81e2) (w 0x1964063428d8a3a 0x7740ba871d1a8a 0x1cf41428145044a 0x5c078826f004e)))) (q (q (q (w 0x5d4145828d0292 0x9bc142814503ba 0x5c07880270e7a 0x1a540f2871a818f) (w 0x213c39681498cb2 0x17620bac0c7002e 0xb2c09782e910f6 0x894078802702ea)) (q (w 0x18b42524175802e 0x9be57082e883bb 0x4be3c382cb025e 0xa1642782450291) (w 0x1d02145c24b0dd5 0x1c6a146c6e50496 0x52434b828d151e 0x5c23f884f1afa))) (q (q (w 0x3c40ba812f018e 0x27340a242a38ad2 0x341450c828a8597 0x1afc0a4865b051a) (w 0xa8c14285b50802 0x31c0ba812f0cb2 0x3c423f8017109e 0x7343fe40178e16)) (q (w 0x3c400b88b30f0e 0x16462380c8818f 0x4340038087035e 0xbd404c882b020e) (w 0x2220a4c59308ce 0x9c0868a3f00aa 0x5d607880170256 0x9c2ed8173078d))))) (q (q (q (q (w 0xa1601387e8839b 0xc341b88c4d0211 0x12942678533083e 0x54431681770386) (w 0x5c095847f0902 0xa2e01385db01e2 0xa2c2578c5d1505 0x28fc0498afb0902)) (q (w 0x160c07880170256 0x772145c0270bb2 0x12c45418ba30186 0x160c51f809315f6) (w 0x52414281450516 0x5c09585db0bb2 0x30e23f802701e2 0xd9c02c803d0a25))) (q (q (w 0x8f20eec8170212 0x164084428b829e 0x33c05a8003189a 0x22d417b802d0516) (w 0x30c29181dd0ab2 0x51451f80930b06 0x17640a481cd050a 0x3c400b812b0bb6)) (q (w 0x102016c47f004e 0xdc403b810914d6 0xb4014808906d6 0x5242c18285028a) (w 0x9c23f85db0bb2 0xb607880170256 0x1c5203bc17301a1 0x30e38c86c5026a)))) (q (q (q (w 0x1c5435e83911075 0x196438e87190d8a 0x21742698824819f 0xddc16d8d9705f2) (w 0xce432686391072 0x1afc2ee86bd0722 0x1c7438c86c5056e 0x351406787110e1a)) (q (w 0x4d6063865908fe 0x52614a8bc71931 0x5140e081c30269 0x3c401682cf053e) (w 0xb41678cda826b 0x2e1c26741cd81e2 0x344064817902da 0x2f8a0eec2f30132))) (q (q (w 0x22ac0b6815502ae 0x129424081dd0606 0x5c09580270dee 0x2344181415781e2) (w 0x77624083270052 0x264064852d07dd 0xa141d480ce850b 0x55c25983a10b9e)) (q (w 0x120437b84a503ba 0x3c400b812b004e 0x11fc0e68d45005a 0x412067c135018e) (w 0x236102808d0106 0x196c6cd89211a41 0x15bc30841578d7e 0x22140bf8a8f0152)))))))) (q (q (q (q (q (q (q (w 0x1c5c38480d901b6 0x1c2c38d871d1ac6 0x55c04f87b30e22 0xdc42528401011a) (w 0x236c28a82f106d6 0x9c240859312c6 0x196407880170256 0x1a5c40781cd1a8a)) (q (w 0x58c063847f1afa 0x23609a80cf096a 0x12941d9802900ed 0xbcc17a84190132) (w 0x4ac0138481011a 0x5140e680f1002e 0xa6078802d059e 0x25c2ec858f02e9))) (q (q (w 0x5c0138143059a 0x2f0403c402d81e2 0x12942ed836b05ee 0x3c400b812b0842) (w 0xa401385d90b12 0xa421080c1005a 0x220203bc017005a 0x514210807984ea)) (q (w 0xb3c00b802d0052 0x1b4a00bc0f100ee 0xbfc6708757196a 0x1e2465a86d88053) (w 0x12fc38a402d8e96 0xef43b583ff0456 0x29a43908029005a 0x1bec32d86811072)))) (q (q (q (w 0x5c435f86bb0d7a 0x35142b4865909a6 0x2acc44d8d370b6e 0x5c24082751426) (w 0xa623f80270e22 0x46c1328b0b0b6d 0x263a016c297138a 0x99410180070106)) (q (w 0xa4c5f4812d1102 0x63c0d140779136 0x196400b847f0902 0xb403b829901a6) (w 0xa4161812f0bb6 0x5c4e18145184e 0x26cc0d1402d804e 0xbdc5978a3080ef))) (q (q (w 0xb72046c5890b9e 0x1c6c3868b95017a 0x176c14f87110dbe 0x348c32d8639011a) (w 0x5c437d86bf0bba 0x12040bc84e509da 0x196423f8017004e 0x2e543ae408d8226)) (q (w 0x154205ec7110e36 0x1c6c05e83bd139e 0x1afc34b865b0e22 0x196444d85691afa) (w 0x238c691847f0902 0x514014889b011a 0x9c00b89c3184e 0x9c469b4029805a))))) (q (q (q (q (w 0x288c54984b0805b 0x11fc2be8c231752 0x196c6cd408d802e 0x5c437d86bf1a46) (w 0x1eac69140c189ca 0x31e35f865b1b36 0x10042108417011a 0x11fc00b802d0cb2)) (q (w 0x148c25a40cf82e6 0x120406788f710f2 0x105c04680c1083a 0x1964200842102e6) (w 0x33e23f8017005a 0x3c63888d410e35 0x30341a6801d00d9 0x63c0a881b70382))) (q (q (w 0x107447b8879096a 0x31c20084210182 0xb432c8481019e 0x2342108401002e) (w 0x351423f841702e6 0x270c0a2802d0052 0x1b12014c017004e 0x193417c87190366)) (q (w 0x19640bb86bf099e 0x12cc02d81bf02a2 0xb60e0804317e6 0x2360028c451309) (w 0x5c6a2802d0289 0x672016c48108fe 0x9c0168be7057a 0x22143c0402d802e)))) (q (q (q (w 0x221438b40c18eca 0x2eac3b140c78cb2 0x31c3b3802b8056 0x5f427b88f70182) (w 0x14cc45c814105e2 0x176c2ec8a170a2a 0x196435d8681096a 0x33e2f78718818f)) (q (w 0x196438686090c5e 0x704441412f853e 0xaf40a2812f026b 0x9c00b80c70586) (w 0x11fc0148d45005a 0x19644b740c78902 0x34c6868076825f 0xbc417a8be7173e))) (q (q (w 0x24e415c8531142e 0x120401680c700fe 0xa400b802708fe 0x358a03bc1c7005b) (w 0x5c240829901a6 0x11fc03b8d7d101e 0x1dc0e182e480ef 0x220a03bc02d004e)) (q (w 0x1c3435a8113030e 0xae41618659053e 0xb44cc801700ee 0xb466e8029004e) (w 0x2c3c145402d804e 0xae432c8c3b03f6 0xb414f82bd028a 0xb0c09a80170052)))))) (q (q (q (q (q (w 0x5c15c82bd028a 0xa600b82b90e1a 0x1c7403bcb951a1d 0x16145ae40c78e32) (w 0x9c01680290bb2 0x55e0c78016826b 0x5d614b85590d4d 0x5c23f848102ae)) (q (w 0xb401380290bb2 0x6dc02d80c282af 0x351459181c102d6 0xa5c2ac8b070cb2) (w 0xa42ec8585028a 0x5c0168135004e 0x1b5444286ce8187 0x3514060853d0722))) (q (q (w 0x176c28a847f0386 0x1af441c80c302fa 0x17642c2814502ae 0x1964013802d0052) (w 0x16140a281c1026a 0xb401380290bb2 0x9c38380168053 0x2ffc3bd40178052)) (q (w 0x24a2013c7650f02 0x6843df402984ce 0x2e8c615402d8356 0x30e2a489ae8183) (w 0x4d65f586411001 0x16d20abc3c30aa9 0x178c46341878f9a 0x68e20587a6833b)))) (q (q (q (w 0x4d20d5c7c91489 0xfd41184135835a 0xacc53041b3940a 0x200443c8c1e839b) (w 0x10a20eec57d1aaa 0x5ec536420396a6 0x8161338bc882f7 0x9c652b8b1105ed)) (q (w 0x422142c44911ad 0x47c3d3421d843a 0x1fc386411f871e 0x8f460f88e88517) (w 0x1fc6cc428d8df6 0xa560358cf48527 0x2d4460282f519cd 0x33cc1e583dd07c2))) (q (q (w 0x7ec5e28ab70902 0x604035807f16e6 0x2dcc68081591832 0x9f2151c15900d6) (w 0xf6c06442c383da 0xb4603f8b3c859f 0x1ae2176c8471481 0x2ffc36a426184c2)) (q (w 0x2ffc38b42ef8da6 0xc5e38a87110607 0x54c12181bd16cd 0x974679433382b2) (w 0xccc00c801f0df6 0x30640c081d88667 0x54c199807f02b2 0x225458387188667))))) (q (q (q (q (w 0x196435f86c50fb2 0x76c3b681ed00fe 0x27c3768b731236 0xd3603f865919fe) (w 0x21cc69482c30485 0x564001807f069a 0xb0c05680c08587 0xa8c25a42c38302)) (q (w 0x56460c82c3141a 0x120c002828b0666 0xa5614a848105a2 0x24b41228b670479) (w 0x19640dd828b0526 0xa540ac81c100fe 0x96c11d42a38902 0xa8c0568c7f16ce))) (q (q (w 0x56460c81c10376 0x2b340a2423b852a 0x1ac0ac80030476 0x1bd44048712852b) (w 0x1bd435a42a38dfa 0x2a6c02c42c38cb2 0x31341618c9f06ce 0x2ea409d848305a6)) (q (w 0x5cc51681c111c2 0xa2c03f829502ee 0xc11d8acd000a 0x4ee149806b02b2) (w 0x97411e82150b65 0x40a14ac1590276 0x361a081c07500e6 0xe0c28488ef141a)))) (q (q (q (w 0x306403f81d90206 0x2384602814100d6 0x56412e823d0426 0x72460f8cd48207) (w 0x3014566807f0206 0x313411e8213042a 0x1ac0ac884d0906 0x8ec001813b04ba)) (q (w 0x1c4c20686de8207 0xa5408182a305a3 0x8ec24182930516 0x8f40f88215051a) (w 0x564002813b04ba 0xfea081c159040a 0x19e4385413b8cb6 0xa360028b3e840b))) (q (q (w 0xb3a081c4810205 0xc678429387c2 0x23c045819e852b 0xa8e0fd889d17b2) (w 0x33ea167c34f1485 0x211a199c00300d2 0x50443b434d860e 0xdae0ae8bcc86cf)) (q (w 0x15cc3d183d50b89 0x18bc16d82ad0c86 0x14ec26c86090d5e 0xa321b8c6090d1e) (w 0x113c321437b815a 0x63c5568b5a86fb 0x1c7c3498718870f 0x1c64301870c873b))))))) (q (q (q (q (q (q (w 0xefe3ed8980874f 0x22a433e8571046d 0x8de19d83390bf6 0x14ea19dc1f117b1) (w 0x13f4434854b0aee 0x2edc34588390552 0x352c1ec85dd0c0e 0x145c31a835d054a)) (q (w 0xaa418c89348553 0x24ec29d824906ba 0x18e45db88390c76 0xa946a583d90bba) (w 0x15d2154c5170c6a 0xee4356417f82fe 0x102c1fe43b9889a 0x10e457543c785fe))) (q (q (w 0x1fc0c78aef138a 0xf5e5408a4487ab 0xf6600f8019073d 0x8c21e0c01f0781) (w 0x9b45f243dd849e 0x2b1445c85b287d3 0x104c29b43ef831e 0x1076133823e8833)) (q (w 0x195a215c4430bd5 0xfb44f84437841e 0x10e60bb8a0e87db 0xff21eac2b907a9) (w 0x2b7a22dc65b169e 0x256c4c0445d8c96 0xaac33c4467854a 0xf0c53842ab8bc2)))) (q (q (q (w 0x2b0438d4469895e 0x111422387fa88db 0x11d664686e688e3 0x72e0e881cb0589) (w 0x746347866f155d 0x5140e6858515d1 0xae40e381bf0372 0x120423d83b4858b)) (q (w 0x6d426484830706 0x6d6259818f14ba 0x295407580170909 0x28cc38940eb8572) (w 0x33420086c50e32 0x440468461026e 0x241ec815d073e 0x12cc28181b501d6))) (q (q (w 0xa5c53a821307aa 0x148c52a818f01f6 0x2eb44378ae70a2a 0x71416282b900fe) (w 0x51457582e7021e 0x1c4a046c1c7037e 0x1c4a075c71d1762 0x1824362871903a2)) (q (w 0x2342c580171032 0x7140a28aeb021e 0xb1408881c7037e 0x17a424a408d80fe) (w 0x6d6449870e8223 0x1c6438980851871 0x159c38d42b98e2a 0xb9e33b871a858b))))) (q (q (q (q (w 0xedc253854f0589 0xb1e1638d56876b 0xa221eac4af09e5 0x4ea0f0c2a703c2) (w 0x274c38d42a7876e 0x19640e381f888c3 0x233c38d41f9802e 0x7e60fc86848937)) (q (w 0x7e20c3c1870e35 0x16f44e441f99256 0x1af434584fb0d5a 0x1c6a19cc1f90672) (w 0x27e46bf44bf9406 0x13261e9877e8983 0xbc41798af30111 0x172415b856910fe))) (q (q (w 0x2e4430486af19f2 0x5c23f871f0562 0x1084378870d0e32 0x7e466888830226) (w 0x13863f28d428113 0x95426c838b0a7d 0x1824317868f0d5e 0x5c38f8b910562)) (q (w 0x1c3438c870f0e3a 0x22466884810de2 0x22644181c903f2 0x22437887970e3d) (w 0x9560fc80170e1a 0xbd43dc85411215 0x128c10a881f05e6 0x2fe42638151095e)))) (q (q (q (w 0x5146148a2e8717 0x131e3e18c9a8947 0x121c26cc00b1679 0x4a40e28cbe89d7) (w 0x344a094c48709d6 0x121c0948d99090e 0x72e0e58c9a8253 0x1ea4243810f022a)) (q (w 0x2e340f88bce89d7 0x12c44788bce89fb 0x2cf4275826709fa 0x1fda275c48700fe) (w 0x2cf427fcb691732 0xaa438c4503890e 0x1c5c38f870b0e12 0x7245e782070e1a))) (q (q (w 0x71427581290b32 0x1212094c1f90a06 0x16345ea420780ce 0xea45e782a984da) (w 0x23445598b0489d7 0xaa624e84810552 0x22640a3822d0e11 0x1afc300864d09b6)) (q (w 0x159c54181db0d76 0x11fc1c284811a86 0x18ec385450383f2 0x18bc289c70d0e3e) (w 0xa5c296c1f90c12 0x351400b85030ab2 0x2fec0248b468a07 0x29ac0848afb0a06)))))) (q (q (q (q (q (w 0x31fc0a281a7034a 0x314c12a824504ea 0x19844da85b70b62 0x5c23f84810612) (w 0xaa424e84a10932 0x19340a487108613 0x131410088990d7e 0x11fc6a2881f0ac6)) (q (w 0x14b2100c1f915f6 0x80600b8201138a 0x1404380811575 0x128424e83850402) (w 0x74a040c32509e6 0x69404081090536 0x9cc2d58c7f03b2 0x5dc250849904da))) (q (q (w 0xc2419283b306da 0x20624082a91116 0x10454184c5111d 0x2a640db404188fe) (w 0xa5c50e855902ba 0x29ac0848afb0082 0x16540d28bfb04aa 0x5c1b381d918fe)) (q (w 0x5dc27984a10932 0xc941d9836d06c2 0x310468f40418902 0x12045ea80411642) (w 0x5dc154888b08fe 0x91404040418612 0x156469740418082 0xd9c1868b8d0b2a)))) (q (q (q (w 0x1fc18382671252 0x5dc19284f30082 0x5c240888b0612 0x512020c4eb0552) (w 0x15fc44d80818376 0x2342043c3a9093a 0x21c24081d3837a 0x80624e889b028a)) (q (w 0x80440f888b07a9 0x11fc2d8889b064a 0x6e412a4201893a 0x12402881088553) (w 0x6bc2874049968e 0xaa402489670342 0x128424c847f0902 0xad412a4049834a))) (q (q (w 0x6240ba8051857e 0x1220bac47f0902 0x26a024c57f0082 0xdb45d78059000e) (w 0x12457841a192ce 0x23444b340498402 0xa8c01684b117ba 0x11fc240825504ee)) (q (w 0x21c02084a10932 0x2bc4028813f0092 0x812016caf10372 0x3bc41580d3053e) (w 0x157c0ed81fd07c2 0x15fc49184b1119e 0x128424c848111a2 0x5c23f8049010e))))) (q (q (q (q (w 0x1fe413b8255005a 0x3be0fc8041027e 0x1b14385811d074d 0x1c5c36f870d0e3e) (w 0xe143fc80ef1116 0x5c02480870082 0x15fc0d04049805a 0x341c44d825505a6)) (q (w 0x21c0168049028a 0x12742508499002e 0x12041e6402d8082 0x12d40c285268093) (w 0xecc1b081450092 0x5e4445887f04ee 0x127424086610b2a 0xb400b83230082))) (q (q (w 0x126578848103a6 0x56c41384b514a1 0xecc4eb83611162 0x12040c081bd11a2) (w 0x51400b8323093a 0x104024817304ee 0x5140dc802d805a 0xb624e802d1a0e)) (q (w 0xb2024c1f90d7d 0x1a42016caf10376 0xe1438c808783f2 0xb410d85b109a6) (w 0x86c2d88545093a 0x16da016c49d005a 0x3be24e802d0a8a 0x26e169809b1055)))) (q (q (q (w 0x2bd20bcc5150741 0x145438f80f106c6 0x182434787190a72 0x134c1c280170902) (w 0xb42da85690b6e 0x7e423f80ef093a 0x341c4fa82e881df 0x16d407785810942)) (q (w 0x259a0d0c49d005a 0xeca0d7c1a7034a 0x51202bc05700a6 0x1042508499035e) (w 0xb42da857f0b02 0x3bc0d08255093a 0x127401685b702ee 0x1c743b78076805b))) (q (q (w 0x10638c86bb0d02 0x222c25383850902 0xb400b8597103e 0x2eba077c1f908fe) (w 0x86410b810d06da 0x1c7c4ae870a8343 0x32a0e9c70d002e 0x2cd404b83271666)) (q (w 0x47436f40cb8282 0x806065811d8d8a 0x3bc0d081d30e1a 0x954250849d0932) (w 0x129c0fc804081df 0x50c2cb888b103e 0xb41c2848101de 0x171a020c47f002e))))))))) (q (q (q (q (q (q (q (q (w 0x129c38b87f502f2 0x272449d8d7d054a 0x1c3438f870b0e32 0x120438883bd108e) (w 0x1c6c23f8017070a 0x10444581f9005a 0x1dc45782b68083 0x1c7438f87110e32)) (q (w 0x1af4340868b00ef 0x120440f84a70d76 0x28044458d4508fe 0x5c250802d0082) (w 0xcfc38440ef83f2 0x1c6c42387110e16 0xb4020807f01de 0x1060fc847f002e))) (q (q (w 0x1c5c4188ae308b9 0xa942e385150742 0x1c24253807f0e1a 0x15244238a8f01e2) (w 0x1204387871f070a 0x1824357847f0e22 0x5c01686bb0d32 0x68410040ef83f2)) (q (w 0x1c340de8b0712ba 0x128424e849900fe 0x1c6c38f8bf10de2 0x11fc388870b01de) (w 0x5c240804111a2 0x27e430c40ef83f2 0x3bc0e381f90e1a 0x10446886090c5e)))) (q (q (q (w 0x1c2c24080170e3e 0x90a020c1f9005a 0x3260b780c9130e 0x1afc5ca864d06ed) (w 0x2077c1f9056e 0x10a402f805d08a2 0x199c0f3837910ce 0xef435f876b0c9a)) (q (w 0x3bc38d884703f2 0xb413f83850902 0x11fc00b87110e3e 0x129c577400189f2) (w 0xb438d884701e2 0x3be0fc847f002e 0x150c57784a700ed 0x1aec35e86810d16))) (q (q (w 0x1204000833101de 0x5c362802d0082 0x60fc870908fe 0x22bc26984a71a85) (w 0xe142408719073a 0x11fc38880170e3e 0x134c0a381b281df 0x18042408d4309a2)) (q (w 0x5be0fc82f90d76 0x133c633815d1439 0x5bc25a854504aa 0x3bc15781c7103a) (w 0x1174345871505f2 0x438b86bd1ad2 0x11fc38e87110e12 0x7e40168041070a))))) (q (q (q (q (w 0xc9c4a840019a8a 0x43406f80570012 0x1daa02bc2bf020e 0x24c0048ab703b6) (w 0x127424c848100ae 0x10462180010942 0x338c083405783f2 0x2232049c09911a6)) (q (w 0x2ac00487e3122a 0x222c04c80c9015a 0x128424e84990756 0x1040fd807f04aa) (w 0x2bec5e240998002 0x67c4f380ab110e 0x2bec52940c9802e 0x32406f80e31712))) (q (q (w 0x120412a809911a2 0x1fc020802d002e 0x47449640998002 0x7e403f870d1776) (w 0x27c0ad80bc8193 0x664122823f047a 0x181403f870d0902 0xef43b581db0d76)) (q (w 0x7e438d847f0e22 0x34645c780bc81c7 0x8fc64380cb013e 0x128424e84811236) (w 0x3c425386bb0c0a 0x1c441de876b03b6 0x211c071811708fe 0x32404c80170e36)))) (q (q (q (w 0x1fc3868041005a 0x15a065c1f90002 0x319c0a280931116 0x32c12d82630b22) (w 0x211c1de80e3022e 0x1c3406480990e36 0x104000807f0e22 0x127424c801708fe)) (q (w 0xbb2000c02d0942 0x1c64122826309c2 0x3c425386090d4a 0xebc016871b108e) (w 0x11fc00b84810002 0x1ee405e404183f2 0x246c11f830d013e 0x76c30283ad0082))) (q (q (w 0x1c7c35d869903de 0x1c6c42380f1094e 0x120400083af005a 0x1060fc847f002e) (w 0x1c240ef851b0a79 0x211c0f789710082 0x1c7c38e83850e36 0x1a3c1d483d10e32)) (q (w 0x1aec34c86090d4a 0xb423f8001075e 0x2bd2020c1f9002e 0x11fc24085150742) (w 0x5c38f8001075e 0x1fc2698ac280af 0x129c1fc85a11776 0x3c4209845f0e12)))))) (q (q (q (q (q (w 0x211c1de86df06ea 0x1c746a2871b0082 0x181430486a50e22 0x5c016847f0d76) (w 0x15c29e404183f2 0x1a2c0208077094e 0x1aec35e868f0d02 0x11fc24087190c12)) (q (w 0x35140168385002e 0x60fc8001075e 0x7e41de856b1391 0x113c28c88c6805b) (w 0x161c647404183f2 0x184460405792ea 0x24e406871a80ef 0x1c6a04cc4af0641))) (q (q (w 0x7d438d40c983e2 0x38e0fb871a8197 0x1c6a077c5810e35 0x157c38d40f18b0a) (w 0x45e2b1871a820f 0x1c6a0b7c4af0e35 0x152425a41798f92 0x6ce2ac871a8343)) (q (w 0x12520efc1f905b5 0x7e424841f183f2 0x7de2be871a83eb 0x1682100c1f90b49) (w 0xf1438d420583f2 0x8662a483ce842f 0x14f213bc3c90e35 0x7e42e242a983f2)))) (q (q (q (w 0xade0fc853a856b 0x123a169c1f90925 0x7e42e442db83f2 0x7ee0fd871a85db) (w 0x1c6a184c57f0e35 0x7f438d41ff83fe 0xb760fc82dc83fb 0x12ca191c1f90a7d)) (q (w 0x152433043258a92 0xcfe0fc88a2864f 0x1c6a1b0c1f90d29 0x241438d4363912e) (w 0xdd64ba871a86db 0x18221bcc79d0e35 0x7e43d1439d83f2 0xe9e0fc85dc8743))) (q (q (w 0x1ae21d4c1f90d75 0x7e435e43ab83f2 0xebe2a489ac875b 0x27f21d9c9770e35) (w 0x207c38d43c583f2 0xf3e4e5871a8793 0x1c6a1e8c1f913b9 0x7e415043d5949e)) (q (w 0x104e2a489448543 0x1e9a22ec5110e35 0x251c38d445f83f2 0x12462a48a66891f) (w 0x1ec2249c1f91511 0x1524481449583f2 0x12760fc89c88933 0x1c6a250c9a50e35))))) (q (q (q (q (w 0x2ca438d44af9572 0x12d647a871a8967 0x1c6a270c1f90f49 0x1efc38d44eb96e6) (w 0x143e4cd871a8a07 0x2d7a288cb630e35 0x2ea438d45198a92 0x14b64f4871a8a37)) (q (w 0x1c6a298ca830e35 0x2ee438d453793c6 0x14ee0fc88be8a73 0x1c6a29ec1f90d69) (w 0x200438d453f97d6 0x152e478871a8a87 0x1c6a2a7cbd90e35 0x291c38d45559542))) (q (q (w 0x157e58d871a8ab3 0xd622b1c1f91875 0x7e45a1435983f2 0x15760fc855c8acf) (w 0x27122b5c1f91415 0x316c38d456d8a92 0x15c63e6871a8adf 0x1c6a2b9cbf50e35)) (q (w 0x7e462f45618ac2 0x15de644871a8aeb 0x1c6a2bcc1f912f1 0x152464e457d991e) (w 0x1606650871a8aff 0x1c6a2c1c1f91409 0x33a438d458593c2 0x162650e871a8b0f)))) (q (q (q (w 0x1c6a2c7cd030e35 0x14bc38d4591956a 0x164e0fc88a48a5f 0x2fc22cac1f919b1) (w 0x1c6a2d0c71b03f2 0x15243ad455b8ab6 0x16964f9871a8b47 0x1c6a2dec1f91a65)) (q (w 0x152451645bf911a 0x171e611871a8b8b 0x1c6a2e4c91d0e35 0x2f7c38d45cb902a) (w 0x17466a8871a8b9f 0x23522e9cb150e35 0x7e46b945d783f2 0x178663c871a8bbb))) (q (q (w 0x1c6a2f1caf90e35 0x7e444245658aca 0x17a63cc871a8bcb 0x34822f7c5491ac5) (w 0xa4438d45f383f2 0x316062871a8523 0x365a0cfc19f0e35 0x15243b8460383f2)) (q (w 0x18360fc876a8c13 0x1c6a308c8510e35 0x1ccc38d42e385c6 0x186e2a486308c33) (w 0x1c6a30ec9ff0e35 0x37438d41ad835a 0x97e0fc825e81bb 0x1c6a311c7010e35))))))) (q (q (q (q (q (q (w 0x167c38d46279452 0x18a639e871a8b3f 0x24fa190c3210e35 0x7e437c462b83f2) (w 0x18c65b2871a8c5b 0x1c6a04ec09d0e35 0x7e446141498292 0x2f62a480bc8c83)) (q (w 0x1c6a1adc35b0e35 0x7e410f464b964e 0x7760ee871a843f 0x1c6a0e6c1cd0e35) (w 0x9c438d433b8676 0x15240fc826084e3 0xa362a4828c84c3 0x1c6a1bdc54906f5))) (q (q (w 0x6ac38d4135826a 0xdc60fc83708357 0x32aa11bc1f9046d 0x7e408f45498a92) (w 0xa8e151871a823f 0x1c6a1dcc1f90771 0x7e40d1448d891a 0x19565fc871a8347)) (q (w 0x1c6a233c1f908cd 0x7e40e8446988d2 0x7e6264871a83a3 0x1c6a264cc530e35) (w 0x22438d41018202 0x95612a871a8113 0x1c6a1c5c38b0e35 0x4a438d44fd89fa)))) (q (q (q (w 0x146028871a8253 0x1c6a0bac1750e35 0x26438d405780ae 0x196661786ca8133) (w 0x50410d8c4b0479 0x49c41a465d8286 0x198e66287748cc3 0xeaa332c39d0d5d)) (q (w 0xedc2178669901e 0x19de125862a8cd7 0x305a33cc56905d9 0x14a459b4685808e) (w 0x1da2294c5db0bb2 0xaa2345c75f0816 0x1a3638c87130f5a 0x11d2348c4d51681))) (q (q (w 0x348c2ee41218242 0x1a4e1ce866e88eb 0x286434ac6050751 0x77c1ce862e8d37) (w 0x1a7621084c883bf 0xa4234fc1db022d 0xedc08346a382de 0x1aae152862a8d4f)) (q (w 0xf12356c16f070d 0x67419f83950b3a 0x6761ce86af09c2 0xaa418c81691891) (w 0x6641af82b7033a 0x5a61ce868f0a7a 0x3320cec0d30ae9 0x2a54385417b82f6))))) (q (q (q (q (w 0x68c3318704856f 0xe4c16d431989c2 0xe4e5b48b3c86bf 0x179a1e2c4e30b95) (w 0x71427f459d8816 0x179e18e8a8c89ff 0x1a7a08ac1150e25 0xef400746638ad2)) (q (w 0x11c6238860b001f 0xb640be8a7b0459 0xea430088650bae 0x8b60f283ab0c4a) (w 0x6822ebc6990751 0xfbc0d0460b831e 0x4463f9811087df 0x2455f81910341))) (q (q (w 0x30f46c488fc8d3f 0x1dd2358c1c3037a 0x93416e46b59812 0x1ae66a480488d6f) (w 0x182e6ae860b11f1 0x30a35dc3bd0c19 0xc9a35ec9571376 0x1d3a35fc2f309c6)) (q (w 0x1b82354c6f50d52 0x199443846cf88a2 0x1b4e12685f08ccb 0x2447d81031959) (w 0x1a5634a83fa8db3 0x1c7c50482a50685 0x1c745dd870b129e 0x48436c81030476)))) (q (q (q (w 0x27c52580af0dbe 0x1c4c03f870d076e 0x22c2418acb0902 0x1c742058694815f) (w 0x2bc46c87130207 0x120c52c83cb07be 0x22c1db809f0902 0x18c1cd8382815f)) (q (w 0xe8c09884a48243 0x1c4c57a81688263 0x5a638687190e3e 0x1d321a1ccc10f21) (w 0x1cc21d1c7430346 0xfea34ac6a90dea 0xd0a088c40b0222 0x29e465f43439276))) (q (q (w 0xe0c240883e8d53 0x15c41c982b88db3 0xf6427785090ae6 0x11b4240887f1832) (w 0x7c00186d906aa 0x2bc05a80190042 0xbd4179821914b2 0x22c24183cb07be)) (q (w 0x2d140c384f48573 0x11b400c83830a12 0x1c720c3c021003e 0x43c35441118222) (w 0x1aa625885d089df 0x70c2a28c7f099e 0xd541c18c1917a2 0x64010801f0006)))))) (q (q (q (q (q (w 0x1c341c287dc8db3 0x13bc60c81c7030e 0x1c7c1ec80f30e16 0x1b6442d87130e22) (w 0x7c00182b90902 0x2b2c52c80af016a 0xf8417a82f30432 0x22c24183cb07be)) (q (w 0xc3548bd0830f 0x1c7420588088573 0x49c37e870d0d2a 0x15c45f380d1021e) (w 0x222068c4c90936 0x1cc03a8111020a 0x3442848383070a 0x4c45e784c9038a))) (q (q (w 0xae41ec80f30e26 0x2f3c26484f7099e 0x4c40e481c11832 0xbcc1f083df030e) (w 0x296456583cb0432 0x8400980190906 0x2d40588003003e 0x2bc04583b7013e)) (q (w 0x25ac3b9871e8027 0xfc66982f680eb 0xe6c03181210692 0xbd41a283ca807f) (w 0x22e4aa815680c7 0x1182057c0a507b9 0x196c0ed83fb076e 0x2c6052804906c2)))) (q (q (q (w 0xc7405888250e4d 0xf8c4d482f70dce 0x146c2d882450802 0x14fc134836f03ee) (w 0x2c426e82e68163 0x134c26787148163 0x160c0a382f90972 0x1b7c12780af0832)) (q (w 0x12432d83a70c42 0x9ba057c599195a 0x34609b81b90232 0x190438b80e714a9) (w 0x1c643d6871f1276 0x1c4c06881c7011a 0x3460e28119098e 0x1eb40468d710e3d))) (q (q (w 0xba40e381c5021e 0x9cc68486f10232 0x346389870b01a2 0x211c0ed85d70aa5) (w 0xe1c0e68297094e 0x1c7c49d87170f8a 0x3ce38582b30e32 0x3cc1c9839d03a1)) (q (w 0x1c643d681450d8a 0x71c0df81c50372 0x3ce06887130e16 0x1642082c00b1655) (w 0x1a3461e86090386 0x17041228a5503b6 0x66414f8b770b86 0x100408282d70a7a))))) (q (q (q (q (w 0x1c4c22c86f101ce 0x7c4270839d0d1e 0x31843898393071e 0x109c02487d908fe) (w 0x6f431b871f0d8a 0x2c1c0e481c70e1a 0x254c61685ec8223 0xedc29641198e32)) (q (w 0x19aa090c5bd0b26 0x19a42f7413181a6 0x1c3c36081310a5a 0x4c621380d30902) (w 0x4c422189c31411 0x48621380d30242 0x50c12e8b750df5 0x55e1148198826f))) (q (q (w 0x61e0b7895504e1 0x2c920e6c6810751 0x5bc3568539159e 0x61e0c3846883a3) (w 0x333210cc3d50791 0x8a60ac891f19ca 0x4de09b81530289 0xe2a0a9c15d08d9)) (q (w 0x5bc298854f0ab6 0x1c0d88a6284d3 0x5bc24085d304d2 0x56c0a9846d06f2) (w 0x14941ba415388da 0x55411a8c4b0b9a 0x2a8c17b86510126 0x7e41c3409382de)))) (q (q (q (w 0x14c400b837511da 0x1c2a783cb0126 0xc6c18f83530792 0x9c42ac82f7060a) (w 0x24e0a9816f1546 0x2a8c2ac848111e5 0x5bc04982f302a6 0xc141a382f68127)) (q (w 0xdd42d484b4846b 0x54c0b7866d020e 0x16ac3294269802e 0xb1400280230042) (w 0x19b418684b502ea 0xc8447681450792 0x9a6134815302de 0x9a6134866d06e9))) (q (q (w 0x5bc11a890b05e2 0x8d61d9801702a6 0x8d417a84811215 0x150425a423582de) (w 0xbd4247848105e6 0x24c11a8507002e 0x5c1348152846b 0x6c43284153846a)) (q (w 0x54a049c09302de 0x1f52049c0930902 0x224315415389c6 0x332a0d8c6950e1a) (w 0x2b7201ec047007a 0x15a44cf42358576 0x9a630683610d36 0x13aa137cc650b21)))))))) (q (q (q (q (q (q (w 0x140c15f87e3173a 0xace2c682f684e7 0xae62748a5f13a9 0x1c5208ec11d0e19) (w 0x70408e42d78bba 0x1e603c82e7837e 0x1e421081c11731 0x5dc28d407985ce)) (q (w 0x330c3c642e784ea 0x19bc0f8863f067e 0x1e40b442e9873a 0xb9e17381c3037e) (w 0x16dc20082e90e25 0x70c0e081770b4a 0x1e438882e70abe 0x108444042e784ea))) (q (q (w 0x348a13ac27505ce 0x180a173c09f0482 0x13b420a84a5025a 0x351400085b709a6) (w 0xba61ce868f04aa 0xb141db8b950d71 0x348c384822f03b6 0x1804258824504ca)) (q (w 0x26a179c4810752 0x348c3d981fd0546 0x5c09f8141013e 0x127c24b82d704aa) (w 0xbcc174840107aa 0x26e6a282750962 0xb5e1d5868918b1 0x9940aa8c77099d)))) (q (q (q (w 0x129c16b415589ca 0x26e0df809a85d3 0x351404d82e90999 0x5dc0b580170e22) (w 0x2e541fe409b8386 0x1204174c3a90c0a 0x5dc17385b70802 0x24c13a816b02e6)) (q (w 0x134c301409b8136 0x5de1228d7e82d7 0xbce2c08a850a35 0x10941f18aa70c91) (w 0x7dc04e8b3b0bce 0x9d404d82f302da 0xbce1ea85c682db 0x274179816d0961))) (q (q (w 0x224413885a482db 0x9d404e8b3b02da 0x313c393409d8136 0x1e4200863e82db) (w 0x1c7c04d87130e22 0x99444042f3813a 0x92c35542f585e6 0x268433882b4860b)) (q (w 0x5bc47642b58892 0x27604e871e861b 0x359a18dc40d0c7d 0xcfc61082ad0082) (w 0x58c18d86e30dd2 0x2754224889b0ad2 0x1e413a81bf05e6 0x220204ec711013a))))) (q (q (q (q (w 0x35c3a142ad82e6 0xbd404e86e70e4e 0x1e413a809b037e 0x1ddc2f8874e80f3) (w 0x1d0c2058aa8813b 0x1fc462740d7977e 0x35e38e80d70e4e 0x26840b6824d0139)) (q (w 0x1243ec840b1552 0x35e03c80d6813b 0x1cac36b8123177d 0x87a0b6c78b0e92) (w 0x48c1cb88950686 0x102c1af4123890e 0x30cc617851706e2 0x48c36a86dd0db6))) (q (q (w 0xe9c31c80490fb2 0x1b2c1cb82848247 0x48c3a687410e9e 0x2fcc1c080428247) (w 0x17445778aad028a 0xca44fd85268087 0x150c3e781dd0962 0x7dc0d682910a36)) (q (w 0x15c078857c83bb 0xc44be863c80af 0x22a429d8429085e 0xc61de840f080a) (w 0xc8c1248c490f19 0x9142db84d30d8e 0x1b4427081990a7a 0x9d61d68839090e)))) (q (q (q (w 0x9d439f8ce11a61 0x2cf419883ad0fbe 0x30d40dd8bfb037a 0x1152142c483090e) (w 0x1c646858b0d001a 0xfd4053871f160e 0xd5c17b42f38812 0x4642ff84e71ace)) (q (w 0x91412482470b6e 0xb1430e81db06c2 0x10045ca86b9076e 0x4a41d688390962) (w 0x65c20084c905e6 0xe7433783ad0fbe 0x1c3463087090252 0x102438882850906))) (q (q (w 0x10c42e441198802 0xa142588119026a 0x46620084090e22 0x2cf2124c2ad0289) (w 0x4641244285979e 0x6c208cc4010992 0x914041850d13e2 0x5e40048185100a)) (q (w 0x138c3bc8c4b0b6e 0x10fc18482f7058a 0x247c1a584330876 0x15540b7862708ba) (w 0x6c6633858e8107 0x2aaa0e6c1cd0979 0x312c124c18515a2 0x2413b8107058a)))))) (q (q (q (q (w 0x41e0b7836b123e 0x68a156c1a30e39 0x1c74659847f197e 0xc261c786c485e7) (w 0x109c6308cb305e6 0xc6e2138c6085e7 0xc7655988e71609 0x32fc184823905a5)) (q (w 0x8e618d8cb308fe 0xb5207bc0f700dd 0x124c07c870d10ca 0x110c09a80f700de) (w 0x15ec306406f8e16 0xeec06a81e903c2 0x1bc02e805f0bfa 0x1b146b386130d42))) (q (q (w 0x4d437884570e16 0x100420484030886 0x11fc65f81f105a6 0xc6c17985991966) (w 0xe9c30385f90c72 0x28aa02ec2390b76 0xc7421189a908c6 0x8e402e83850d9a)) (q (w 0x1a4c1798cb30906 0xe3c206845e80bb 0x120c38787130dbe 0x17e23f805d197e) (w 0xe3c037c40d03e1 0x3563898c610dbe 0x1c7a02fc05f0d89 0x3de2418d0b186e)))) (q (q (q (w 0x3e657688530921 0x99447181710df5 0x125411583fe82e3 0x7a613985be83c3) (w 0x8ae1d0866306c1 0x8e011801b0705 0x6ba11cc1c7058d 0x3c406e41af8286)) (q (w 0x60c0d3804c81bb 0x1c7c233871c8307 0x31fc34f80c8834f 0xa45438b8d0156) (w 0x99c413815b02aa 0x2460488a588053 0x9961e7836d04ba 0x2c6403488270649))) (q (q (w 0x153409d42738322 0x29431683610092 0x1534117413b849e 0x1b6a100c24d0402) (w 0x32d438f86c91672 0xa2c38c839d0d1e 0x1294189844300ca 0x5c6a288df09ee)) (q (w 0x7426784d30002 0x90c107827d0256 0x104c12a8b83027e 0x1fc00280190036) (w 0x65837a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843409),(5,12550545441),(6,123624987840968476690931730),(7,846849518568709254457613467720),(9,14161666199),(11,2072801),(17,936862535503896711),(19,916148173254470455440685531186),(20,9187518993483259125902),(21,7261716727097430491967127309467727),(22,563016481593114715),(24,57495885442121480643095486070796730374),(25,6774587279018832520536411041497158),(27,127557845844088),(28,15101305032),(29,544759510679549847462451773586),(30,56825823015510043947835531),(31,64080706283422559432220811),(32,563013732679770189),(33,1058470171877269618),(36,428),(39,1058466319492587659),(40,1013413832557961330),(43,9150643533480057020530),(46,986390583445758096),(47,120409006768272),(49,950373334587629714),(50,614088083253503964501718982791),(55,1585320400517333017),(58,9298140861647639371873),(59,7453250304037310570635),(60,136903828775026),(61,6937411062853300212682058814324815),(62,28110587807869520008265734),(63,1581239),(64,12080971921),(65,41376988307056859495008441344609026162),(66,127555697647705),(67,7584153680),(68,105563586183201),(69,1085496717980836020),(70,16980123835),(72,981904029939859639),(73,1058472921126355058),(76,1121525515335147634),(77,1121520016904495218),(78,5111721883151362335641115766251552),(87,10201538615),(88,626472924144790110932994768992),(89,1585335794821406800),(94,12618608894192221315094),(96,842273747176202390),(97,9298280541962477576307),(98,9187564043226246914162),(99,13208985781440458899554),(100,100617462112370),(101,102816485367922),(103,1441283826516459552),(104,136904231624762),(106,12987516717776979099665),(107,5111721883151362335667505186168864),(110,9335133485066920304754),(112,120407060603014),(113,99517816004722),(116,1008919578779279507),(117,1117015858796429344),(119,136905640812658),(120,139104664068210),(121,15033966650),(123,9187464916748666150993),(124,71032730812578761746595955),(127,66800826086393288456257672),(128,824258247879999602),(129,136345952075798),(130,123157852200993),(131,74962256311735310139850866),(136,136905372688571),(137,105563586494497),(138,123155772538913),(139,134154512908402),(140,5050889501762491855947771490811993),(141,1121499123834839191),(142,105563317993505),(143,436897547668365329),(144,9187532493836646572123),(145,41875712484228387537831485869031956520),(148,9298280538107340922913),(151,12885393440),(152,75264266360649894839148635),(154,1139547609688113266),(155,1121499123834781831),(157,544998782736457753),(158,222104838832168),(164,12322938501628649136142),(166,93702598165047054264844328),(169,616563963000100890667562369176),(170,1121523314634186921),(171,292764214966353943),(178,35364179619045444489150503),(180,76171182126842489584107552),(181,1657456619905220687),(182,74962256118053583094415457),(183,129208120270962),(184,1121515067021910185),(186,9039963065737721258098),(187,12886417440),(188,842271545871089778),(189,576945347090337350419834077318),(191,2535600817310994151401200980156456),(193,909822242820571275),(195,8892389116448727572594),(197,139100838273117),(198,9298280512273448853643),(204,4362534944),(205,1116998272919207993),(206,698121168188039223),(207,842273745968218226),(208,15705333875),(209,66526963695648),(211,7708108007183073574119908642873376),(213,8670811972445465002098),(214,1139547609687761010),(215,8117522250671699763352),(216,6899906534668695027826),(217,134705409581170),(218,72543814246023676207759392),(229,75263897281638387554648097),(230,57181517660198),(232,1080993118688862322),(233,123707944550432),(234,16174710929),(238,9335174024060435013746),(239,4362567736),(240,846785747436581176239911788595),(244,842273747042017394),(245,34456378341592113233592338),(247,13651707627107813056562),(248,1585320401054597152),(249,1103450635766685788),(250,1585320401323098144),(251,139104933027954),(252,75264524642104469267742834),(253,102816619585650),(254,100617327632498),(255,102816350888050),(256,7626953570371634206016490975977494),(257,7018337717187497962871710070562898),(258,1693419988130267224),(259,123159933231247),(260,921139219441970303187357958226),(261,134702725259445),(264,105565599539232),(267,120410819158130),(268,1099002568523849842),(270,66497598520821549844570252),(271,96723216208178772049739808),(273,74962256289195864613126176),(276,8670987648568349089959),(277,63473070155292609173970966),(278,42921109640222703962300442),(282,842272646657949843),(283,20771520163811004558456401839370944518),(284,1139547610627449013),(285,113812004331655),(292,131957167767725),(298,123707944304754),(300,1121523313359126711),(303,8634112174262502154254),(304,8634112174264918368306),(306,1121516166265086066),(308,75259875432020269081182230),(311,6899856995072794116210),(312,1058472920589369458),(313,1058459724167602291),(314,343046002945987933917392894879980575006752),(315,120410684416114),(317,139102986281117),(321,37783101309053563839307835),(322,123158188687393),(325,1499200),(326,837770146072289395),(328,134155587002482),(329,7859263322892843270280),(330,1053956124741918855),(334,120409074057355),(336,11806208973589042167833),(337,1017933375104016498),(339,235859404849174),(340,202317723697232),(341,4612194957624229470234),(342,136345952059424),(343,9150670551777742864441),(345,1121531011081502901),(346,37783211994024354503131168),(347,11437819058456290058278),(348,1121528814138826921),(353,9298023806543120048160),(354,124258908258418),(357,9335110968167825211549),(359,129758144356491),(360,15033630809),(363,9298240005709620797519),(365,1585320401323098192),(366,1441187618913452064),(367,175926223011872),(368,108203325485551235583762511),(369,41875103907941224101078813803156865050),(370,1139531664017686696),(371,101166211072023),(372,126457662341142),(374,1711436585662906428),(375,916146359717779714712833245200),(378,1121516166264987762),(385,13651644520086704447538),(386,4611978784842451255321),(387,1121530462734835865),(390,9187537021627878678642),(391,69520909405732027682111622),(395,13651644583316340760626),(396,74961665939322517894856736),(402,15436898419),(403,9298280537014675341427),(405,66800678634040638034854036),(409,1035941726299537547),(412,37783175096033157212422223),(413,8338910206652945940594),(415,53332488683552),(416,134702725243034),(422,76171329660240140008595571),(428,436899196801646618),(429,626464158805286995980201558130),(432,30790016974870),(433,842273746773524594),(435,131954281717904),(436,9334894773394673320070),(437,1117024664487215239),(438,1121511768218574962),(445,837770146273615987),(446,15053106165233813717064),(451,1135039063265132731),(460,9335174030109896728768),(461,116562259992721),(462,413),(463,129205166981262),(464,66528238829624),(465,9150593972434954092576),(466,9335174030111171772494),(467,432),(468,420),(469,416),(470,424),(471,76171514199764863985320051),(472,67707852726712808970059920),(474,97863179329587),(476,563008783401001039),(477,4243124977508542398470),(479,13023964301730452537376),(480,1053944577520648327),(481,1085496717980950733),(482,9335174024612338540658),(483,12618117938603604172822),(484,1099002568523808882),(486,8523413688831779987629),(487,1121515066753458290),(488,517970588104065103),(489,1121528813870252205),(491,8670811972446337450118),(492,129205166858375),(498,1135043461982658740),(500,1121523864255766681),(502,606662256222175263997708968090),(503,9187523508628027252851),(521,6863013045421294633075),(522,123709890822301),(526,1121496924475826326),(533,76469022621574281231269920),(539,1040433231030558870),(540,15503769769),(557,15828346847369078964246),(559,53332220182560),(561,139103053766856),(562,121510733349021),(563,7708108006276379231926934898696224),(568,6936868841489094409861329377149000),(570,819738701978075215),(571,139103053611165),(572,139101979648157),(573,1008927827197239452),(574,1121530462734844065),(582,1085494516138827890),(586,517972787932479526),(588,623997044287575753677314777203),(590,63779392733266),(592,1098981675721973874),(593,1139544858694156456),(599,9298276030114432434290),(601,9298276030114096889970),(607,842266599142613106),(608,136352328237088),(612,1121515066619011186),(620,123158188744737),(621,100953940049995798590119950),(623,53330676473881),(624,53332488618016),(634,9150670557827942711496),(638,1040432681274450034),(639,15033966625),(641,846779546565165170),(647,842274297670320242),(648,623996741834566266351730892914),(649,1441290432110084152),(652,9298280536463375671411),(660,9335137989766931775669),(661,9187577545776241746090),(662,1121511768487010418),(663,9335174026808475754610),(666,9298244509318174605513),(667,9335174027361318928498),(670,4362567712),(673,1139547609419415666),(676,1103484175300837491),(677,1121520564311597170),(679,1017933374499733618),(682,9335174026812368273522),(686,436892599463444502),(688,124257498996850),(689,1116992767508578336),(690,8338923720201010036850),(691,106394622792065170368888849),(693,871585959134056323021737304096),(694,6936818044912748806259),(695,68312352417405634432147570),(696,9003029023753044934770),(697,9003029023752843591794),(698,517946946456313882),(699,9335133493863080435826),(700,307045703955184262902547415072),(703,6973707030560253460595),(705,66527433523256),(706,1017933924591100018),(707,124255217016946),(708,846779544820039794),(711,6936818045460960821362),(712,846779545558401138),(713,50583642456090),(714,1053962173397303378),(718,544997684231807032),(719,1139531664957284466),(720,563012631691485213),(721,9298276019114752237646),(722,9335174029561080127602),(723,13872496536165609381943),(732,15503081578),(734,63228093358106),(738,102266863689843),(740,1139547610090717298),(741,1139547610493419634),(743,1121515067424546930),(744,124257364779122),(750,56630755057686),(751,563016481593196636),(752,1121523863517569138),(753,9003006506854553919602),(754,486447589735653418),(756,115461405974642),(757,76472675203001665288863776),(758,508960090113040416),(759,12766200861180407210010),(760,53330676482080),(761,5906153494),(762,128655344099466),(763,216055242899462),(765,222652312666118),(766,224851335921670),(767,224853617901608),(768,3449143),(770,3449175),(771,3547451),(773,1040445325926522995),(774,63779392602162),(775,3350817),(776,1139531116543623282),(777,222656742391880),(778,66498004475290311619412001),(780,842273745229897842),(781,9334894774494520754291),(782,1121520566325100658),(783,176486179553302),(784,3547447),(785,1139513520599122034),(786,3416379),(788,1139531664151781490),(789,35738154893344),(792,73752518646206061589266546),(793,596758433233301074223644999712),(794,563009333223759931),(795,139104932995244),(796,3547457),(797,1441220604597854264),(799,563003285842886688),(801,224306009833544),(802,222659225526348),(805,102816619503730),(806,3514703),(807,3187027),(810,8671010159418250674290),(811,127005875388566),(812,9150449851753615007760),(813,3514711),(814,134702456807590),(815,3383643),(816,542279700448223087761007190156),(818,563012083009683516),(819,3514715),(827,292766964819165209),(828,1711502556964552764),(832,3449191),(833,3481959),(834,8117414163180929843339),(835,3383659),(836,3416427),(837,1117015867520663641),(840,108203325485551235583762470),(841,353),(842,1135012671697158205),(843,3416435),(844,3449203),(845,63228026224662),(846,1121520014421336178),(849,1099007517198622834),(851,134155586125907),(856,136905372786904),(857,563003285641101341),(858,9298276029017134923869),(859,11806461178467179749408),(860,5503500310),(861,63779392675890),(862,76171514199764864320782451),(863,9298280536464919437427),(864,128657490829387),(865,8043483056850581823504),(871,12765709912188456771610),(872,1080987069696835665),(873,544988885588303904),(887,8670987648018660417692),(893,1121499123901980838),(894,1135030266030686301),(937,113809252540550),(967,75264155684704996470218931),(969,12323339334091253866566),(973,3449209),(975,36574286124865180886564896),(976,13872496542763753201752),(982,131951059804241),(985,100617260703894),(987,544999334170386520),(989,1053962173196869770),(990,101167351931015),(992,8855419025868775497821),(994,15771983930),(995,124523824041332732282282016),(997,1135043461982617785),(1000,1139543212648366288),(1001,1139543212648317130),(1002,75264192533143952200892568),(1004,3514721),(1007,3481935),(1008,995415378242396298),(1009,102814874558598),(1010,1117024664621293736),(1014,16643792985),(1015,16644833369),(1018,3416445),(1019,12953485480),(1021,213310893555784),(1026,129207784415405),(1028,3579082729848245288992),(1031,3416411),(1037,14630674515),(1040,15637840044),(1041,3579028676757112152089),(1043,127005875323022),(1044,4462669912695872074095269986320417),(1045,544759510679549847462585991314),(1047,128650578813027),(1051,842274297670213779),(1052,3481969),(1057,102816753819802),(1059,138555109056627),(1060,37222278560237887437003879249375002760),(1061,455612715245090992391564951686),(1062,1053944578527314058),(1067,1666466567536140338),(1068,932356183070220359),(1071,13651108582383788974135),(1072,139104060407989),(1075,1558308699096301594),(1077,1612416766616289350),(1078,100616723685511),(1080,14020088508102268911676),(1081,12282306710),(1084,136904298930380),(1095,1053944578997272718),(1096,1139543212648243404),(1098,12987016787981636993041),(1101,136905573990569),(1103,100617461899411),(1104,563016481593032760),(1108,27506161805062804009533446),(1110,76171514199766513923891408),(1114,123709622419609),(1115,1855549571292463129),(1116,134702725243050),(1117,15237573608169932406810),(1118,11409891470),(1124,100616656593031),(1126,869297543762387097),(1132,1121530462130856089),(1136,109413756493959),(1139,1139547609419391129),(1143,1121515066753458342),(1149,100615582834826),(1152,9187577558973266985127),(1155,37783396483986388673036367),(1156,1013429226123526328),(1157,8707921672962785788108),(1163,12322934004627232383050),(1164,1121528814205984976),(1165,101167352135815),(1167,129207784661131),(1170,3099408830539973672970),(1171,119861331779735),(1179,75264635322574957228515506),(1188,27506161805062803942424582),(1189,1666466560019808338),(1194,1085496717980852429),(1196,136903694680181),(1198,68723839295520),(1199,4169432579004432842784),(1200,1139543212648267957),(1204,4787230566592869173743951543910560),(1214,1504253408134668358),(1215,103375628089504463544025158),(1216,11806479192865622130720),(1220,103366643654795),(1222,11806479223652350386217),(1224,1540287703315791951),(1225,76171182131347189529133243),(1227,13577366650333038239821),(1232,12987070831177367224352),(1235,1044962122311344334),(1236,136903761952921),(1240,8301958157414907936913),(1244,1441220604597854240),(1246,1139547610493149365),(1248,1139544860908806325),(1249,1139547609687875765),(1254,1139539913106366621),(1256,1540350927046377542),(1261,37782510941183410327478304),(1266,139104597278893),(1271,102816283992234),(1276,136352328237113),(1283,869297544567718041),(1284,138553499271261),(1289,1121523315305160857),(1290,1121523315976560841),(1293,1540294300586934342),(1296,1139547609687883957),(1298,827016490278295039179135508494),(1307,136355549880537),(1308,76473745650164369345314984),(1314,129205167079578),(1318,102816485294234),(1320,1040455772562309263),(1324,119861331779730),(1325,1035927981263011974),(1326,113810863341714),(1330,106115020071065),(1335,128107668996300),(1347,127005942538390),(1349,1135039063399309484),(1351,13651113095329869160503),(1354,11437499272096421175334),(1355,1139544860908806312),(1358,1121528814205796553),(1364,76170370280882236046180384),(1365,1135039063265132714),(1366,129207784399021),(1369,1121528812863299737),(1371,100617260572807),(1374,102816283992218),(1375,1040455772562309254),(1382,837764649587949706),(1384,139103993348269),(1385,12550774938),(1386,1103484724587069579),(1387,1134992874514653275),(1388,102815948390539),(1389,833266548525547670),(1398,8670987648019868377226),(1399,129207784521915),(1400,12416614572),(1401,1135028616763613340),(1402,131957099831405),(1406,7121285484550198501536),(1407,9799082127),(1409,1058470170803470504),(1410,16174710952),(1411,1974452),(1412,132506923581613),(1419,136901614297260),(1420,129207784562827),(1422,15772475506),(1423,12618090917005437296662),(1430,134705946517685),(1432,1058448727910523015),(1437,123159866613912),(1438,123158188392481),(1440,13208386729564038815782),(1445,9187577558970179969174),(1446,9150666051479267508390),(1450,1695834),(1451,1121523862846480534),(1452,1558357079218675738),(1454,12953485484),(1459,842273747646120104),(1469,9334894773395344654475),(1473,101167351849095),(1474,136903225057464),(1477,100617461899402),(1478,127005942538418),(1479,8523413688831578546310),(1482,15436726343),(1485,11437499272096421175318),(1488,120409946644614),(1490,103366643785875),(1491,1612416770911297606),(1496,544988887132012576),(1498,1540357530223050834),(1501,136349642924089),(1505,136901614207129),(1507,1504258905759932430),(1509,6863017558368784269427),(1511,1474705),(1512,8634008573884658434183),(1513,1121530463808970936),(1514,1121530462734844057),(1515,1085496717511073962),(1517,1396207697397170198),(1520,75264635322555715775013008),(1529,129205167005838),(1531,1121530462734917785),(1533,15772237997),(1534,139104060121269),(1535,13651108587333000847410),(1538,103916131229862),(1540,9298276025712023183453),(1542,136904701427881),(1543,1040455772562448518),(1545,936862535503691847),(1551,9187577550176569983128),(1554,1121530462130831532),(1557,6899906536868456636566),(1560,1062978719373934731),(1562,139103993290925),(1564,74961665606032506372161568),(1566,1121528813870317752),(1567,1121498023584923801),(1572,37782510950181813489213480),(1573,134702188298408),(1574,119859250946183),(1578,65288783476248604570755222),(1579,6936818046012461826194),(1580,109417084915129649931706447),(1584,737358),(1585,9187564034976889798809),(1587,103916399558813),(1589,13651108582384392953911),(1590,53330676506653),(1591,9298212975316300472413),(1593,1824007880823758854),(1597,990912328102002771),(1599,12080996520),(1603,828762948696744074),(1615,465519862336850895076083253388),(1619,1139544862251368636),(1622,16644243545),(1623,13577366650333239713809),(1626,13577312602188029632529),(1629,842273747645841542),(1633,76170370064718250629636177),(1635,119857236893723),(1637,56825306493165181198278796),(1639,100617394946215),(1640,123158188490785),(1643,1134960438518939680),(1645,16174710956),(1653,12766200854575686836250),(1655,132506185105441),(1657,842274847224807566),(1662,534854175943384603354314457224),(1668,12953297049),(1669,131955220553809),(1676,842272097640358027),(1681,12215058455),(1685,8671005645374336647302),(1686,1121496924475957398),(1690,824258249557745814),(1692,1121528812057993369),(1694,139104395559032),(1698,1843278),(1699,127558851780647),(1701,563013732679901244),(1702,175926222979104),(1710,127007485935751),(1712,1035952721482965170),(1715,224306882355276),(1717,103371201177185291807932438),(1718,12416614571),(1725,833266548458487961),(1726,3408064),(1727,12885360672),(1728,8301904130713262031001),(1733,1139543212648169641),(1738,563012083009724495),(1740,123158188458017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c117c3910d89 0x43c096828b0e32 0x138c6a28415094a 0x134c03284dd0b5e) (w 0x7400084b1099e 0x104c12a8b83048a 0x1fc00280190036 0x4b40d28c9e80cb)) (q (w 0x4746bf412d80a6 0x8bc38c42c7825a 0xfac3e58290845f 0x14c0d28ccb0212) (w 0x3514117825e85a7 0x4ac13382d3037a 0x5c03284d1058e 0x7402d847f189a))) (q (q (w 0x2e0c121820f048a 0x6400d841304aa 0x289200ec07f000a 0x124326822f0292) (w 0x4243f08bfa80cb 0x11fc0018053034a 0x3512029c12b0902 0x14c032c1bd00ca)) (q (w 0x83c02d8c4d04fa 0x4fc12a8b830486 0x104c00e847f0126 0x1fc00280190036) (w 0x99c096806480a7 0x313400e809300a6 0x90c107805b08fe 0x6c20982551706)))) (q (q (q (w 0x2bc403f80050032 0x645c18243041e 0x2eec31d40198036 0x1ef200dc39d0c5e) (w 0x18bc00d8513048a 0x1fc38f870d073a 0x1ef200ec70b002e 0x512029c01d04ce)) (q (w 0x21cc14682430192 0x640018159159a 0x42634a812e80cb 0x125c109882b0c2a) (w 0x974477847d1236 0x1403f8c050cba 0x7423f8c4d002e 0x171404d405380a6))) (q (q (w 0xc5668053028a 0x7c00e801908fe 0x684268401980ca 0x2a1c470801d87b2) (w 0x8400e405382be 0x2d64388401d82be 0x34c0248bfb0cce 0x694528829b0342)) (q (w 0x7b45b38cf318fe 0x14c0b9801d0486 0x57c00c848108fe 0x1c3c3608500803b) (w 0x353431786870e2e 0x178c49384a5021e 0x33cc602865d022e 0x7ec14584810002))))) (q (q (q (q (w 0x9141b180930c32 0xa8c253815f0a1e 0x640f4817d08fe 0x7603f801d04aa) (w 0x136c0ed839105dd 0x6ec02d8243144a 0x351438c81b710da 0x19340ac81bd0302)) (q (w 0xa8c1d486990092 0x11fc00e80190962 0x90c0ed83028043 0xac0ac8b1f013e) (w 0x196c38a8d450e32 0x1a641d686830092 0x7425882a30752 0x64010813708fe))) (q (q (w 0x90c04f80bc8057 0x12432d81c316ce 0xa8c010802b02b2 0x64240847f0962) (w 0xc9430c4021803a 0x5640108aed073e 0x11fc2408019003a 0x257438f40198006)) (q (w 0x26442b486a6803b 0xd414440218f42 0x1dc0ec402b850e 0xa1a01ac19117f6) (w 0x18043038b9b05b2 0x14e0f283a9074e 0x30c2032c1470929 0xf4c68540778322)))) (q (q (q (w 0x134c01b412d870a 0x21c3e382450802 0xde1ce81990bda 0x14a2043c437150d) (w 0x2af2097c2cd08ee 0x2b6c120413781a6 0x94410682dc8293 0x3bc08b41598af6)) (q (w 0x83c08b40e381c6 0xb6c389415f8436 0x15410e89b082e7 0x8366b681b683db) (w 0x66e12b828b0335 0x1ada107c23b0529 0x15a431c85d9053e 0x86e0f8879f0cf6))) (q (q (w 0x8762d8858d064d 0x16d20c6c18d1975 0xdf2105c25d0416 0x94c12884670bfe) (w 0xe74315862f0d5e 0x172c2718462845f 0x129c4354135826a 0x90e57e81448483)) (q (w 0x1c2c26e82a5019d 0x82c38f870d017a 0x16d4625823f013e 0x5040a1821d04ba) (w 0x32b424080170802 0x18bc024865b00fe 0x33e168847f073a 0x74a105c2110e3d)))))) (q (q (q (q (q (w 0xa5a0e9c2d100fe 0x1b3c0c486f118ce 0x63455e80d30bde 0x5c4388871f028a) (w 0x5c20080cf03a6 0x199c00c8cad0902 0x33e168847f0092 0x1c241de81e504d1)) (q (w 0x348c65687110e16 0x5c606782d108fe 0x62642183410b69 0x9a418081e71291) (w 0x1c3c1de88670d72 0x199c24087110e12 0x1c320e9c47f0092 0x51414f85190cee))) (q (q (w 0x9a40ed8abd0532 0x1c4438480bd077a 0x5c40e980d30312 0x120400b8401080e) (w 0x12432d8d23195a 0x1b7c168847f019e 0x63c596852a819f 0x2f435f803882e3)) (q (w 0x129424080170176 0x196c2008001021e 0xb4423f80cf0092 0x8ba067c6df195a) (w 0x1c340a282a5032e 0x1c4404d807f079e 0x1c2c00b871f08fe 0x113c309867c83a7)))) (q (q (q (w 0x1c6462c8283095a 0x12dc0fc80930b72 0x1fda0f3c71f0e22 0x1c24182870d0b9e) (w 0x100438f870b03a6 0x26c2038411002e 0xb44067847f195a 0x5143f18abc83a7)) (q (w 0x641e781fb04aa 0x87623f809b00fe 0x113c14d80d319d5 0x19f40a2861300a2) (w 0x129c256817d0ba2 0x16e457a8c590bca 0x425b81f90126 0x1c7c23f87110136))) (q (q (w 0x146240870f002e 0x1f520fcc1db0769 0x6e40de81bb02d6 0x1ae41db852d028a) (w 0x1a3c3448051172a 0x1241ce83ab0cce 0x74c10e8d230e1e 0x32b404d8411080e)) (q (w 0xb44240847f0802 0x77a0b5c6df019e 0x2fc03f870d054a 0x5ac38580170e3e) (w 0xa0433c41d385a2 0x22a41db842d022e 0x1c545ca814b0d72 0x1a2431081e70462))))) (q (q (q (q (w 0x76c0f186670d5e 0x1241ce83ab074e 0x1c2c0e9870906c2 0x5c388871f0e1e) (w 0x43c25284430902 0x2fc05d84010002 0x26c0b584070822 0x33c168847f195a)) (q (w 0x77e2e7824283a7 0x1f5438a8b950481 0x319c0ef80510aca 0x76c33386890d02) (w 0x1241d583a915e6 0x874384803906c2 0x101c656809b03a6 0x11fc05d80bf0822))) (q (q (w 0x12940678481002e 0xb44000816b021e 0x35aa05dc6df0802 0x196c38e8d230276) (w 0x10ac19f40bf8092 0x1c7445b870c819f 0x1c220b5c07f073a 0x5ac09dc71d0276)) (q (w 0x1fc09d416b8176 0x4ee05d816b1b32 0xcfa0b5c3bf1341 0x18e46a641d38896) (w 0xe842e0862a83bf 0x1c7a0f1c257067e 0x95c0f180cf819e 0x1fc38e870d0176)))) (q (q (q (w 0x78e03f8d990e26 0x1c220f3c24f0e11 0x348c1fd83b70456 0x79c024865b0176) (w 0x4ee38e81e30276 0x8aa0f1c59f0289 0x16420f3c049054e 0x2fa10ec26f057e)) (q (w 0x2ec17440bf80fe 0x2282115cd230902 0x1c7438f870d04ae 0x4ec00b847f017e) (w 0x79c38440bf8176 0x66e0cd871c83cf 0x79c024845b0b05 0x2fc24082e90336))) (q (q (w 0x66e05d813b0e3a 0x260414f858f0e15 0xe743178d230c56 0x1c7c00d870c83cf) (w 0x6c200dc13b002e 0x6c38581fb0f66 0x66c04f8d230032 0x6e09d80bf04aa)) (q (w 0x6c03f80af0e11 0x8041fd401b8e3a 0x2be3cd86010c0a 0x307a00dc01b0dbd) (w 0x270c2c584351086 0x6a05fc47f0036 0x2441b6413b84ca 0xbd40a28b17079e))))))) (q (q (q (q (q (q (w 0x10c4194835a8123 0xf3c1b689bd1676 0x66e23f801b028a 0x3bc2a580c9126d) (w 0x29ba100cb17028a 0x97459d85b3042e 0x5141e780ef06da 0xbda10bc47f0036)) (q (w 0x2e141d8422f8f1e 0x6c1e981cf187a 0x5bc4d3830c839f 0x333c37d424389ca) (w 0xe045f98144849f 0x5e44f7425195de 0x1af20bcc18115b2 0x20a12bc4dd07de))) (q (q (w 0x9c430e82c5045e 0x5bc581834b0876 0x348a041c4830486 0x1c4434d809f010e) (w 0x257407b40878176 0x1c2c22f811f0d8a 0x1c4c387801b0176 0x14140d0422f88fe)) (q (w 0x39c35e8919149a 0x117c37883851a16 0x8bc05f871f0d66 0x2ec043847f0e26) (w 0x26e438f40878036 0xe74242862f002e 0x219a05fc70b045e 0x8dc0c68145026e)))) (q (q (q (w 0x1c7c17d801902aa 0xfe40508d230146 0x1a6c00b865b0cce 0x1c442428049077a) (w 0x1c3c25b801b0176 0x2ec096845e81cf 0x4b623f87130036 0x4de19f8c490ced)) (q (w 0x342c41182f91819 0x157409b871f0c6e 0x58c0aa87091a46 0x11fc389812d028a) (w 0x6c05d80bf01ce 0x11c2043c0870e1e 0x117c32d8a1b062a 0x1c4c05fc049067e))) (q (q (w 0x12dc1b98b550902 0x21e38680870176 0x1c5438783d10e21 0x4de05d8087025b) (w 0xb9c0c6cba716ad 0xea42ee8681013e 0x348c00d825d0176 0x318438a8b950bba)) (q (w 0x21c05d8137084e 0x1b140ea8d0a845f 0x318405d811f08be 0x4dc23f8713084e) (w 0x34b451c411f845e 0x1aec4e681db0c6e 0x1a841048159105e 0x286c37882fd0c26))))) (q (q (q (q (w 0x110c22284470896 0x1c7c32d862f0d2e 0xeac19f809f1a46 0x1a6c31f8049073a) (w 0x1c5400d85990176 0x2d54389870d077a 0x21e043811f0902 0x1c2c0ed81310531)) (q (w 0x19dc1828361053e 0x9943848d230496 0x5c38f87110036 0x76c1258360823f) (w 0x140c14b87091a46 0xa7c152817d0e16 0x31457a853d0bca 0x5c38f811f028a))) (q (q (w 0x1c343878711090a 0x21c03c8b1d0b72 0x110c19f411f8036 0x4c600d80bb035a) (w 0x91403781df0cf5 0x1c4c1e981cf070a 0x1b1209bc01b08fe 0x19d441c8caf0376)) (q (w 0x4dc685871900de 0x55410b81310e3e 0x6c2dc847f0e26 0x1bc26f870880df) (w 0x47c23f87130e1a 0xac2fd406f810e 0xa84129813d03d6 0x79c3178625054a)))) (q (q (q (w 0xeac38580a10146 0x1c7c0d885dd073a 0x121400b82550032 0x2ec38687150e1e) (w 0x5140cb822500de 0x21c00d807904ca 0x25fc32787fa823f 0x1f7c4be84530712)) (q (w 0xeb419f845f0c0a 0x18dc2d241378752 0x1c7a09ec01b0336 0x2ec09e8155826e) (w 0x11fc389842718c2 0x4c40aa413d972a 0x31843898b95027a 0x2ec08f842708fe))) (q (q (w 0x1c3a08fc06f010e 0x4f605d871508ea 0x18a414f86770de5 0xcfc221844b1442) (w 0x4f20aac01b0176 0x1c7a037c11f00de 0x2ec09d863f02aa 0x1c7c09881450e26)) (q (w 0x1c4c5aa80bb0c7e 0x21c24180790902 0x1be037870d0036 0x36c0f680e70e15) (w 0x1134252892510f2 0x10a40698443089e 0x286c17d823710ce 0x203c302871f0e1e)))))) (q (q (q (q (q (w 0x28c00080170902 0x4741d583a90142 0xef434d8d990226 0x12dc087801b0176) (w 0x20a2043c06f0e22 0x45c2da8213092e 0x14b40af85e901c6 0xea430283fb076e)) (q (w 0x51410080ef1a46 0x366400d80790176 0x129420b81ae8143 0x1c2c14187188147) (w 0x1e400c81b10b72 0x54c22180170e3e 0xf4c0518497082a 0x4240870f0142))) (q (q (w 0x1c440878d990226 0x6c043807900de 0x28623f8d98810f 0x21a051cd9900dd) (w 0x144a043c06f0142 0xe9c03c81b10c72 0x6417480b9025a 0x5c240822b0226)) (q (w 0x28400d80bb0146 0x2d52037c08700de 0x1bf419f40878d36 0x297434285f48143) (w 0x17a407187130142 0x10941ed83e70a5a 0x138c2628c1f0472 0x178413580990432)))) (q (q (q (w 0x21c00d85cf01de 0x2ec03f8d23090a 0x110c19f80b08143 0x1fc2aa81ad0592) (w 0x28c66b8b548147 0x21c03c80a1028a 0x1bc03f8d23090a 0x28638980bb0036)) (q (w 0x342c06a81d70d89 0x2ec024845f0fb2 0x284241842700de 0x21c24240a18e26) (w 0x28c24182e88147 0x2c603f8d230176 0xcfc22181ad03c5 0x2c403c80bb0e26))) (q (q (w 0x335c38840b18036 0x1bc05080b10176 0x17b438c40a18e26 0x2ec0e38c610e26) (w 0x31845ca81368163 0x1bc21380b08173 0x1a6c38840a18142 0x348c058c47f0176)) (q (w 0x356037807f0142 0x173c13585e91211 0x7e45ed84d081c7 0xb5c38840e7894e) (w 0x3146a2870901ce 0xbe41db80e3028a 0x188430283fd07f6 0x2ec04983a70752))))) (q (q (q (q (w 0x1bc03f8d23002e 0x11fc06a809b8136 0x1fc09e801b0142 0x286050848100de) (w 0x1bc00d81cb0229 0x2c2050c0a1021e 0x1bc03f8709014a 0x28423f809b0142)) (q (w 0x284240813d0036 0x6e36f806f00fe 0xe3c68581c90d89 0x1c3c04dc0eb00df) (w 0x662050c7ef0e26 0x2961458a87048a 0x120c38980bf0e21 0x1fbc25b80a106e6))) (q (q (w 0x2c619b84288143 0x15245e58aff17c1 0x2a1c5c686fb0156 0x6c133815b0052) (w 0x1c6468580368053 0x1c4c38686b1006f 0x1c3a05dc0a10e1e 0x100405d406f80de)) (q (w 0x19bc389806f03e2 0x2ac2a440bb873a 0x29446c8b8d0df6 0x29600d826702b6) (w 0x319c1608ad70b79 0x291414b814501a6 0x31638587c502e2 0x1d44738b7b06d1)))) (q (q (q (w 0x1c6412285b50ad2 0x132c0a384dd0462 0x3140d0871709a2 0x76c0f2870b0c16) (w 0x188435c826905f2 0x2d541de8483074e 0xd6203ac01b1426 0x12ac33e861318e6)) (q (w 0x3561d5869718d6 0x76c12289590d75 0x13e406a80c51a9a 0x284c1ce862f096e) (w 0x5dc2da40c58036 0x1a5c3858a8f0ad2 0x62206acb550756 0x21c438f40e38242))) (q (q (w 0x15b430d829f1412 0x1c6407181450302 0x31438b80d50d62 0x29438480750152) (w 0x100420184091426 0xdcc2418b55017e 0x1c4c1ce86af0176 0x28425b801b0e1a)) (q (w 0x2e2c02781a080eb 0xdec0dd8abf028a 0x13e00d815b0b8a 0x17642fb829f0055) (w 0x211c0a6846b0c2e 0x59c05380a90ad2 0x2bc0f28a950742 0x13c38489f90b4e)))))))) (q (q (q (q (q (q (q (w 0x1c4c082840b0e16 0x334425b871d0e1a 0xe7435283a9167a 0xe9c31083ab0c4a) (w 0x2942027c48500ea 0x51c2da81b710ae 0x14c119824502fa 0x18841d586971736)) (q (w 0x12aa029c1e5074e 0xddc33f8d67066a 0xfd4053800d0aae 0x12dc200805307e6) (w 0xeac34b80490c9a 0xd5c03e400d83ca 0xc0417d85750056 0x17cc1fd82d91352))) (q (q (w 0x196c00d8b9b00a6 0x18841d586250092 0x3152015c1e5074e 0x6c5e7805384da) (w 0xa7c0ce407d821e 0x28602a810d0cc2 0x26a40508097179d 0x110c015809f00fa)) (q (w 0x1c2c384800d05b6 0x1c4c082802900de 0x1c3c242804f0e1a 0x2cf4668810f0036) (w 0x3603a839d0cde 0x31fc0d082731715 0x72441381c1169a 0xa6033801b02b6)))) (q (q (q (w 0x31ac54a84d31a8d 0xa438489f90b4e 0x120c3888b3d0e3a 0x1c34082870b0e26) (w 0x23ec04b803c8053 0x209c5438bcb0afe 0xae00d826702b6 0xf624580b11acd)) (q (w 0x112415b82470af5 0xc542688173028e 0x286c00782f905d6 0x1a8432384ab007a) (w 0x31cc2fb85fd0cfa 0x36c25382690152 0x31ac54781e501b2 0x16640158709045a))) (q (q (w 0x1c4c082870b0052 0x19c38883bd0e1a 0x188400683730906 0x1a9432d86670d2e) (w 0x1241d583a70cde 0x2cf466884b7073a 0x35ec5e5400d80ea 0xe045fd400f8036)) (q (w 0x512014c185036e 0x37c11a402b92c2 0x13e1338258807b 0x3e0a2814f001d) (w 0x1d600d8b8b19b5 0x2cc41eb407d923e 0x2bbc11480c1087e 0x28648f801b155a))))) (q (q (q (q (w 0xaca03ecb0900f9 0x9b41f485b509ce 0x6c69c89a9028a 0xc9403e8484814b) (w 0x292057c4c1001a 0x2c2405784850786 0xca057c00d064a 0x138420184090c9a)) (q (w 0x2e5468585ed0092 0x109c63087130e32 0x3405784f9090a 0x2be5c5800e8067) (w 0x2c240198b1900e9 0x40a03ac00d064a 0x93431940b1877a 0x1d0434587690e4a))) (q (q (w 0x25c066809f0162 0x514196847b17fa 0x362c3e884f50056 0x1f4c1bf8891074a) (w 0x255424183730a3a 0x3419280331612 0x335a015c0750036 0xcc24187110fda)) (q (w 0xcc4aa80a50056 0x1c4c00683251612 0x2e2c128800e8057 0x17c2007cb190036) (w 0x3c03ac70d13f2 0xc94019802b0492 0x226c61f40a5801a 0x79430685690b6a)))) (q (q (q (w 0x9241de800f0e12 0x3419280330056 0x7438640b18036 0x26a41a3850b0a46) (w 0xc94019870b0162 0x1c44052801b001a 0x29638980330906 0x2704377802501fd)) (q (w 0x22e415e81d91a56 0xe041bf8141149a 0x63c5778251070e 0xac124800f014a) (w 0xc9400d80330906 0x1940a44025801a 0xf1c04f8717028a 0x196c2e282ff0e3a))) (q (q (w 0x109c38a8c610092 0xae0068025090a 0x99c2db8ba711dd 0x6340a440338036) (w 0xcc20082e9013e 0x2362032c3a90d02 0x6c20083f11296 0x1c545ca8064814b)) (q (w 0x342e2802b028a 0x662015c713037a 0x31bc1308b410b36 0x76c0a386b51552) (w 0x1a0469a814905ca 0x110c051809f0752 0x171438a87ed067e 0x3401584830036)))))) (q (q (q (q (q (w 0x20bc0524065804a 0xeac34b84010066 0x31ba052c3a90d02 0x51c058c4d31682) (w 0x34d40a48b5705ca 0x28c19f809f0886 0x1a040a28065014a 0xac24187150752)) (q (w 0x34012801b0b8a 0x22015c713037a 0x102c38e811b053a 0x2ac05682e9090a) (w 0x6f400d80c1013e 0x236456a800880cb 0x1004205871d1566 0x28c00d80c10156))) (q (q (w 0x83c24180c1013e 0x1c4c0de801b00ca 0xae012800d0056 0x16dc0e4822102f5) (w 0x2acc5e181450b6a 0x6c200840b0e3a 0xc0158007016a 0x2ed42218c7a80cb)) (q (w 0x11c0258065067e 0x121400680490cb6 0x25c0bd85b6808f 0x1c74559814504da) (w 0x1c05a84010816 0x72402f80030056 0x582003c4850036 0x110402281b70386)))) (q (q (q (w 0xcfc5da8443076e 0x72402f80e5000e 0x196c0158003008e 0x1e242800d0092) (w 0x1160b0806d1099 0x3340088015036d 0x9b404b83c10023 0x72402f8045028a)) (q (w 0x1004205871d1566 0x1214015800d0036 0x560128007032a 0x1c22022c1c90089) (w 0x87c24a870d02ae 0x82a023c39d0c5e 0x4400d8423025e 0x17c04b804704da))) (q (q (w 0x70c02281c9028a 0xba45da809f07ee 0x1c540038195002a 0x196c015801b090a) (w 0x1e012800d0092 0x16dc0618545061d 0x10043f68bc30732 0x340348a5b0096)) (q (w 0xac00380030036 0x117c42c89d08023 0x1a452d804b0022 0x12432d802b0006) (w 0xe0038483001a 0x2d543858a8f0e11 0x51413685b50ad2 0x461d586970036))))) (q (q (q (q (w 0x6c20087ed1566 0x1c2200ac0070056 0x1c2c10f84a910be 0xac0084045804a) (w 0x108c0978a088023 0x9b442581390022 0x5140048095008a 0xeac34b839d0c5e)) (q (w 0xfdc19f8715013e 0x28c024865b13a2 0x70c0e480070906 0xc006802b002a) (w 0x2c42a340118036 0x8c1aa836510c2 0x445e88145028e 0x1c5422183850386))) (q (q (w 0xc00a833f08be 0xea434080070906 0x1c4c0de8025001a 0x44401584c08007) (w 0x318a003c4850006 0x102c5aa871d01c6 0x34f2008c01b0802 0xc5c50482270bd6)) (q (w 0xcfc221870d0e12 0x1c24180110146 0x1a5c001802b037a 0x1c4c012800d0756) (w 0x1c3c01b870c8007 0x2943f640078006 0x171400681450e2a 0x1a446374011804a)))) (q (q (q (w 0x51c0138b4b0d6a 0x5240ed821505ca 0xcfc04f84431a6a 0x51412d80110146) (w 0x6c2e283a90d02 0x120c1d586970e2a 0x340128003000e 0x51c41781cc8023)) (q (w 0x99c2db8bcb09a6 0x1c5400d84010fda 0x440a1800d004a 0x12a42b4849c802b) (w 0x1da43c289e5077a 0x1a42011c4431812 0xe542ce87b702ca 0x2d5438c8717088a))) (q (q (w 0x117c1ae83a90d02 0x76c1304027867e 0x99c5a5841d0ad2 0x27c01380230057) (w 0x65c00a80a3067e 0x120c00d87150022 0x340128003000e 0x93c0718b548023)) (q (w 0x1004205871d04ce 0x6c060809f010e 0x9840ed8c56802b 0x20dc24c85690582) (w 0x1c7413386fb11b2 0x120c00d84010816 0x2fc3b040238286 0x9c015871c806f))))))) (q (q (q (q (q (q (w 0x8c051809f006e 0x120c0088015032e 0xc00d800706e6 0x2f2a001c025001a) (w 0x99c11e85b3042a 0xe00187128023 0x15a42da82451a99 0x20bc38e83bd093a)) (q (w 0x10042058b550e1a 0x9438a839d0c5e 0x353200ac00d000e 0x1c343848317044e) (w 0x1c24180150146 0xeac34b839d0c5e 0x1c4c0018025001a 0x17143c98b028007))) (q (q (w 0x2845c582ff0e32 0x2cf4387891f00fa 0xc9400d8715090a 0x922003c003001a) (w 0xc94003800f1612 0x4438e4007801a 0x6c0e4871905c2 0xbfc24a8147167a)) (q (w 0xc38b800d0e2a 0xbfc25d84d30016 0x1c5459e870f0952 0x1c0018717001a) (w 0x102c46c871c801f 0x1c62008c01b0802 0x9142ce80158392 0x27c20e823f0e3a)))) (q (q (q (w 0x76c2b480110d36 0xef45ff84a9093a 0x120c3888715167a 0x1a040038717001e) (w 0xeac1d4864d0d2e 0xc006801b0092 0x33bc00140078e26 0x142c28a82a8801f)) (q (w 0x1c6448b838d0662 0x1a3c192870f001e 0x1c54024864d073a 0x27e42ce400f801a) (w 0x14c61240118e3a 0xd1c60940238036 0x106c4d489d10736 0x27c01140258802))) (q (q (w 0x79454782690ad2 0x5c41284023877a 0x4401280230e16 0x1c440dd81c90e32) (w 0x2cf4007848300ce 0xc9400d871519a2 0xc0038709021e 0xeac34b80490cb6)) (q (w 0x7842ab400f801a 0x135c19a833d0776 0x52c0e48719122e 0x1c2417f84950976) (w 0x12432d864d000e 0xea434083ab0d2e 0x3438a84a9167a 0x46001800f0e2e))))) (q (q (q (q (w 0x1c44635800b0e15 0x12a4008870f0906 0x1c3848715167a 0x1a5c001800f0e2e) (w 0xe389800d0756 0x6c24e85690699 0x56c55f84a7002e 0x11fc40d84810032)) (q (w 0x76c0f740078006 0x6c69a80330017 0xea434083ab0d2e 0x3600b871f08fe) (w 0x51415c800b0f65 0x34045890b0a42 0x4b438f809f0802 0x5c38a8b95017a))) (q (q (w 0x12432d83250902 0x11fc00383ab0d2e 0x644057400b8006 0x6c55583870492) (w 0x1c192800b002e 0x1204607400b8006 0xc1c2d1400d8032 0xef425485510ad2)) (q (w 0x5c00d87510eaa 0xce2007c47f0902 0x1c4438f8717077a 0x1a5c0078011905e) (w 0x5c00387150756 0x1e005800308fe 0x1c2c12b82af1a99 0x70c0de814512ba)))) (q (q (q (w 0x1c7c1ce862f0902 0x1c001870d002e 0x1bc415882de8017 0x30c01c84a50256) (w 0x2a420080310e3a 0x4b4387871f014e 0x1c245ca8711017a 0x400d800b0e1a)) (q (w 0xe743178481002e 0x124333865b0c9a 0x2e003800308fe 0x27e42a8856917a9) (w 0xe1c6a684a7048a 0xef438680170036 0x1c2c001847f0e22 0x1a5c1ce862f12ba))) (q (q (w 0x1c7c003870d0756 0x1e0058003002e 0x12942108a37134d 0x114438a86f10256) (w 0x6842ca80110886 0x1c4438f83bd000e 0x400d800b1a8a 0xc23f8481002e)) (q (w 0x10841d784a4800f 0x2a3c07c870a8017 0xb4253800d0e12 0x6c005871d108e) (w 0xeac34b810f0002 0x120423f8711000e 0x2e00180170e3e 0x145406185df0e39)))))) (q (q (q (q (q (w 0x12944b484430072 0x2c192812d0802 0x43c240800108fe 0xc00b871f000e) (w 0xb4253800c8017 0x5c38f847f0e22 0x1afc01c84a4801b 0x5c000801b0842)) (q (w 0x19f432288a0801f 0x3402084ab13f2 0x3c38e8847005a 0x1c44003810f096e) (w 0x13e400b871f08fe 0x36001800b0e32 0x100425284430405 0x2c0068325025a))) (q (q (w 0x43c24080170002 0x1c441de80490cce 0x2e003800308fe 0x1c7442384d30409) (w 0x12940078401134e 0x165400884430e2a 0x1c3c1de800b0342 0x43c1ce86a50e22)) (q (w 0x120400b8001000e 0x6a001c00308fe 0x6e46c040079a12 0x331c22585928017) (w 0x1c4c38586f1077a 0xc684848516aa 0x71402e400d8036 0xc0068d09001f)))) (q (q (q (w 0x9fc079400d8036 0xaaa006c003001a 0x342438c86f1198e 0x1c7c23f801b038e) (w 0x3438481e5002e 0x211a008c00300fe 0xc00d856917ee 0x2d72011c00d002e)) (q (w 0x281c30681db15fa 0xef401180110e16 0x3423f81330e22 0x8f2001c01b0006) (w 0x6c0ad825b0192 0x3bc5e9400d8006 0x46001801b04da 0x6c24682631609))) (q (q (w 0x2ac32b40238006 0x223c034800903fa 0xc0a28029052a 0x9600d815b001a) (w 0x15da013c63f0af1 0x18a416680f10d46 0x4458240298006 0x2132015c00300f2)) (q (w 0xd9c0938207007e 0x8642d984c3098a 0x3bc13680990836 0xc242802b0992) (w 0x26a41e2402d8036 0x6c0d6847908ee 0x12c42b840318006 0xc0ee81f70a5e))))) (q (q (q (q (w 0xec0788a8a8067 0x72401a85e9022e 0x4c25882cf069e 0x32419d80971716) (w 0x6c0a1889f0202 0x7040128bcf0006 0xc044810f090a 0xa943324037967a)) (q (w 0x16cc0e484f28077 0x1324077826d0846 0xfe00180790036 0x106389800d00e9) (w 0x98c27e87ad0345 0x121400d80250046 0x1d4001871d0e26 0x1c7a011c7130082))) (q (q (w 0x14542b480f1056a 0x4c25882cf022e 0x404064833b1716 0x1c44001801b113e) (w 0x9e0138718804b 0x1c540138025160d 0xc388871d0816 0x27e40b580ce804b)) (q (w 0x1c342428023004a 0x1c74205870b0e22 0x282401d40238e26 0x9e38680258e3e) (w 0x16e40138029179d 0x72438c859d0e2a 0x22459e803713f2 0x1c4c001871d0046)))) (q (q (q (w 0x31b437840238e16 0x1c2c389870d005a 0xc401240278046 0x9c0a28c6d0de2) (w 0x1c3401585b90e32 0x8c03c870b0e26 0x276c38f40258006 0x108c2d984f31a7a)) (q (w 0x1324077826d0802 0x1664388801b0286 0x69a013c00300f2 0x18fc31c87f50802) (w 0x1c7c50483a71afa 0x1664388826703ba 0x1c343898027028a 0xb600180790036))) (q (q (w 0x31b437880330039 0x940138145005a 0x1e438587130e1a 0x202013c0030046) (w 0x9c59e8025007e 0x8e001802300f2 0x1c74378840b03a5 0x6c38987111a12)) (q (w 0x1fda012c02309fe 0x1382013c01b14ca 0x1c4422581c70f5a 0x1e401386f10e26) (w 0x8c27f8025038a 0xa442ec40238006 0x96001856101e2 0x1d4a016c6d108bd))))))))) (q (q (q (q (q (q (q (w 0x143c1b1820d0156 0x6c0ad800d0476 0x178c54b40338006 0xde00182bd01e2) (w 0xcfa01dc1c3160a 0x10637e803f8fda 0x8c001803b0112 0x50401b80408077)) (q (w 0x225436140418046 0xfc33787c10912 0x22401d839d0632 0x2240208bcf0006) (w 0x8143b4403b8006 0x19cc32f879b085a 0x1163f681f50cde 0x1a9439288bb0e5d))) (q (q (w 0x102c3198205049a 0x45c2b480450d6a 0xe0c198835500c6 0x15042a284d3167a) (w 0x1ac0ae84cf0392 0x26242c480d30616 0xaec386816f043a 0x1744065803d006e)) (q (w 0x70c01d80230066 0x70c5828003090a 0x13dc3dd8382806f 0x1ac0ae84cf0fca) (w 0xaec4c485890616 0x11600181d10282 0xafc023cd5d0b11 0x11400181450302)))) (q (q (q (w 0x14e18584388097 0x2743a086d30e49 0x2cf402986230e3a 0xdc022804b179e) (w 0xc24280330076 0xa7c40440338046 0x100452c86fd0942 0x14b426480ef01ba)) (q (w 0xac38680890046 0xae00d80330006 0xc03c81f70945 0x34c14f82e2806f) (w 0x9140d98abd052e 0xc04485b70b62 0x6cc4f740458302 0x18e46a682450b66))) (q (q (w 0x11420081f50cf6 0x1c340448179098a 0x1e40a281811aba 0xdc37e8003090a) (w 0x11601180330056 0x2d467e82930c39 0x12fa025c0030036 0x862029c0030b0e)) (q (w 0xbc02588490b5a 0x60402980b50272 0x6c0018079028a 0x11450a81bb0046) (w 0xac0a281811aba 0x6c011804f090a 0xae001803300f2 0x14b401e8a590991))))) (q (q (q (q (w 0x1212017c0030036 0x51415f8181008e 0x1e4011802b005e 0xcca015c0030066) (w 0x23c00980ed1856 0x12c45968a45022e 0x5040a185d10196 0x140a009c0030036)) (q (w 0xbe0c08003034a 0x2b4c0d28ba501d9 0x4c0a2802f0666 0xce001864a8027) (w 0x1e401180130909 0x4e01580030076 0x174406582bb1ac1 0x330c0b6403b8006))) (q (q (w 0xcaa01ecbb1067e 0x11e42ed80fd01f6 0x7c01e82bf0036 0x9e4205800914ba) (w 0xa140de85910e3a 0x6ec68c82bf174a 0x604242802f0352 0xac009803b028a)) (q (w 0x35fa00fc0030046 0x29744808245050a 0x6cc24281bd174a 0x5140c082bf052e) (w 0x8c01580130076 0x5a2017c01f0006 0x7c01b802f0086 0xec0a281bd050a)))) (q (q (q (w 0xc011802b0026 0x1ac3f181aa803f 0xaa2017c4b117e6 0x19641cb85670316) (w 0x5b4111866f0d1e 0xde6538569073a 0xdc06b81230ec9 0x7040e188bd051e)) (q (w 0x153c142800900d6 0x10c03c81630076 0x7c0198333005e 0x8c0158013090a) (w 0x188c25940378006 0xbc01b800503fe 0x7c03c80330666 0x4c01d8003090a))) (q (q (w 0x1638980230056 0xc31880ef0081 0x4e00284ff0046 0x4c0a28079007d) (w 0x1bf427f80030372 0x4e0118005011a 0x7e00d88cd004d 0x1400f80130e25)) (q (w 0x7241b540058046 0x15c48f82770012 0x4e002800302de 0xc38680890ac5) (w 0x172011c695003f 0x9e002801b0392 0x8a00fc29f003d 0x4c013801f0aee)))))) (q (q (q (q (q (w 0x34002805d0006 0x134c0da401f8036 0x145429b82c28047 0x100421185b30046) (w 0x1324077801104da 0x22400d8483003e 0x7e00280030e1a 0x1400d808100b9)) (q (w 0x1c24369871c8047 0x9e001870d0112 0x1740e0801f0045 0x16200fc0050036) (w 0x10c4083810b0786 0x4c2b0891f087a 0x14001816f00ae 0x4e00d80970286))) (q (q (w 0xc011c46b0c51 0xbe15285628057 0x3459e870b0e1a 0x1400f802b0e3e) (w 0x365438c402b8392 0x1c7c019c70f0e2e 0x120c009802b0052 0x17a2009c01f000a)) (q (w 0x154330810d087a 0x1194094802d024e 0x100421189a90052 0x4c04c84c90022) (w 0x7c04b80050906 0x4638980030036 0x10fc21983ed0b2d 0x15cc4028ad10a1a)))) (q (q (q (w 0x5bc5818185079a 0x1424181450006 0x14235827a8027 0xae017870a8053) (w 0x1cfc365838f0745 0x6f4019402b8056 0x120c0a280290e3e 0x7c0088013000a)) (q (w 0x120c13a40138e26 0xa600280030252 0x1c7c04181290421 0x51400f80030062) (w 0x1c4c00280130022 0x4e23585d48023 0x1c7c156895d0e69 0x2e8417885330026))) (q (q (w 0x195436881b30872 0x23240e18b8f171a 0x120c001828b04c6 0x6c0a8813f000a) (w 0x70459e84c10382 0x1c4a009c011003e 0x284c0e18401005a 0x440e08b3d0026)) (q (w 0x4600284830036 0xa7c197861f05bd 0x176417b807300e2 0x10f42188523009a) (w 0x1dc0308191076e 0x184408b831106a2 0x3c43de8009013e 0x96c44f81010192))))) (q (q (q (q (w 0x14241801b0006 0x1c340e484f10102 0x6c001805d0112 0xb2a009c011000a) (w 0xc009846b0c52 0x102c61c4013800a 0x2cf438e87150e32 0x7e0e181c10e26)) (q (w 0x422009c0110026 0xb600180130112 0xc38e840b0171 0x440028483084e) (w 0x4c389871f167a 0x3841a880348027 0x6c12d8b8b0f7a 0x4c0e48081000a))) (q (q (w 0x4e008801f005a 0x11ac31489cd19b5 0x7e002800300be 0x1c244fc840b0435) (w 0x2cf4009870d0e3a 0x7c368805f08d6 0x7e38980050906 0x9a016cc350009)) (q (w 0x51401187130026 0x8e01680050006 0x7e01181c1003d 0x2cf438f84830055) (w 0x4e00f8013000a 0x1c5420589070029 0x120c009871d0e1e 0x1400f871f0022)))) (q (q (q (w 0x148c29b40138e26 0x6c2a184231352 0x2f5c279401f8006 0x108c4d481910b66) (w 0x5041e78b8b01de 0x6c13380050006 0x2cf41084023979e 0x99c00f871f0046)) (q (w 0x1400980110036 0xb45e1801e8047 0x1ea00fc0050036 0x2cf40e48d0b0166) (w 0x193432d87d9026e 0x2e5463080490232 0x109c001801b0e2a 0x8c00f871f0906))) (q (q (w 0x1c4c00280110026 0x102c01080148027 0x1c7459e80030962 0x12432d87150e1e) (w 0x120c009839d0d4a 0x102c04d8011000a 0x109c389871d18c2 0x208200ac0050906)) (q (w 0x21402d83310306 0xe3c22f8bc706ee 0x193402f86c501c2 0x31840048049179e) (w 0x120c2138715172a 0x4c25885850a96 0x1ef400280030022 0x1c4c00d801504ce))))))) (q (q (q (q (q (q (w 0x172405c871e803f 0x6c08c8bb5076e 0x196c25884270006 0x120c009801f0092) (w 0x1c4c00a8011000a 0xc2a58bce803f 0x7dc01285728047 0x4a438940258006)) (q (w 0x7c59e8023004a 0x4400984b1002a 0x3a40cf40118006 0xa7455b80090156) (w 0x120c00d800303f6 0x4403a8009800a 0x61c35840138e26 0x56002800303a2))) (q (q (w 0x5140de81bb0051 0x10242648a13026a 0x1c34037845f0802 0x2400284830036) (w 0x440098003002a 0x3dc36240158e26 0x46422f8137071e 0xc00d8b9518c2)) (q (w 0x540028483084e 0x1c4c00980110012 0x2426c80108013 0x14007801a8013) (w 0x714004400f8012 0x44349856a8023 0x120c003800f011a 0x3e3898009000a)))) (q (q (q (w 0x71402f827f01a1 0x240028007001e 0x72002c00909fe 0x1c2c002870d002e) (w 0x6c257856e800f 0x1400b847f0006 0x168468486f08013 0x3e388870b0e3e)) (q (w 0x11fc001801b000e 0x1442003c005002e 0x2af40d8809104c6 0x6c00c81fb0fc6) (w 0x1423f8093002e 0x98c64340118006 0x7a425881930362 0x6c00c82a303f6))) (q (q (w 0x4e002847f0006 0x1400d81bf0015 0x4600880128017 0x1302009c03b160d) (w 0xc00382550022 0xc4c01c4015800a 0x421084a500a2 0x203c00d82550256)) (q (w 0x16e41dc8d7d0d12 0x1c240870f0006 0x11fc38880170e3e 0x33aa00cc015000a) (w 0x110c3f080d317f6 0x319c2c881451a32 0x542108079094a 0x95409580010076))))) (q (q (q (q (w 0x1c6be880f0036 0x11fc24080030e22 0x1c0058019000a 0x428f84f4800f) (w 0x6c002841f116a 0x11bc2cb8290802b 0x6600280170006 0x6425283e50431)) (q (w 0xc00480c90033 0x1400b800108fe 0x62004c007021e 0x423f80030ba2) (w 0x1c0878005002e 0x144c00689f88033 0x5c1d38639160e 0x5fc2f2400d800a))) (q (q (w 0x316457a898d1a96 0x24c2dc800d0e32 0x1c743878711096e 0xe9c31c8d7d0d12) (w 0xa9423f84810006 0x1c3400b871f0e16 0x9042a3400d800a 0x110c31a851512d2)) (q (w 0x43c0008015094a 0xea4340870d0e3e 0x1c54385847f002e 0x1204003800d172a) (w 0x27e42894015800a 0x95400a84b10012 0x5c00183a70c72 0x190a004c005001a)))) (q (q (q (w 0x494202840f0c1e 0x129c4cb8cb50042 0x2438c80c709aa 0x6c05b800d0e2a) (w 0x95407a8007090e 0x1c74386871f0e1e 0x1a9434780490cb6 0xc1d48681073a)) (q (w 0x2600280170902 0x129426984010b05 0x14d428a80390a8e 0x16e43608c5909f6) (w 0x1c08780010126 0x11fc00b87110006 0x3600284810e1e 0x129c0068013018d))) (q (q (w 0x24008801913f2 0x35f41d486890d02 0x120400182550e3a 0x2bd431a4009800a) (w 0xc23f8093115a 0x110c38680170e3e 0x6c0048421094a 0x1c08780050002)) (q (w 0x4612085b0801b 0x1a0417685690792 0x2e546be83a90fea 0x1204152800d0e2a) (w 0x1c3400b871f08fe 0x1084252846f0886 0x43c000801b0012 0x140018255000e)))))) (q (q (q (w 0x16e41dc8050801b 0xc4c38f870f0e22 0x2421084a50072 0x1c08780010036) (w 0x1c2c6be8689101e 0xc23f8017001a 0x2a72009c0050902 0x1e434e81450352)) (q (w 0x129401c800308fe 0x400d80090842 0x560028007021e 0x5144c981750021) (w 0x1e468c87e108e6 0x2421084a50d3a 0x1a0408780010036 0x954006870b0752))) (q (q (w 0x1c5423f80170006 0x12040038013172a 0xa42006c015000a 0x34258871703e6) (w 0x110c00980150e32 0x1c7c0048421094a 0x5c00080030036 0x6003810f000a)) (q (w 0x11fc001800f0035 0x2c0008005002e 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1282 u81 81),Z2223,Z3333⟩,⟨(R u65 Z437 65),Z1453,(R u127 (R u111 Z2416 111) 127),Z3787⟩,⟨Z710,(R u43 Z1764 43),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R u87 Z1051 87),(R u111 Z1999 111),Z2995,Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1334 82),Z2268,Z3579⟩,⟨(R u43 Z516 43),Z1501,(R u111 Z2470 111),Z3848⟩,⟨Z796,(R u98 Z1829 98),Z2783,Z4035⟩,⟨(R u82 Z1108 82),Z2045,(R Z3092 u59 59),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R Z2327 u125 125),Z3639⟩,⟨Z592,Z1535,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u82 Z907 82),(R Z1875 u33 33),(R u88 Z2898 88),Z4069⟩,⟨(R u88 (R u87 Z1214 87) 88),(R u43 Z2080 43),Z3196,(R u88 (R u87 Z1214 87) 88)⟩⟩,⟨⟨(R u87 Z329 87),Z1427,Z2358,Z3735⟩,⟨Z651,(R (R Z1631 u24 24) u31 31),Z2680,Z3923⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z4127⟩,⟨Z1242,(R u98 Z2152 98),(R u63 Z3266 63),Z1242⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1297 18),(R u43 Z2228 43),Z3341⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2446,Z3803⟩,⟨Z721,Z1782,Z2745,(R (R Z3964 u15 15) u79 79)⟩,⟨Z1058,Z2016,Z3003,Z4162⟩⟩,⟨⟨Z184,Z1349,(R (R Z2297 u47 47) u61 61),Z3595⟩,⟨(R u43 Z532 43),Z1507,Z2499,Z3861⟩,⟨Z815,(R u98 Z1839 98),Z2793,Z4045⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2052,Z3111,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R u65 Z238 65),Z1399,Z2332,Z3661⟩,⟨Z613,Z1541,Z2636,Z3902⟩,⟨Z926,Z1882,Z2912,Z4075⟩,⟨(R u88 (R u87 Z1218 87) 88),Z2109,(R Z3200 u61 61),(R u88 (R u87 Z1218 87) 88)⟩⟩,⟨⟨(R u87 Z342 87),Z1432,Z2364,Z3741⟩,⟨Z663,(R (R Z1655 u95 95) u128 128),Z2691,Z3936⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2965,Z4131⟩,⟨Z1254,(R u98 Z2160 98),(R u63 Z3270 63),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),(R u43 Z2232 43),Z3488⟩,⟨(R u65 Z452 65),Z1479,(R Z2458 u47 47),Z3829⟩,⟨Z788,(R (R Z1798 u97 97) u107 107),(R Z2751 u125 125),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u87 Z1065 87),Z2021,(R Z3013 u114 114),Z4167⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u31 31) u59 59),(R u111 Z2303 111),Z3615⟩,⟨(R (R Z561 u79 79) u107 107),Z1516,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3874⟩,⟨Z821,Z1852,(R Z2800 u114 114),Z4050⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2059,(R (R Z3118 u123 123) u128 128),(R u88 (R u87 Z1156 87) 88)⟩⟩,⟨⟨Z281,Z1406,Z2339,Z3706⟩,⟨Z617,Z1547,(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨(R u87 Z950 87),Z1898,(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨(R u88 Z1225 88),Z2117,Z3222,(R u88 Z1225 88)⟩⟩,⟨⟨(R u88 Z391 88),Z1438,Z2369,Z3759⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),(R Z2695 u114 114),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2971,Z4137⟩,⟨Z1265,(R u43 Z2172 43),(R u63 Z3274 63),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),Z2262,Z3553⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R u111 Z2463 111),Z3837⟩,⟨Z792,(R u34 Z1811 34),Z2767,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2040,Z3071,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1381,Z2311,Z3619⟩,⟨Z571,Z1530,Z2604,Z3882⟩,⟨(R Z827 u79 79),Z1866,(R Z2880 u55 55),Z4061⟩,⟨(R u88 (R u87 Z1210 87) 88),(R u43 Z2065 43),(R Z3123 u128 128),(R u88 (R u87 Z1210 87) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1421,Z2345,Z3721⟩,⟨Z637,Z1618,Z2664,Z3915⟩,⟨(R u87 Z960 87),(R u34 Z1906 34),Z2947,Z4111⟩,⟨(R u88 Z1234 88),(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128),(R u88 Z1234 88)⟩⟩,⟨⟨Z406,Z1442,Z2375,Z3763⟩,⟨Z691,Z1746,Z2700,Z3949⟩,⟨(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),(R Z2990 u50 50),Z4153⟩,⟨Z1273,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3321,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1285 u81 81),(R u43 Z2224 43),Z3335⟩,⟨(R u65 Z440 65),Z1455,(R u127 (R u111 Z2422 111) 127),Z3789⟩,⟨Z718,(R Z1769 u33 33),Z2732,Z3958⟩,⟨(R u87 Z1052 87),(R Z2007 u119 119),Z2997,Z4159⟩⟩,⟨⟨(R u65 Z130 65),Z1337,Z2269,Z3589⟩,⟨(R u43 Z521 43),Z1503,Z2474,Z3854⟩,⟨Z797,(R u98 Z1836 98),Z2787,Z4038⟩,⟨(R u82 Z1109 82),Z2046,(R Z3093 u59 59),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),Z2329,Z3641⟩,⟨Z595,Z1536,Z2623,Z3896⟩,⟨(R u82 Z910 82),(R Z1877 u33 33),(R u88 Z2901 88),Z4070⟩,⟨(R u88 (R u87 Z1215 87) 88),(R Z2089 u33 33),Z3197,(R u88 (R u87 Z1215 87) 88)⟩⟩,⟨⟨Z330,Z1428,Z2361,Z3737⟩,⟨Z652,(R u88 Z1643 88),Z2681,Z3925⟩,⟨Z970,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z4128⟩,⟨Z1247,(R u98 Z2154 98),(R u63 Z3267 63),Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),(R u43 Z2229 43),Z3399⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2448,Z3806⟩,⟨Z722,Z1791,(R (R Z2747 u119 119) u125 125),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1059,Z2017,Z3004,Z4163⟩⟩,⟨⟨Z185,Z1355,(R (R Z2299 u47 47) u61 61),Z3596⟩,⟨Z541,Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3866⟩,⟨Z816,(R u98 Z1840 98),Z2794,Z4046⟩,⟨(R u82 Z1119 82),Z2054,Z3112,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1400,Z2333,Z3684⟩,⟨Z614,Z1542,(R (R Z2641 u119 119) u123 123),Z3903⟩,⟨Z937,Z1886,Z2921,Z4076⟩,⟨(R u88 Z1222 88),(R (R Z2112 u97 97) u107 107),(R Z3201 u61 61),(R u88 Z1222 88)⟩⟩,⟨⟨(R u87 Z345 87),Z1433,Z2365,Z3742⟩,⟨Z664,(R u34 Z1720 34),Z2692,Z3937⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1943 98),Z2966,Z4132⟩,⟨(R Z1259 u17 17),(R u98 Z2161 98),(R u63 Z3271 63),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1322 82),(R u43 Z2233 43),Z3495⟩,⟨Z486,Z1490,(R Z2459 u47 47),Z3830⟩,⟨Z789,Z1799,(R (R Z2752 u119 119) u125 125),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1069,Z2025,(R Z3015 u114 114),Z1069⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1367 u31 31) u59 59),(R u111 Z2304 111),Z3616⟩,⟨(R (R Z563 u79 79) u107 107),Z1527,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3875⟩,⟨Z822,Z1854,(R Z2802 u114 114),Z4053⟩,⟨(R u88 (R u87 Z1158 87) 88),Z2060,(R (R Z3119 u123 123) u128 128),(R u88 (R u87 Z1158 87) 88)⟩⟩,⟨⟨Z287,Z1411,Z2341,Z3716⟩,⟨Z618,Z1548,Z2647,Z3912⟩,⟨Z951,(R Z1900 u97 97),(R (R Z2934 u59 59) u61 61),Z4105⟩,⟨(R u88 Z1226 88),(R u34 Z2122 34),Z3223,(R u88 Z1226 88)⟩⟩,⟨⟨(R u88 Z395 88),Z1439,Z2370,Z3760⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),(R Z2696 u114 114),Z3944⟩,⟨(R u88 (R u82 Z1007 82) 88),Z1958,Z2977,Z4138⟩,⟨Z1267,(R u43 Z2174 43),Z3317,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),Z2265,Z3574⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),(R u111 Z2465 111),Z3840⟩,⟨Z793,(R u98 Z1826 98),Z2768,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u18 Z1094 18),Z2041,Z3086,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1388 u95 95),(R u111 Z2313 111),Z3620⟩,⟨Z572,Z1532,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R Z828 u79 79),Z1867,(R (R Z2881 u24 24) u55 55),Z4062⟩,⟨(R u88 (R u87 Z1211 87) 88),(R u43 Z2067 43),Z3177,(R u88 (R u87 Z1211 87) 88)⟩⟩,⟨⟨Z300,Z1423,Z2355,Z3722⟩,⟨Z638,(R (R Z1628 u24 24) u31 31),Z2665,Z3916⟩,⟨(R u87 Z961 87),(R u34 Z1910 34),Z2948,Z4112⟩,⟨Z1235,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128),Z1235⟩⟩,⟨⟨(R u1 Z421 1),Z1444,Z2377,Z3764⟩,⟨Z701,(R u43 Z1751 43),(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),(R Z2991 u50 50),Z4154⟩,⟨Z1274,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3325,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u81 81),(R u43 Z2226 43),Z3337⟩,⟨(R u65 Z441 65),Z1464,(R u111 (R (R Z2430 u79 79) u107 107) 111),Z3791⟩,⟨Z719,Z1778,Z2733,Z3959⟩,⟨(R u87 Z1053 87),Z2011,Z2998,Z4160⟩⟩,⟨⟨Z172,Z1341,(R Z2271 u107 107),Z3591⟩,⟨(R u43 Z522 43),Z1504,(R Z2487 u128 128),Z3858⟩,⟨(R Z799 u15 15),(R u98 Z1837 98),Z2788,Z4040⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2047,(R Z3094 u59 59),(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2330,Z3642⟩,⟨Z598,Z1538,Z2624,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R u88 Z2904 88),Z4073⟩,⟨(R u88 (R u87 Z1216 87) 88),Z2096,(R Z3198 u61 61),(R u88 (R u87 Z1216 87) 88)⟩⟩,⟨⟨(R u87 Z332 87),Z1429,Z2362,Z3738⟩,⟨Z653,(R u88 Z1646 88),Z2682,Z3930⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R Z2962 u123 123),Z4129⟩,⟨Z1248,(R u98 Z2157 98),(R u63 Z3268 63),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),(R u43 Z2230 43),Z3445⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),Z2450,Z3823⟩,⟨Z723,(R (R Z1794 u97 97) u107 107),(R (R Z2748 u119 119) u125 125),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u87 Z1063 87),Z2019,Z3007,Z4164⟩⟩,⟨⟨Z187,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨Z546,Z1513,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3868⟩,⟨Z818,(R u98 Z1841 98),Z2795,Z4048⟩,⟨(R u82 Z1120 82),Z2055,Z3113,(R u82 Z1120 82)⟩⟩,⟨⟨Z244,Z1401,Z2335,Z3686⟩,⟨Z615,Z1545,(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R (R Z940 u17 17) u23 23),Z1888,Z2922,Z4077⟩,⟨(R u88 Z1223 88),(R (R Z2114 u97 97) u107 107),Z3220,(R u88 Z1223 88)⟩⟩,⟨⟨(R Z348 u79 79),Z1436,Z2367,Z3756⟩,⟨(R Z666 u79 79),(R u34 Z1723 34),Z2693,Z3938⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2968,Z4135⟩,⟨Z1262,(R u98 Z2163 98),(R u63 Z3272 63),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),Z2242,Z3496⟩,⟨Z488,(R Z1494 u95 95),(R Z2460 u47 47),Z3831⟩,⟨Z790,(R u34 Z1800 34),Z2753,(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2028,(R Z3016 u114 114),(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1369,(R u111 Z2306 111),Z3617⟩,⟨(R (R Z564 u79 79) u107 107),Z1528,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3880⟩,⟨Z823,Z1855,(R Z2804 u114 114),Z4056⟩,⟨(R u88 (R u87 Z1161 87) 88),Z2063,(R (R Z3120 u123 123) u128 128),(R u88 (R u87 Z1161 87) 88)⟩⟩,⟨⟨Z288,Z1412,Z2343,Z3718⟩,⟨Z624,Z1551,Z2652,Z3913⟩,⟨Z952,(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61),Z4109⟩,⟨(R u88 Z1227 88),(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128),(R u88 Z1227 88)⟩⟩,⟨⟨(R u88 Z399 88),Z1440,Z2371,Z3761⟩,⟨Z671,(R u98 Z1739 98),(R Z2697 u114 114),Z3945⟩,⟨(R u88 (R u82 Z1008 82) 88),Z1959,Z2978,Z4139⟩,⟨Z1268,(R u43 Z2179 43),Z3318,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1331 82),Z2266,Z3575⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R u111 Z2466 111),Z3841⟩,⟨Z794,(R u98 Z1827 98),Z2781,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2043,Z3087,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),(R u111 Z2315 111),Z3632⟩,⟨Z575,Z1533,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1868,(R (R Z2883 u24 24) u55 55),Z4064⟩,⟨(R u88 (R u87 Z1212 87) 88),(R u43 Z2076 43),Z3194,(R u88 (R u87 Z1212 87) 88)⟩⟩,⟨⟨Z304,Z1424,Z2356,Z3724⟩,⟨(R Z639 u15 15),(R Z1629 u31 31),Z2678,Z3917⟩,⟨(R u87 Z962 87),(R u34 Z1916 34),Z2958,Z4113⟩,⟨Z1236,(R u98 Z2148 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1236⟩⟩,⟨⟨(R u1 Z424 1),Z1446,Z2380,Z3773⟩,⟨Z704,(R u43 Z1754 43),(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),Z2992,Z4155⟩,⟨Z1277,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3327,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1288,(R u43 Z2227 43),Z3339⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2435,Z3801⟩,⟨Z720,Z1779,Z2736,Z3960⟩,⟨Z1057,Z2014,Z3001,Z4161⟩⟩,⟨⟨Z176,Z1344,Z2276,Z3593⟩,⟨(R u43 Z528 43),Z1506,Z2488,Z3860⟩,⟨Z814,(R u98 Z1838 98),Z2789,Z4041⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2051,(R Z3096 u59 59),(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R u65 Z237 65),Z1395,Z2331,Z3644⟩,⟨Z612,Z1539,Z2630,Z3901⟩,⟨Z917,Z1881,(R (R Z2906 u119 119) u128 128),Z4074⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2100,(R Z3199 u61 61),(R u88 (R u87 Z1217 87) 88)⟩⟩,⟨⟨(R u87 Z336 87),Z1430,Z2363,Z3739⟩,⟨Z654,(R u88 Z1649 88),Z2690,Z3931⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4130⟩,⟨Z1251,(R u98 Z2158 98),(R u63 Z3269 63),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1316 82),(R u43 Z2231 43),Z3475⟩,⟨(R u65 Z450 65),Z1478,(R Z2456 u47 47),Z3826⟩,⟨Z777,(R (R Z1796 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u87 Z1064 87),Z2020,Z3010,Z4166⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨(R (R Z560 u79 79) u107 107),Z1515,Z2525,Z3873⟩,⟨Z819,Z1850,Z2799,Z4049⟩,⟨(R u82 Z1121 82),Z2057,Z3117,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,Z1404,Z2337,Z3697⟩,⟨Z616,Z1546,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R u87 Z948 87),Z1894,Z2932,Z4078⟩,⟨(R u88 Z1224 88),(R (R Z2116 u97 97) u107 107),Z3221,(R u88 Z1224 88)⟩⟩,⟨⟨(R Z377 u24 24),Z1437,Z2368,Z3758⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2694 u114 114),Z3939⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2969,Z4136⟩,⟨Z1264,Z2166,(R u63 Z3273 63),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),Z2261,Z3500⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),(R u111 Z2462 111),Z3835⟩,⟨Z791,(R u34 Z1801 34),Z2755,(R (R Z3976 u15 15) u79 79)⟩,⟨Z1076,Z2031,(R Z3017 u114 114),Z1076⟩⟩,⟨⟨(R u1 Z212 1),Z1370,Z2309,Z3618⟩,⟨Z565,Z1529,Z2594,Z3881⟩,⟨(R Z825 u79 79),Z1860,(R Z2805 u114 114),Z4060⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2064,(R (R Z3122 u123 123) u128 128),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z293,Z1413,Z2344,Z3719⟩,⟨Z628,Z1606,Z2653,Z3914⟩,⟨Z953,Z1905,(R (R Z2938 u59 59) u61 61),Z4110⟩,⟨(R u88 Z1228 88),(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128),(R u88 Z1228 88)⟩⟩,⟨⟨Z401,Z1441,Z2374,Z3762⟩,⟨Z680,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3946⟩,⟨(R u88 (R u82 Z1009 82) 88),(R (R Z1979 u47 47) u55 55),(R Z2989 u50 50),Z4140⟩,⟨Z1271,(R u43 Z2185 43),Z3319,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1332 82),Z2267,Z3578⟩,⟨Z512,Z1500,(R u111 Z2468 111),Z3847⟩,⟨Z795,(R u98 Z1828 98),Z2782,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2044,Z3091,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),(R u111 Z2317 111),Z3637⟩,⟨Z584,Z1534,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u82 Z906 82),Z1872,(R (R Z2884 u24 24) u55 55),Z4067⟩,⟨(R u88 (R u87 Z1213 87) 88),(R u43 Z2077 43),Z3195,(R u88 (R u87 Z1213 87) 88)⟩⟩,⟨⟨Z307,Z1425,Z2357,Z3733⟩,⟨Z650,(R (R Z1630 u24 24) u31 31),Z2679,(R (R Z3919 u15 15) u79 79)⟩,⟨Z963,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z4124⟩,⟨Z1239,(R u98 Z2151 98),(R u63 Z3265 63),Z1239⟩⟩,⟨⟨(R u65 Z434 65),Z1447,(R u127 (R u111 Z2411 111) 127),Z3774⟩,⟨Z706,(R u43 Z1763 43),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨Z1032,(R u111 Z1986 111),Z2994,Z4157⟩,⟨Z1280,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3328,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
