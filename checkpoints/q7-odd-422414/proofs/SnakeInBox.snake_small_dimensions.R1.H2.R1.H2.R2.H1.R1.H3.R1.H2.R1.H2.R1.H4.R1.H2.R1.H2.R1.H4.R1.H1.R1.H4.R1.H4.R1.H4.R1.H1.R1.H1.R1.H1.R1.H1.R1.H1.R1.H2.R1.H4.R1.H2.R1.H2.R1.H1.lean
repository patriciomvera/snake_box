import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 15638077641) (lf 136904835915977)) (node (node (lf 1140973579) (lf 15435874405) (lf 1140973579) (lf 1140973579)) (lf 96768768688294) (lf 1080987069898653896) (lf 7852679253)) (node (lf 47832447000599) (lf 1499191) (lf 66526426882133) (lf 3244331)) (node (lf 121506572181645) (lf 4094124061) (lf 123709890928797) (lf 95667712540696))) (node (node (node (lf 2617434119) (lf 13087752250) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 1679437) (lf 1941613)) (node (lf 95667109314694) (lf 97318524526737) (lf 118211795902611) (lf 66528238960728)) (node (lf 963870386017198226) (lf 828762948696850582) (lf 136903762043093) (lf 3293509)) (node (lf 123705863905425) (lf 491576) (lf 123709823844560) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 1876035) (lf 110511187435657) (lf 110511187435657)) (lf 783720904639398026) (lf 15906480269) (lf 62129655578672)) (node (lf 1812127763) (lf 92484965266054652776169490) (lf 7852499029) (lf 16242131130)) (node (lf 7969822186296669536392) (lf 94300641405253634983526424) (lf 8265118743802991411352) (lf 3178857)) (node (lf 10773348927599370633250) (lf 1679555) (lf 1876195) (lf 12214255651))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 5436416017) (lf 63228563054643)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 48384350765126) (lf 3350935)) (node (lf 120407060603027) (lf 33539064422427) (lf 6510321755) (lf 100065222246416)) (node (lf 56628540203047) (lf 127008023044231) (lf 127558852591782) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 2751782921) (lf 15638012041) (lf 132506789159081)) (node (node (lf 139279) (lf 16241279077) (lf 139279) (lf 139279)) (lf 96218677297294) (lf 50033618231379) (lf 112434528969722038816768052)) (node (lf 5838659591) (lf 30239992635415) (lf 66526426882121) (lf 3211569)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 1008927827197264028) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 12483076154) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 7315529805) (lf 892973)) (node (lf 114908697059469) (lf 132503030849681) (lf 133605092909203) (lf 136905641238745)) (node (lf 396347555212083220) (lf 3825655861) (lf 123709622509721) (lf 3342663)) (node (lf 123156108083344) (lf 581699) (lf 123709555343520) (lf 13087506460))) (node (node (node (lf 1138699) (lf 15436636262) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 5436399631) (lf 132507057856689)) (node (lf 5570256915) (lf 100617462112403) (lf 16443416787) (lf 7785513052)) (node (lf 1946378259) (lf 136901614297257) (lf 51133398278219) (lf 3342697)) (node (lf 1417385) (lf 1876169) (lf 1892455) (lf 1597475))) (node (node (node (lf 13624500363) (lf 14630559834) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 62128917192781) (lf 63228495937586)) (node (lf 99516339626131) (lf 7852236853) (lf 119311441748167) (lf 3326235)) (node (lf 120409073868947) (lf 32989308665882) (lf 6241869853) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 62129454243913) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 630859) (lf 7315677259)) (node (node (lf 3154239499) (lf 131956831289446) (lf 3154239499) (lf 3154239499)) (lf 3288719377) (lf 50033618214931) (lf 1117027414004498644)) (node (lf 118207768879251) (lf 30239925518358) (lf 53332287332377) (lf 3309875)) (node (lf 1812127759) (lf 499757) (lf 53332488683600) (lf 10201374744))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 3154468875) (lf 14832738507) (lf 131957302001836)) (node (lf 6493974569610265067656) (lf 1466419) (lf 8929206032956583854226) (lf 136905574121656)) (node (lf 101715094462601) (lf 8120639543) (lf 136904298930389) (lf 3342675)) (node (lf 417827) (lf 1630403) (lf 106994141352965631956762658) (lf 10469810204))) (node (node (node (lf 5033287691) (lf 16241942642) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 5369282574) (lf 1085497268139327664)) (node (lf 12013707411) (lf 133603213631667) (lf 14564368533) (lf 3162371)) (node (lf 50031738724379) (lf 833265998702641304) (lf 50583642456090) (lf 3252619)) (node (lf 1876141) (lf 1630279) (lf 57181517430822) (lf 14362632278))) (node (node (node (lf 112711552835723) (lf 133055537627226) (lf 112711552835723) (lf 112711552835723)) (lf 25841409253391) (lf 62128917192721) (lf 134706483585203)) (node (lf 954848893111279762) (lf 16443154611) (lf 118761685926086) (lf 3260709)) (node (lf 981886983818403978) (lf 12685107371) (lf 53332555702301) (lf 15369109520)) (node (lf 100616656707719) (lf 7047094345) (lf 66528037642313) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 131953610063926) (lf 1006706695) (lf 1006706695)) (lf 11342766217) (lf 6107521035) (lf 7248560202)) (node (node (lf 385039) (lf 136355548954736) (lf 385039) (lf 385039)) (lf 3288670225) (lf 102158438002440724053245970) (lf 66528306077785)) (node (lf 118209782145171) (lf 100617327796375) (lf 66526963769369) (lf 3178821)) (node (lf 1745010702) (lf 103916332548268) (lf 123709890961617) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 15906513101) (lf 62129722695729)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 6241820755) (lf 1121530463204868280)) (node (lf 119309428072601) (lf 8120639541) (lf 123709622395033) (lf 3318163)) (node (lf 1466531) (lf 630857) (lf 827491) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 7583965261) (lf 1990771)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 48934106587207) (lf 3260675)) (node (lf 6107127819) (lf 1116994424494424216) (lf 990912328639266970) (lf 85771570872336)) (node (lf 30239724216359) (lf 5839052807) (lf 127008828350631) (lf 15033720928))) (node (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 25841342136334) (lf 132506252353737) (lf 2007157)) (node (lf 1677910035) (lf 12685058197) (lf 118761685827734) (lf 3211559)) (node (lf 414364153013288980) (lf 846779546229620890) (lf 123709890977997) (lf 136349106503696)) (node (lf 127005338427527) (lf 14564270279) (lf 108807751488355205353373736) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 14027399305) (lf 136904835915945)) (node (node (lf 1140973575) (lf 15436914790) (lf 1140973575) (lf 1140973575)) (lf 792729753094504590) (lf 1008921229187940496) (lf 7852679221)) (node (lf 3691175955) (lf 31339772796967) (lf 53332287348809) (lf 3309867)) (node (lf 121508719730837) (lf 499771) (lf 123709890863261) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 5436448843) (lf 925805)) (node (lf 1187857) (lf 132503030849709) (lf 120410819158163) (lf 66528238960696)) (node (lf 963870386017198214) (lf 101167352037526) (lf 119311441764505) (lf 3342661)) (node (lf 88521156264080) (lf 491568) (lf 1013430876934635680) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 1597541) (lf 110512261177481) (lf 110512261177481)) (lf 837764100167843978) (lf 8707854109071898132620) (lf 62129655382064)) (node (lf 3422740499) (lf 92487031301390908245950482) (lf 7852433429) (lf 7852630109)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 9150562459341049888920) (lf 3211625)) (node (lf 1384611) (lf 1745091) (lf 1908965) (lf 12215148598))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 7584096337) (lf 63779392733266)) (node (lf 86321931657363) (lf 4094107701) (lf 48384350765078) (lf 3211543)) (node (lf 102814874558603) (lf 32439015923739) (lf 53332555816989) (lf 102264245534736)) (node (lf 56628003266567) (lf 963880284776317062) (lf 127008761233574) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 8560262142083443769480) (lf 8855486620552901755048)) (node (node (lf 3154255887) (lf 16242221170) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 63227757764691) (lf 136905641320661)) (node (lf 5838921751) (lf 30790016974886) (lf 48934106505241) (lf 3244337)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 995415378645057692) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 15369453626) (lf 13355786375) (lf 13355786375)) (lf 3154485291) (lf 7315628109) (lf 7584194637)) (node (lf 88520417992841) (lf 132503030833297) (lf 8929206034056162730178) (lf 136905641107641)) (node (lf 396347555212083208) (lf 66524279136309) (lf 136903762043081) (lf 3162451)) (node (lf 1335331) (lf 614467) (lf 1013430876934635680) (lf 117658213859356))) (node (node (node (lf 1812045835) (lf 16107044931) (lf 1812045835) (lf 1812045835)) (lf 4094009387) (lf 5033746447) (lf 132506789224625)) (node (lf 5570453523) (lf 133602945179827) (lf 14295916693) (lf 7785513020)) (node (lf 1946378251) (lf 136901614297241) (lf 51133398278171) (lf 3285391)) (node (lf 1482921) (lf 1745101) (lf 57731273482311) (lf 1335363))) (node (node (node (lf 7453250302387237781643) (lf 15369715802) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 53331750395921) (lf 16443662563)) (node (lf 117110136283283) (lf 12416622771) (lf 119311441748119) (lf 3178789)) (node (lf 120409073868939) (lf 32989308600346) (lf 6510321749) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 5973286983) (lf 62129454243881) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 12214640694) (lf 1597587) (lf 1597587)) (lf 7046897705) (lf 745547) (lf 7315677227)) (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 7583703087) (lf 63227757748243) (lf 1103514964915290292)) (node (lf 100615582834823) (lf 101717107957927) (lf 66526426865689) (lf 3326259)) (node (lf 213014) (lf 499741) (lf 6510313560) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 3959775243) (lf 15906480331) (lf 130307430383788)) (node (lf 7674566190327676371080) (lf 32439284441139) (lf 8929206034056095482002) (lf 136905573990584)) (node (lf 119307817394325) (lf 66524279136297) (lf 123709622493337) (lf 3211609)) (node (lf 811043) (lf 1663171) (lf 1035953273856082082) (lf 15369207836))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 4966629390) (lf 132506990543024)) (node (lf 14161191059) (lf 133602945163411) (lf 16443482325) (lf 3187075)) (node (lf 3959644179) (lf 1116994424628740264) (lf 50583642390554) (lf 3187075)) (node (lf 1876149) (lf 5839069255) (lf 56631426072614) (lf 14630469667))) (node (node (node (lf 95118293082253) (lf 136354072559706) (lf 95118293082253) (lf 95118293082253)) (lf 26391433527334) (lf 132506252353741) (lf 16309313747)) (node (lf 954862087250813074) (lf 12685090997) (lf 972895731106496662) (lf 3309861)) (node (lf 981886983751221386) (lf 12550824107) (lf 6510321693) (lf 126453501706256)) (node (lf 127005875314855) (lf 7047159881) (lf 66528037642281) (lf 13087653934)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 120410282221707) (lf 7248560170)) (node (node (lf 96216999387275) (lf 136355683172466) (lf 96216999387275) (lf 96216999387275)) (lf 7583703081) (lf 102158438020455122562727954) (lf 66528306077753)) (node (lf 118209782145159) (lf 828762948696850582) (lf 66526426767385) (lf 3195205)) (node (lf 88521223381137) (lf 103915929829532) (lf 123709890961569) (lf 136349643374616))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 14027432077) (lf 62129722499121)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 7852433491) (lf 1990875)) (node (lf 6789122479188201341064) (lf 3825541145) (lf 136904298930329) (lf 3162467)) (node (lf 1859747) (lf 827477) (lf 860261) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 5436448785) (lf 64329148555347)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 48934106587159) (lf 3285391)) (node (lf 6107389979) (lf 1531963) (lf 1810525) (lf 9663963152)) (node (lf 56628003282983) (lf 6912794631) (lf 127558852821190) (lf 1876003))) (node (node (node (lf 918828891648401546) (lf 131956428636256) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 123709085524113) (lf 8121131123)) (node (lf 1677910023) (lf 16443220149) (lf 118211594469526) (lf 3260711)) (node (lf 414364153013288972) (lf 1548349) (lf 123709890977949) (lf 85772107743256)) (node (lf 127005875298439) (lf 15638012103) (lf 136905372803303) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 15638143177) (lf 136905372803273)) (node (node (lf 1140973575) (lf 16107044965) (lf 1140973575) (lf 1140973575)) (lf 96768768688270) (lf 1080978823225868432) (lf 8121131093)) (node (lf 5838659603) (lf 31339772796951) (lf 66526963769431) (lf 3326251)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 1008927827197329612) (lf 102264782405656))) (node (node (node (lf 4765048839) (lf 119859250413626) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 6241755211) (lf 7584194637)) (node (lf 360314359609671692) (lf 97318524493969) (lf 133605361377491) (lf 66528238829624)) (node (lf 963870385950048390) (lf 100617260679318) (lf 123709622509769) (lf 3162439)) (node (lf 123156108116120) (lf 458800) (lf 123709823844512) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 1876163) (lf 900812294115631238) (lf 900812294115631238)) (lf 837765199679471754) (lf 5436432455) (lf 62129386946608)) (node (lf 5570224147) (lf 92487031319405306755432466) (lf 14564368595) (lf 7852630077)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 9150593986187708924056) (lf 3260777)) (node (lf 1417379) (lf 1679561) (lf 1941733) (lf 12482723875))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 6510223377) (lf 63779392733234)) (node (lf 99516071190675) (lf 7852204085) (lf 48384350666774) (lf 3244315)) (node (lf 120407060603019) (lf 270248416591036442) (lf 6241869909) (lf 9664225296)) (node (lf 56628540137479) (lf 1035937878814244998) (lf 1908841) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 3154239499) (lf 16643981413) (lf 3154239499) (lf 3154239499)) (lf 3288719405) (lf 63228026200147) (lf 136905641320629)) (node (lf 84023517546404981246148614) (lf 30790016974870) (lf 66526426882073) (lf 3162419)) (node (lf 8117414155484147122316) (lf 4094074909) (lf 1843297) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 3959791659) (lf 7315496973) (lf 7584194605)) (node (lf 114909770817679) (lf 132503030800529) (lf 8043744303020015894674) (lf 136904835801273)) (node (lf 101715094462613) (lf 3825655849) (lf 119311441666201) (lf 3277139)) (node (lf 319523) (lf 680003) (lf 1859683) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 16107724912) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 5369315398) (lf 132506990739664)) (node (lf 10134659219) (lf 102816485367955) (lf 14832836821) (lf 7785381948)) (node (lf 3959660571) (lf 136901614280857) (lf 51133398212635) (lf 3309941)) (node (lf 1876137) (lf 1876181) (lf 57181517660230) (lf 1597603))) (node (node (node (lf 86321394720907) (lf 126458467762266) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349415) (lf 62128917192777) (lf 16443662547)) (node (lf 99516339658901) (lf 12685058227) (lf 119311441649815) (lf 3195173)) (node (lf 981870491076804746) (lf 32438948806682) (lf 53332555767837) (lf 123154966773776)) (node (lf 100617059377319) (lf 7047028807) (lf 66527500755017) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 15369420854) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 6107521035) (lf 7315480619)) (node (node (lf 122887) (lf 136354877866086) (lf 122887) (lf 122887)) (lf 3288702993) (lf 63228026183699) (lf 1117027413064843444)) (node (lf 118207768879239) (lf 101717107957911) (lf 66526963769417) (lf 3211577)) (node (lf 213006) (lf 103916399665309) (lf 6510313552) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 13758980237) (lf 1974385)) (node (lf 7674638247921714299016) (lf 63225610018867) (lf 1744981) (lf 1121530463204868280)) (node (lf 119307280490633) (lf 66524279136281) (lf 136903762026649) (lf 3244381)) (node (lf 1368227) (lf 1728707) (lf 1089996469384528034) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 16644595832) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 1712209) (lf 132506722107568)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 16443416725) (lf 3195139)) (node (lf 6107127827) (lf 1116994424628740248) (lf 50033282596890) (lf 3219847)) (node (lf 1026919682631073954) (lf 6912811079) (lf 128108608643271) (lf 14631067738))) (node (node (node (lf 112710479126669) (lf 15033213024) (lf 112710479126669) (lf 112710479126669)) (lf 26391433527310) (lf 123709085556881) (lf 16309182643)) (node (lf 954862087519248530) (lf 12416622741) (lf 118761685926038) (lf 3326245)) (node (lf 1286173) (lf 12550824091) (lf 105180088500219139439820828) (lf 131951059927056)) (node (lf 100617059360903) (lf 3837319128084159971336) (lf 108807456308923179341512744) (lf 117659421818926)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 112163810721930) (lf 7248363562)) (node (lf 96216999387271) (lf 7583703057) (lf 120410953392339) (lf 66528305946681)) (node (lf 819738705199775878) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 123705863938201) (lf 4094107697) (lf 123709890896033) (lf 10469269532))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 15906611405) (lf 62129454063665)) (node (lf 1204243) (lf 63225610002451) (lf 6241853525) (lf 1990843)) (node (lf 7969714099905612644488) (lf 8120639529) (lf 136903761928345) (lf 3309923)) (node (lf 368681) (lf 11953940565911115726914) (lf 893029) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 6510223433) (lf 64329148555315)) (node (lf 14161240211) (lf 1482805) (lf 48934106488855) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 33539064487979) (lf 53332555817045) (lf 10939924496)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 127558852821158) (lf 15435874339))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 132505178546321) (lf 66528306159701)) (node (lf 3691192343) (lf 16443154581) (lf 1777753) (lf 3309863)) (node (lf 86322065875085) (lf 4094124085) (lf 121510733455517) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 132506789404873) (lf 15369355310))))) (node (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 14564270217) (lf 136905372803241)) (node (node (lf 3154255887) (lf 16108003440) (lf 3154255887) (lf 3154255887)) (lf 96768768655502) (lf 1728595) (lf 8121131061)) (node (lf 3691175943) (lf 31339772698647) (lf 53332287348761) (lf 3178801)) (node (lf 8117288054694580748428) (lf 4094124085) (lf 1008927827197329564) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 6241787981) (lf 893005)) (node (lf 79724190736521) (lf 132503030849705) (lf 120410953375891) (lf 66527433523256)) (node (lf 1253401) (lf 1515577) (lf 136904298930391) (lf 3211591)) (node (lf 123156108116112) (lf 1597507) (lf 123709823778976) (lf 10469531676))) (node (node (node (lf 900812294652502150) (lf 15435874371) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 5436432399) (lf 132507057856721)) (node (lf 3422773267) (lf 102816619602099) (lf 14832804051) (lf 7315628093)) (node (lf 1269787) (lf 101717107875993) (lf 1794139) (lf 3309929)) (node (lf 1482915) (lf 1745097) (lf 2007269) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 7583965201) (lf 63779392602162)) (node (lf 117108257235091) (lf 4094074901) (lf 47834259308566) (lf 3293467)) (node (lf 120409073885339) (lf 32989308665898) (lf 6241869901) (lf 13087408144)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 66528037642343) (lf 16241680498)))) (node (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (lf 3288670217) (lf 6107537483) (lf 9150666052578913616040)) (node (node (lf 122891) (lf 16644874360) (lf 122891) (lf 122891)) (lf 3288719401) (lf 63228026216531) (lf 136905641074869)) (node (lf 100615582834835) (lf 30790016876566) (lf 66526963769429) (lf 3277107)) (node (lf 8117414157133615890572) (lf 499765) (lf 53332555800657) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 3959808043) (lf 14027432139) (lf 132507057627309)) (node (lf 114908697043081) (lf 1080961228892078224) (lf 8929188018558074372242) (lf 136905574121688)) (node (lf 101715631349911) (lf 3825655833) (lf 136903762043033) (lf 3293523)) (node (lf 352291) (lf 811075) (lf 7718363235) (lf 123155772080156))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 5369315342) (lf 132506990739632)) (node (lf 10403094675) (lf 102816619585683) (lf 16443449557) (lf 7248511036)) (node (lf 6107144219) (lf 136901614182553) (lf 50583642456138) (lf 3342709)) (node (lf 1482925) (lf 1026937276964864194) (lf 57181517660198) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 131956025983066) (lf 112710479093899) (lf 112710479093899)) (lf 26941189316623) (lf 53331750363153) (lf 134706483716307)) (node (lf 117108525703317) (lf 12148170901) (lf 118211661586583) (lf 3227941)) (node (lf 981886983818403986) (lf 12685107379) (lf 6510321741) (lf 9664503824)) (node (lf 127005338443943) (lf 5973352521) (lf 66527500754985) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 614411) (lf 6644391979)) (node (node (lf 3154239495) (lf 133057014022256) (lf 3154239495) (lf 3154239495)) (lf 7583703085) (lf 102157552558725185994768402) (lf 2039929)) (node (lf 118209782161559) (lf 101717107859607) (lf 53332287234073) (lf 3350935)) (node (lf 180238) (lf 103916399599773) (lf 6510280784) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 14832771277) (lf 62129722695761)) (node (lf 7674638256168252850316) (lf 63225878454323) (lf 5973385299) (lf 136904768684216)) (node (lf 119309428007061) (lf 3825639449) (lf 136904298930377) (lf 3342685)) (node (lf 1400995) (lf 1859779) (lf 1876069) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 6510223437) (lf 1085497268139327664)) (node (lf 12013723795) (lf 8929061901273753084066) (lf 1761367) (lf 3227907)) (node (lf 3959644171) (lf 1116994424628641944) (lf 14832853203) (lf 83572547584016)) (node (lf 1368103) (lf 6912925767) (lf 128108608413863) (lf 15033172003))) (node (node (node (lf 112711552868493) (lf 15369764960) (lf 112711552868493) (lf 112711552868493)) (lf 26391433494542) (lf 132505178579089) (lf 1099011914909499570)) (node (lf 1237015) (lf 16443187381) (lf 972895731106496662) (lf 3162407)) (node (lf 33537051025421) (lf 12550758555) (lf 123709890978005) (lf 133050571571216)) (node (lf 127005875364007) (lf 14027399367) (lf 108807751456828358694338600) (lf 119858445107246)))) (node (node (node (node (lf 4764852231) (lf 12482797626) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 119860392116362) (lf 6577274922)) (node (lf 79174434898054) (lf 91882494582086001678942224) (lf 133605092925651) (lf 66527500640313)) (node (lf 963853893275631750) (lf 101167352135830) (lf 123709622509781) (lf 3260741)) (node (lf 123705863938193) (lf 4026990640) (lf 123709622460577) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654370) (lf 14832738445) (lf 62129655578704)) (node (lf 1812111379) (lf 63225878437907) (lf 7852466261) (lf 1794235)) (node (lf 7969822190145161576596) (lf 8120639513) (lf 9150593986187843240136) (lf 3342691)) (node (lf 827445) (lf 1646787) (lf 958565) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 7583965257) (lf 64329148424243)) (node (lf 14161436819) (lf 3825639475) (lf 47834326425623) (lf 3326211)) (node (lf 102814874558611) (lf 33539064487963) (lf 53332555817037) (lf 95667175669776)) (node (lf 30239724199943) (lf 127008023060679) (lf 1044962122311188646) (lf 15436374118))) (node (node (node (lf 1140973579) (lf 136354475212896) (lf 1140973579) (lf 1140973579)) (lf 792729753094504590) (lf 132506252353681) (lf 66528306159669)) (node (lf 5838675991) (lf 9002857885867424759956) (lf 53332287348821) (lf 3162411)) (node (lf 103914386186389) (lf 4094124077) (lf 121510733389981) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 132506789404841) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7a44ec4a509e1 0x113244fc29d0526 0x226443f88a188c6 0xea41d785cc9147) (w 0x6b40d985ce914b 0x22a61ff83ce914f 0x21fa455c89f0c89 0x1e52456c8790bce)) (q (w 0x22c62f388af8a32 0x226443d85190f2d 0x22d60ad81929167 0x21e245bc8731066) (w 0xe92457c895115e 0x56c41348b9853a 0x22f629683ce9177 0xc7a45fc5e70d41))) (q (q (w 0x86c30748c1864e 0x43c169831e9187 0x231e0f08272918b 0x1eda464c2930749) (w 0xe043d648cb8702 0x56c0ca48cd8742 0x22ae2f388aa919f 0x1912468c22f04e9)) (q (w 0x234e1d285970d3e 0x1bac386c7530e19 0xc2a46ac1c10586 0x175c30648d78662) (w 0xe0c1cf48d987f6 0x237617b869491b7 0x237e32a84390c9d 0x13e2470c029008d)))) (q (q (q (w 0xf92471c3f707fe 0xbac16a48e587ee 0x1cd43a8871c91cf 0x177239ac575077a) (w 0x14bc35b48e983ee 0x23b629d86b691d7 0x23be41b87d10029 0x16a2478c3470275)) (q (w 0x59400a48f388f2 0x20843e3882502c2 0x20ec3ea801491eb 0x59c0af81630fab) (w 0x20fc00a48f591ea 0x1f1c00a47d98fb2 0x1b8439147c79042 0x22f247bc6f5077a))) (q (q (w 0x2c0b748bd8a46 0x1f0c00a416f82e2 0xcc443241719016 0x7dc19247c3901a) (w 0x2034282881c91f3 0x14bc35948fb9022 0x2044198887e91fb 0x1c543aa86ec91ff)) (q (w 0x1b6c38747158382 0x75236dc6f1058a 0xef23e8c85d0fa2 0x1b8437a49018e32) (w 0x129c27a46e18382 0x6d40dc83248deb 0xec41da84fa9207 0x21842fd885e920b))))) (q (q (q (q (w 0x15e40b7806a920f 0x7dc2f049098862 0x242e0fb82888bc3 0x20c2486c3930745) (w 0x1e82487c7b90702 0xedc2f149118726 0x179c2e849138762 0x223438a8340922b)) (q (w 0x1efc3f980148683 0x241448180148e2b 0x3d617780f48f7f 0x219a481c57f030d) (w 0xa1248bc7af029e 0x239432a4919847a 0x247625084f49237 0x6d40ff45238a46))) (q (q (w 0x193c200860c83ff 0x5343da491f8ca6 0x171c3584921905a 0x101432a49238b86) (w 0x1414402492587fe 0x15a443349278fea 0x8bc1b549298f5e 0xd52496c38b1257)) (q (w 0xe921aac3570396 0xed427943578522 0x1714319492f8762 0x24ce3a986d09263) (w 0x24d60e080010dd6 0x1a9249bc22b0462 0x8bc13c49398cfa 0x24f620380449277)))) (q (q (q (w 0x218dc2b10635 0x1b2a368c6d30da2 0x19ec33346d38cf2 0x250612b8242927f) (w 0x250e19783310f35 0x2516419822f1009 0x13ca4a3c3310fd9 0xe2c36644f387a2)) (q (w 0x252e0f085d29293 0x1a9a4a6c3310749 0x97c142494f8bce 0xaec1b4495184b2) (w 0x2556310864c92a7 0x1c64395c7530e55 0x25662f285cc92af 0x256e40082910ee9))) (q (q (w 0x256a4aec26b0526 0x188c367495b913e 0x2586311864292bf 0x13ea4b1c579079d) (w 0xf3a4b2c033006e 0x73c1574967899a 0x194c10f860c92d3 0x14941e7496b8c9a)) (q (w 0x14dc1e7496d8a3e 0x25c6158832492df 0x1a4a4b9c1c906b1 0x25d635786b705ee) (w 0x1ada4b1c57712c5 0x88c30549778bca 0x7fa4bcc6af0d66 0x25ee192831f042e)))))) (q (q (q (q (q (w 0x1dfe3c4877f0029 0xef400089330e31 0xacc15c89348e33 0x70e0e180148573) (w 0x25d2499c479079d 0xf3a4bec6af0b8e 0xb44192497f8802 0x16a421b85a49303)) (q (w 0x23de47b81c09307 0x26162d383ff0b49 0xf3a2d9c5c10b65 0xf8a021c1cd0086) (w 0xf2c2c4498787f2 0x88c35945878b0e 0x1b6c0e045898d5e 0x10b412a88f68db7))) (q (q (w 0x1b3c19c833d0986 0xe840bc817b0d9a 0x95607f819282f7 0x153a216c67b0d49) (w 0x105438c49898ac2 0x149c27a440f881e 0x262e1c983a0882b 0x16842d2819f0909)) (q (w 0x18ca4c6c3cb078e 0xd8c3344633887a 0x118c227498f8c3e 0x264e31186189323) (w 0xae01583fd008d 0x154a4cac5fb0ca9 0x122438c499782b6 0x14cc1e749998922)))) (q (q (q (w 0x179432a499b8a72 0xcfc1d286a70516 0x25be298896e933b 0x154a499c4731265) (w 0x18ca4cfc413029e 0x268632a864d04c2 0x2494327862f079d 0x269604481949347)) (q (w 0x154a4d3c14d0325 0x2640ca49a98ac2 0x26b644f83a49357 0x26be2f4846d0c7d) (w 0x65a4d8c4630b29 0x118c31f49b38112 0x1ae036806a936b 0x26de0f985ff0bb9))) (q (q (w 0x164a4dcc45d0b2d 0x15842c949bb8ae6 0x1c8e39183bc937b 0x1e024dfc10b09c9) (w 0xe0c3f749c1822e 0x27160d085a89387 0x13c24e3c4550899 0xd427a49c987ca)) (q (w 0xe2c1b449cb89e2 0x27264e589c8939b 0x273e01b80350645 0x16824e8c52712f1) (w 0xcc0ff49d38a4e 0x13824eac31d063e 0x42c0c949d787ae 0x10f421c85a093b3))))) (q (q (q (q (w 0x27760d0878093b7 0x1904353889f067e 0x27862f385cc93bf 0x1ada4f1c0d9063d) (w 0x279630185dd042e 0x180c4f3c1f30bb9 0x1c7638e83bc93d3 0x176c2ee803707c5)) (q (w 0x178a4f6c5e513d7 0x1aba461c5db1186 0x149c4e449ef8bf6 0x27ce2b0859493e3) (w 0x1adc4fac21b0c15 0x27e633c86cc93ef 0x169c4fdc19f0ebd 0x1d7a4fec45508ce))) (q (q (w 0x3fc3c049ff8112 0x280627e853b09ca 0x115423389fb0b55 0x13ec08b854493f7) (w 0x1c841de4a0389e2 0x173439c83d50e43 0x281e19f83a0940b 0x17342e9820b0bf1)) (q (w 0x282e044844e9413 0x1aca4abc9570779 0x42c1864a0d8a6a 0x1ffc45f8800941f) (w 0x284e3f989c89423 0x22ae40088ab0ffd 0x270250ac51f1391 0x15424a3c947067e)))) (q (q (q (w 0x13342d449c182a2 0xf5c2264a178b4e 0x286e1eb88a09433 0x173a50ec5fb0c99) (w 0xc7c3f64a1f83ae 0x1e840a785509443 0x289619783a49447 0x3d2470c21911c1)) (q (w 0x6ec2d940f581a2 0xb6e0dc82da8b67 0x1a420fec1b503f9 0xed425646918b8e) (w 0x1a4e2e38692895b 0xf8a2dac1bb0b69 0x6e416c43e38762 0x12c61da84b085b3))) (q (q (w 0x90a11fc1b7047d 0x6dc1204243836e 0x12ae1da84aa8483 0x12ca257c3b5095d) (w 0x6d410044b3876a 0x23662e188d88403 0xb5a1f2c3b107c9 0x6e416a42d78372)) (q (w 0x23762e388dc85ab 0x91234ac5c70d29 0xecc20e4245836e 0x107e1d9841e883b) (w 0x183a305c5c30c15 0x1714318460f8b86 0x18362e1860c8c63 0x2502473c1b911cd))))))) (q (q (q (q (q (q (w 0xec44c34941836e 0x17d62dd85f4930f 0x17da1eec3a907b9 0x16ec2fc45f78b76) (w 0x1a262df86888bf3 0xb0a162c1b10589 0x6c416042c38362 0x79e0d681e68583)) (q (w 0x125a24dc3ad0935 0xeb424c4497875a 0x8d60d782348933 0x7a20f5c1ad03d5) (w 0x6cc2d841e9835a 0x148e08885228b63 0x2352472c3b111c9 0x1fa41a048d58362))) (q (q (w 0x26362c0898c8683 0x24da484c5831211 0xeac2074937835e 0x26661d68998881f) (w 0x248dc3b11235 0x1b7c00046dd8dba 0x1b5636a80008dbf 0x236bc6d70001)) (q (w 0x1bac0e040018db2 0x1bae37681c08db3 0x702376c6ef0381 0x1bcc0e046ef8de2) (w 0x1bc638d83bc8383 0x1cea1dec71f0779 0x1d4c39246f38ea6 0x1bde3a986f68e37)))) (q (q (q (w 0x1b5237fc7530dfd 0x1d5437546d58eaa 0x1bc63aa86f08dd7 0x1bb236bc7510dad) (w 0x1d4438e46ed8ea2 0x1bee3a586fa8e3b 0x238fc74b0e89 0x1d2c37740018e96)) (q (w 0xef63a583bc8ddf 0x1cba373c7390dcd 0x1ce436e47258e72 0x1c8639c87208dbb) (w 0x1c12374c7170dd1 0x1c5c38947058e2e 0x1b7e38b86de8e27 0x520dac1b50029))) (q (q (w 0x6ec00a41c7838e 0x6ae0d580148377 0x520dbc1b70029 0x71400a41b98372) (w 0x1c5e3e58014838b 0x52397c7df0029 0x1f8c00a47398fce 0x1d163cf80148e77)) (q (w 0x523a5c7eb0029 0x1c0ea40158eba 0x3600681d4800f 0x752008c01103a9) (w 0xebc2d841d58f9a 0xedc2d945b18b72 0x16d62e085b48ea3 0x6ea3a9c21b11b1))))) (q (q (q (q (w 0x1f240d541bb876e 0xe9e1d387168357 0x1cba0eac84503a9 0x214439c47179092) (w 0x1ce6426873a8e5f 0x1d2a39dc7a90e89 0x1d9c00a474590aa 0x1d2e21f8908802b)) (q (w 0x1d5628485010e41 0x1554273819108a5 0x1e7e2098a188ebb 0x179c3e5c6230c7d) (w 0x1f7e0a889cc8f9b 0x1f9e2c087e38f42 0x13f44ef47eb8562 0x188c22a85a10b4e))) (q (q (w 0x1e7a422c7cd0bce 0x183432a48d988aa 0x242649882610392 0x200446c89cd92d6) (w 0xf3c40287eb108a 0x1fbc3fb87f30ffa 0x16823f5c7ff0fea 0x1fac29888d90fce)) (q (w 0x1ff41e787ff0fea 0x1fbc15887f70fe6 0x1fae18a88e68fcf 0x1ff41e78a150fcd) (w 0x1fcc2d986bd0cee 0x211646c87f48fcf 0x27242d087ff0fee 0xf3c3f384cf09a6)))) (q (q (q (w 0x1a8a3f3c7f30ffa 0x190436588e7873a 0xf3c24f884493bf 0x16843ff87f30ffa) (w 0x1f9c26284c70fee 0x1aec3f987fd079e 0xa601481fe8fcf 0x211600680070371)) (q (w 0x1e0450ac15b04a9 0x1f344004a19833a 0x1f362d3845508e6 0x1f7c3d085831432) (w 0x1f32513c7f70fea 0xac43ef87a10b06 0xe0c4ad83a28f9b 0x1f7c3d0819f133a))) (q (q (w 0x14a43c087cd0b3e 0x1fbc5138a1309fa 0x16cc33b86bd0562 0x1ffc3fb87e70fe6) (w 0x284e20985548f9b 0xe041d04a2782b6 0x28ae2438a269453 0x20143e686bd0fde)) (q (w 0x160c3f147cd8fee 0x1ff44bc84730b42 0x286446c85a68fc7 0x1fd43ef87a10b06) (w 0xac43f787e30a4e 0x16cc3ff86770d7a 0x1f343fb87e70fe6 0x1f7e209854e8b67)))))) (q (q (q (q (q (w 0x121c23985a10ab6 0x1f8e3f387fd12f2 0x138c080897b0fd9 0x1e0400280d901be) (w 0x149c29d87f5095a 0x16cc24387e309fa 0x1fdc3f383cb0f9a 0x1f3621e86528b67)) (q (w 0x23da3f1c413132d 0x25243d04a2d87de 0x28c62ad8583145f 0x115423a84731155) (w 0x1af43f78a310b42 0x22ae40286790fce 0xe92519c4731421 0x13f45084a35867e))) (q (q (w 0x17b42f788f69423 0x1a841c48565146f 0x25ac31086cb0d92 0x1fbc16e8a331422) (w 0x22ac27e86bd0d2a 0x1fc43fd87fd100a 0x10841e587ff0f7a 0x16cc33c87f70fce)) (q (w 0x27243cf87f49157 0x1fcc51885a108aa 0x19e43fb87e70ffe 0x284635e87ef0b66) (w 0x1e844a4c5691291 0x28c446c85a71432 0x1fbc50885270fea 0x1f9c3ff88ab0d7a)))) (q (q (q (w 0x1f9e2d986790fee 0x22ae00280d912f5 0x187246cc14f0f41 0x19b43f34a1186c2) (w 0x1b7438845b38b66 0x16ce35d85b28fcf 0x24c2518c14f13b1 0x28e6326865504c2)) (q (w 0x113251dc9931001 0x1b7a51ec4f107a2 0x28fe0cb8109020a 0xe8a520c3910dc1) (w 0x154a521c89f1222 0x16043d08a4582a2 0x291e20987ef0ab6 0x29261c585690d9d))) (q (q (w 0x16b422683d11185 0x25bc525c7fd1476 0x29243d089fd131a 0x104c3f788010c46) (w 0x1af435d87f7148e 0x16cc3f987fd079e 0x15a40a8817a93fb 0x286422687a107a6)) (q (w 0x1ef43f887fb100a 0x27ba0bdc7f50706 0x127c51e4a4d8d16 0x169422a8a4d02f6) (w 0xf4c38c417b8b42 0x27fc2274a3d87b2 0x169c527c45508fe 0x294e2cf899c94a3))))) (q (q (q (q (w 0x25bc3c0880514a2 0x27f40bd84fd0a66 0xf3c2d98413148e 0x1af43f787f30ffa) (w 0x267a0bdc6bb0fee 0x291e3d089fd8ad2 0x27b24fdc9fb0f41 0x36425649ed8b5a)) (q (w 0x295607f89b294a3 0x160c23a819f0b4d 0x296610886e094af 0x266252dc6bd1385) (w 0x2976047809508be 0x1c5252fc6df0e61 0x29860068011000e 0x1d7c531c4131415))) (q (q (w 0x190a532c45508ea 0x119c2274a6788ce 0x8b447b4a698112 0x29b64af880094d7) (w 0x156c537c4130aa5 0x1fbc2c187a102a2 0x292a538c17b0d7a 0x16cc22a84730826)) (q (w 0x15a42a94a4b82f6 0x6743d08a7382b6 0xe0c5034a758a86 0x14a453cc78114ef) (w 0x16842d3841314ea 0xf2c4028a711496 0x292e35e87ef02f6 0x2682532ca6502f5)))) (q (q (q (w 0x188c5244a718bf6 0x160c3d08a711002 0x29ee3fe85a714eb 0xe8a460c2b11181) (w 0x29fe32a8a7d8516 0x1ff453a4a818bf6 0x2a04311880094eb 0x1e82524c3831492)) (q (w 0x274c3fa8a491432 0x292c5328a7b14ea 0x5ec2d986bd0fde 0x16ce52a878082f7) (w 0x5ec524c6bb0fed 0x292e2988a4c82f7 0x295604283db08a1 0x1b32532c495081d))) (q (q (w 0xf5c2e64a759222 0x194a541c5af14f7 0xa2c3678a858c42 0x198c30886c8950f) (w 0x197c3664a898a9e 0x1fdc2c08a468cbf 0x1fcc3fe83cf0aee 0x103c28484e09517)) (q (w 0x65408281090896 0x1e840a785550326 0x2a361c986cc8a13 0x13e2547c67b0ad2) (w 0xbc0da4a9181ee 0x2a5619f842c9527 0x13f454bc0ff09c5 0x19e43314a998f02)))))))) (q (q (q (q (q (q (q (w 0x2a7639087469537 0x1a8254bc50d152d 0x103a4f6c66313da 0x6742844a9f820a) (w 0x652284c7bd0ff6 0x1d0c2fa4aa1829e 0x12142d04aa38dd6 0x2a9e31186ca954b)) (q (w 0x1e02554ca8f0f41 0x123c2848aab952e 0x67c4ff81968a13 0x27fe0c9814f0f42) (w 0x27fa556c4130899 0x14243fa84f501ee 0x23642aa49ff8b4a 0x16842098a4f131a))) (q (q (w 0x2a2c40289ff090e 0x1fcc3fe83cf096a 0x269246cc17b1006 0x1cdc14f8575029a) (w 0x189c37586e10e12 0x83412883390c46 0xe8c1d086cd0d96 0x16343de87fb0706)) (q (w 0x1afc3f789ff8cf6 0xf3c25a88d90fee 0x200c40287f30ffa 0x18ac47b48d982f6) (w 0x2a544014aaf8c5a 0x1e0427e880502f6 0x1ff41e788d90a66 0x263452348d98fe6)))) (q (q (q (w 0x1fcc3fe83cf0a62 0x17ec4f54a4791b2 0x2ace24384f49563 0x1b3419386790d65) (w 0x2ade18b84f4956b 0x16845238413149d 0x1fcc3fe83cf0a62 0x13d2523c8d91516)) (q (w 0x64c3fa80f7093a 0x1e843c0814d04aa 0x1684242898d0342 0x14c42d286bf0fde) (w 0x2a2c3f987fd079e 0x293e52387f711b2 0x27c42d78a7b0fe9 0x17942fd84c90ffe))) (q (q (w 0xe8419386b70d66 0xf3c2988a4f0706 0x200c46c87f30ffa 0x1fdc35f87ef02f6) (w 0x15a42a84a47948e 0x260c5234a4f829e 0x22ae06f88aa94f7 0x67444f8a350f01)) (q (w 0x2a2e0ce8aaa946b 0x288e3d085691445 0x1e8451ac19f1469 0x160c5544aab951e) (w 0x2aac40084730b42 0x20143fb8a4714f6 0x3ca53dc17b1006 0x33e0c7818b019e))))) (q (q (q (q (w 0x1fd4554c48f0fbd 0xc427d4aab9006 0x1fd424789ec9573 0x291c27e8a330fe6) (w 0x2aaa4f6c17b1006 0x19ec4f685a70ab6 0x1e024f6c17b1006 0x27b4519c529152a)) (q (w 0x13f40bd8803100a 0x29824f6ca7b0fee 0x255c24c4a618ffa 0x2a5600f83dc92af) (w 0x1c62555c1d70bb9 0x118c2c84abb812a 0x1a8410985f4957b 0xaac5304abf8d4a))) (q (q (w 0x11343938a9494c3 0x14542c786f1089e 0x2b060ad85548e4f 0x1b22561c45512d5) (w 0x2b1e33d8ac58c46 0x12c2564c8050ac2 0x2b2e27c84f101b2 0xf7c566c5fd0bb5)) (q (w 0x114c04a86de959f 0x1fc427883d102b2 0x121c20985530f7a 0x115c39187df092a) (w 0x249c28a850f0b2a 0x20143f887fb09fa 0x2b4e2f2895495a3 0x115433d86a10d92)))) (q (q (q (w 0x20044028ad10b22 0x16b43324ac99592 0x2b262b08ac895a3 0x126256ac3df0bb5) (w 0x154c1de81550e5a 0x104c3ef859508ae 0x141428787f10ff6 0xfdc3264ad78a2a)) (q (w 0x2b2456b4ad987f6 0x2a542264ac9900a 0x2b242c94a95889e 0x139400d84529593) (w 0x15845644ad787b2 0x2b6e08b84f89593 0x82400c830703cd 0xfd422885d10d4e))) (q (q (w 0x1bec1de845d0bda 0x702104c7f10ff6 0x17b417187210722 0x10b435086cb0426) (w 0x824396849b0cf6 0x1fc43fd86210ade 0x139406284b90f7a 0x11321fac3d709c2)) (q (w 0x1b7a37dc427084a 0x11343af8051010a 0x193422a847d08a2 0x2b0a56ec7bd0fe2) (w 0x1b7a561c5c90ffa 0x114422680510036 0x2b7c56e8ac295bf 0x249c27284e1018a)))))) (q (q (q (q (q (w 0x1fc43de87f507ae 0x1a842f285ed0e46 0x824396849b0cf6 0x12e406283f50df6) (w 0x1fec1eb84e109ca 0x1fd456488050fe2 0xf442ed4209924e 0x1394062849a87eb)) (q (w 0x2b7c3984ac389c2 0x138427280c50936 0x2b86524880295bb 0x2afa571c4330839) (w 0x26e4572c6f10e86 0x1fec570856f0cf6 0x249c56488050fe2 0x8262b582090c6a))) (q (q (w 0x2b42570c3050581 0x118c2cb4ad18562 0x249c104880115cf 0xac41828a208413) (w 0x249e19380f70cce 0x199433180cb092d 0x2ba60b287149443 0x240439585af1441)) (q (w 0x1fec33d86a10bda 0x2b942b5856f0fe2 0x1fc43fd845d08c6 0x165c33d856b0ade) (w 0x1fdc40286bb1006 0x2bae10484d71592 0x1844576c3830d95 0x1fbc2d7872715df)))) (q (q (q (w 0x135c3f887fb0d7e 0x1fdc33d856f0a1e 0x19ec480872b1442 0x135c3f887fb0ade) (w 0x2014575850f0a2a 0x13e2104cac90412 0x2bae2e6872787a2 0x2bc621584250c31)) (q (w 0x1fdc35d82091005 0x249c27142099592 0x2bce3708748924f 0x1fdc36686bf1385) (w 0x82435d88030cf6 0x8264028ac90fee 0x270e2f183fb0bb9 0x1c62564c28b0171))) (q (q (w 0xf8427c4af5811e 0x2be649985a695ef 0x199c2a8835f0d99 0x249c49c4afb8ab6) (w 0x16844ff84fd0916 0x201433d87f508e6 0x249e10487f90a8e 0x24e62ad857b145d)) (q (w 0x16844ffc4051471 0x1fe449388d908f2 0x2bb2493c8030412 0x249c4008a2f8c46) (w 0x24e440288030cf6 0x200c33d82090ff2 0x2bec4c24927900a 0x25243d08a8b13da))))) (q (q (q (q (w 0x19ec49387f7091e 0x8243fc88051006 0x256a493c7ef0fea 0xe841d1833f13ba) (w 0x8243fc88050706 0x168429c8a789273 0x20143fe87f31266 0x25261e382090ff2)) (q (w 0xe8a53cc6bb124d 0x27fc2d44afb8706 0x1fd44a4858b1432 0x29e43fb83c50fde) (w 0xf1c3fe87f31266 0x8243fc892702f6 0x188c50885529293 0x1fdc3f78a6d0826))) (q (q (w 0x27fe4a4880114f2 0x24e44ff855b1309 0x1fbc493817b1292 0x195a493c2090ff2) (w 0xa2c36589398c42 0x17943d0890d073a 0x150c35086a5033a 0x1fcc57c85a109fa)) (q (w 0xf2c402867b0ffa 0x1fda4a4ca4708e6 0x25242ad85791552 0x1fd410487f9148e) (w 0x1afc49349499006 0x15942848af893ff 0x1fdc24787df0ab6 0x1fcc4a483c713fe)))) (q (q (q (w 0x8243fc88050ffa 0x288a284c8030fea 0x8243fc88051516 0x1b324a4c7f5091e) (w 0x16cc3af49ff8d3a 0x249a2d9c19f033a 0x14262848a118d7a 0x1afc3fb894913d9)) (q (w 0x200c49382090ff2 0x26142ad8ac69433 0x286435f87f71292 0x200449382090ff2) (w 0x142640288030a12 0x1422493c911140d 0x249c4ee45099422 0x227c4b049279486))) (q (q (w 0x227e0bd845508f6 0x2abc19e829b073d 0x1b3c36686870d0a 0x1a1e51a8926873f) (w 0x1164493c62b0c7d 0x2be428f85a49293 0x277627e8a32930b 0x168423c8473148d)) (q (w 0x200434385a49423 0x1fe428489dd1422 0x286640288030412 0x28642ad857b14e9) (w 0x200c33d82090ff2 0xfdc5654a23900a 0x14944794a33878e 0xf7c56549ed93da))))))) (q (q (q (q (q (q (w 0x179449c4a35878e 0x1a8c364828b1273 0x6743c0833f074a 0x29ec1e283c70b16) (w 0x14244f6859b0b3a 0x200c33d82090ff2 0x16a22cdc55b100a 0x24442c188d91466)) (q (w 0x20044ee86870d9a 0x288c50c855b0b36 0x142440288030cf6 0x168a2cdc2090ff2) (w 0x2844400889f0d0e 0x166c0bd8525100a 0x1a1e10487f90a12 0x23cc400889f0b51))) (q (q (w 0x14242cd817b0a4a 0x262a44fc2090ff2 0x15ec27a87a1128e 0x5ec2928805094a) (w 0x1fe434385090b36 0x296c1d045098412 0x17f451c48d9867e 0x23643c04911878a)) (q (w 0x2014284858b033a 0x166c0bd83c7078a 0x8243fc8687113e 0x142624386668413) (w 0x1d3a2cdc08f0331 0x15f41e746878dc2 0x11542ca457d8afe 0x17da46cca81113f)))) (q (q (q (w 0xfcc2b5856f153a 0x190c2ca85970422 0x1b0c30c49478c7e 0x25d4274855893bb) (w 0x28e44f583cb0866 0x17ec2ed89110c9a 0x15cc2ca49ed8b6a 0x176c01b81fc9433)) (q (w 0xbac16d4a238bba 0x2002521c3250646 0x1ff422a846314e2 0xc9c27e86b294b7) (w 0xe92536c3a10b26 0x29842414a75864e 0x29e6327864d043a 0x139a53dc3270d61))) (q (q (w 0xf3a540c493020a 0x115c57a4a8b8c0a 0x1134229848b08ba 0xf5c56b8a8109c2) (w 0x14ac29083ce9553 0x2b563008ad495af 0x27aa57ac11b15ed 0xf3a57ec5db07f2)) (q (w 0x2aea29ec53d0a6a 0x2aa422984ff011e 0x115c22e83d71502 0x2aee26989749553) (w 0x22a257fc5fb13de 0x25d2454c4cd086e 0x2ada580c3c70c0a 0x1adc2ee8a23093a))))) (q (q (q (q (w 0x2c044f2897513d6 0x1fec4a34ab78bf6 0x2c0e2e486970fe2 0x2c0a582c3830741) (w 0x20042318b038c46 0x8243fe87f3156e 0x27b40b08ae8960f 0x15cc2cb87a108aa)) (q (w 0x176c1f087fd0b26 0x8243f985b50bf6 0x13f410485fb15fa 0x27b63f985b5160e) (w 0x20042318623128d 0x1fc43fd85c913da 0x1b424a3c2090d2e 0x65c0c980c7011e))) (q (q (w 0x186c1ae86ca93db 0x19e453c86650c42 0x1abc35b83cb0d1e 0x1ff4580880312ea) (w 0x64c225898e95d3 0x121c07b85af032e 0xf5c3fa84f109f2 0x2ba42f285cd07a2)) (q (w 0x16bc10486bf0fde 0x200c3fc89470ffe 0x1a0c15b8664931f 0x1fec38286e1046a) (w 0x1a043644ae98f7a 0x17ac57487230ad6 0x186c31f86430492 0x188c20b8411135e)))) (q (q (q (w 0x1fec4008a3b08c6 0x2882574c5af0fe2 0x28241eb844513ba 0x24043a3872b13bb) (w 0x117422b856b0e42 0x13f42d785970b26 0x1ffc5748635131e 0x1a5c3f887fb128e)) (q (w 0x1fe43fb88030412 0xf5c554844c928f 0x79c36e86fc931f 0x139420b820b0042) (w 0x17342e98a81137e 0x1fc43fd83d7131e 0x20020f3c5af0f7a 0x1ff452d8ab71606))) (q (q (w 0x82e3f985b50412 0x1c844dfc7471411 0x79c208850309fe 0x1fc43fd83d7131e) (w 0x27b20f3c5af0f7a 0xf441ed84f901ee 0x108422e85cd1202 0xf3c2ca86810bca)) (q (w 0x131c331866912ea 0x1fd458089c9090e 0x16bc574863503ce 0x1ff43f9820b0ffe) (w 0x1a5c3de87f10ff6 0x79e2ad88030412 0x79c105c4fd0b25 0x1fe43fb89470ab6)))))) (q (q (q (q (q (w 0x181431f880083cf 0x10044ba49478bca 0x179431f498f878e 0x263c52383cb12ea) (w 0x168440084550c46 0x79c10487fd1422 0x243431d86ce93db 0x1bfc11a463b8726)) (q (w 0x188c4a34a5b8db2 0x25d458088010c76 0x291c2bd87a10ab6 0x1fdc4f685770af2) (w 0x18ee3fe820903ce 0x176a4a3c5af0cc5 0x55c2cd49ed8bca 0x122c24989010da2))) (q (q (w 0x280427183d907a6 0x1fec35f87ef01fe 0x108427e87bd0fe2 0x1ff44b7853b0f02) (w 0x149c3fa87f70fe6 0x200c0f382090c76 0x166e167832483cf 0xd14359463b8232)) (q (w 0x1fbe23189f28f03 0xfc0a14a019002 0xf1c1e58a469553 0x182c0e58692948f) (w 0x2ba623187ca956f 0x189c38c4b039002 0x18641ed83d500a6 0x1ffc2d785cd0c3e)))) (q (q (q (w 0x12544d48b030bf6 0x1fc43fd87df091a 0x104c40182090f7a 0x2c1e2f281e70ac2) (w 0x18843118a791001 0xf2c33c868f0d92 0x25d435786b7078e 0x79c2b082090ffa)) (q (w 0x27ea53cc7f9160e 0x1b224fdc55b0ad2 0x18fc4fd87df0cb6 0x79c20988031476) (w 0x17ec400862314f2 0x8243fe89750bca 0x1fd24fdca79148e 0x28ee1e883d71596))) (q (q (w 0x28ec2e685e512f9 0x151c4fd87ff0b5e 0x291c10481e71006 0x123453249fb94f2) (w 0x299627e89bc9477 0x29e63fc81e713f6 0x2a62583c48f13ad 0x149c3fa848f0a76)) (q (w 0x200c4fd820914f2 0x115432941e783ce 0x1e06346878093f7 0x64a53cc3ff1221) (w 0x3dc27d4a9981fa 0x13f44de87f89613 0x2552585c1e71492 0x15842c886c908aa))))) (q (q (q (q (w 0x17ec4f7867912ab 0x2c2c1048abd1002 0x2c0a55ec7f90ac2 0x1fe410485e50bf6) (w 0x11741f5844c9607 0x26a425b80c912ae 0x1b2420987df0c4e 0x1fc43fd86af0cf2)) (q (w 0x2c2c10481e70cb2 0x2c0c55e87f90ac2 0x1f7c24389c8957b 0x280650087f8961b) (w 0x1fcc50086051619 0x1fe42b08b0b0412 0x1fe2500cabd0fea 0xfac4ab4abd8fde))) (q (q (w 0x2c362c8844d096e 0x195c3af821d14c1 0x324586845508ca 0x104c3ef86271352) (w 0x1b243108abd1002 0x1abc35b86790d1a 0x19643f887fb1402 0x1584585820903ce)) (q (w 0x7438c4a018ff2 0x124422e8457009a 0x1e7c4d484530912 0xf5c2b084130fbe) (w 0x2c0c3ff83d70ba2 0x1ef43f887fb0bca 0x1abc10447bd8ff2 0x13644e347fb9616)))) (q (q (q (w 0x1b2431089550c9a 0x1f7c31188010ac2 0x1fec33c86c90826 0x28043de87f90ac2) (w 0x2c226cc1e71492 0x29a43af47bd80e6 0x16842c58413033e 0x151c0bd83c50b52)) (q (w 0x5ec29b8401148e 0x292410481e709b2 0x19e4562475f83ce 0x5ec29b875f0d5e) (w 0x1d7e10484d903ce 0x200449986051471 0x291c3fe87f30ebe 0x13640f3817b078a))) (q (q (w 0x16cc3fa475f8412 0x14dc20089d30b56 0x82426c81e702f6 0x168423d89ac8b67) (w 0x1e842d986b7064e 0x1d7c2ad87f70ad2 0x79c26c817b0a6e 0x14dc50845b38412)) (q (w 0x1aec2d9417b82f6 0x1d7c2ad817b1002 0x5ee10484d903ce 0x79e14f86eb0e11) (w 0x82633c83270d69 0x1b32073c0e701c1 0x121c27d44d98cf6 0xa5c14d86e08b67))))))))) (q (q (q (q (q (q (q (q (w 0x17bc0ee85ce8d6b 0x1bae08581968bdf 0x1a22384c2df11a9 0x259a3a6c7210e9a) (w 0x1a1c34444318862 0xba425f874c8d0f 0x12a408c84f48ebf 0x1b3c3af86c88fe7)) (q (w 0x1fe6219864c8ebf 0x22d23fdc21d0ca9 0x101429f47fd8216 0x10ce21989088fff) (w 0x25aa3fcc7f91471 0x1c3c16044338866 0x24261f885cc9003 0xe924aac4c50961))) (q (q (w 0x26b62cb86a70c7a 0x13824e3c48f09c5 0x3fc4e344e1891e 0xb0438987229403) (w 0x291e26983ce9423 0x1932524c0fd0619 0x176a530c3cf087a 0x133c3494abd8bf6)) (q (w 0x2c2e17d86b09607 0x1912586c4170db9 0x10d403d4b0f88c6 0x2c4647f86a2886b) (w 0x2c4e01980d90369 0x207258ac52909f1 0xe2c3674b17867e 0x2c6e11482849633)))) (q (q (q (w 0x1b7a58ec5190b25 0xe8258fc15302ae 0x2c8e19c8b21871e 0xe3c1d082e50d99) (w 0xa3414786d8964b 0x5540ac86dc964f 0x160c2c083ce9653 0xe82596c5a11657)) (q (w 0x702597c37d066e 0x5c2598c28d051e 0x2cce40a8011001a 0x2cca59ac4650ec1) (w 0x2741434b33800e 0x2ce61548284966f 0xa2259dc2a30509 0xa1a59ec2871282))) (q (q (w 0x7bc2ee4b3f8552 0x29462628a509683 0x2cca5a1c4130c3d 0x57c0c44b33902a) (w 0x86c1004b4581d2 0x2d260f78280968f 0x61c0c4826300f5 0x23fc297878e9697)) (q (w 0x75c13b4b4d865e 0x2aee55d86ae969f 0x25d64ba8ab712f1 0x2ade2788b1309f1) (w 0x2c4e2f181d7061d 0x2d460e482a3123d 0x6e25a9c95509f1 0x18a43654b5581ae))))) (q (q (q (q (w 0x13d41fc83e496af 0x2d6e2538b5989f6 0x2bea5aec24b1269 0x10742ac4b5f853a) (w 0x2d8e0fb832296c3 0x2d960db81b50511 0x176c2f1821b03f9 0x2d365a6881096cf)) (q (w 0xc7a5b4c3e10bc5 0x7fc0e5821705b6 0x2d4c27d4b6b9486 0x78c0ed893496db) (w 0x2dbe491888e83b7 0x24d25b8c2bb0615 0x13e25b9c3af0b72 0x1c9a5bac40507f6))) (q (q (w 0xc42f14b7789fa 0x19ec3514b79805e 0x2df61488afa96f7 0x17725bfc4550c85) (w 0xe1c1b34b818bf6 0x75c4b842b38566 0x25c6134800c870f 0x19925c1c4d30d65)) (q (w 0xf5c2284b858b5e 0x2e262338644970f 0x9da5c5c099032d 0x119c3b64b8d83c2) (w 0x2e4608584e2971f 0x2e4e417814d0f6d 0x1c0a5cac38306cd 0x1cba381c2350dba)))) (q (q (q (w 0x2e5e445800d000e 0x20ac00680070f8d 0x6dc0da82809733 0x2e6e0ea800d000e) (w 0xa1414080611525 0x2e660088b989527 0x2e761bc86bd05b1 0x24c25cdc0111735)) (q (w 0x193c32a8b9f8872 0xbac18983529743 0x270c1f14353842e 0x87410b82809747) (w 0x2e9e1e885e2974b 0x1dea241c3cb0905 0x1e325d4c7bb0a32 0x18325d5c8730a32))) (q (q (w 0x24cc32a4bad96ea 0x2ec6209844e975f 0xc925d9c4a916b1 0x11942cb4bb583ea) (w 0x15842b987ac976f 0x2eee33d88709773 0x162a5b6c6bd16d9 0x2e725dec5a51306)) (q (w 0x205a5dfc37901ae 0xddc1444bc18b5e 0x2f1621f807a9787 0x162a21dc43b0b4d) (w 0x24a25e3c3c5078e 0x272c08e49299772 0x7e414349cb89ea 0x16d42ee4bc996f2)))))) (q (q (q (q (q (w 0x11ec1e74bcb8d7a 0xcc1434bcd88ea 0x10144fa4bcf805a 0x27da5e8c6b10d66) (w 0x2f4434984cf078e 0xb8c2138a2c93ef 0x1b2431f824f041a 0x120a516c6410d96)) (q (w 0x9ec18e4483878e 0xa1c031824297a7 0x87410b81c9174a 0x2f5e2f3864097ab) (w 0x2b825ecc0410279 0x2442570c2df0186 0x2f6e1e383bf1266 0x13c25eec5fb0c9d))) (q (q (w 0x24cc2d04bdf8baa 0x2f8e22a859697c3 0xf3a5f2c22f0c35 0x141f24be788fa) (w 0x183a5f4c4b11596 0x2fae3568223080a 0x12b2301c6030bb9 0x174a5f6c3e3000a)) (q (w 0x14343c24bef8b5e 0x14343c14bf19066 0xdc55b4bf3903a 0x744132891e97eb) (w 0x1414286878e97ef 0x1e6c283887e97f3 0x14643c54bf997f2 0x37c16d4bfb90b2)))) (q (q (q (w 0x19c6178867117fb 0x12125ffc3d70ba1 0xf92242c3c70796 0x2192600c4b1078e) (w 0xc725fccbf917f6 0x1efc4774bfb85e2 0x13c41fd89c89807 0x301e0318280980b)) (q (w 0xc8c18e80d705b5 0x302e1f284f89813 0xa1a27bc3e509ed 0x266c4794c07980e) (w 0x86c1434c0d878a 0x181c5d04c0f843e 0x304e23188189823 0x51260ac96d0b51))) (q (q (w 0x23436f4c1781da 0xd3460b4c198e46 0xf2c2a04c1b8a7a 0xedc2da4c1d878a) (w 0x13ae2758a508b6b 0x18ca02fc05f0869 0x170c4fa44358b8a 0x10c61d984308c67)) (q (w 0x21124fac3951689 0x46c5da48458022 0x28ce1ff8a3294a3 0x2c025a2c52b1469) (w 0x6cc5b94b018792 0x255e1d6895696e7 0x1c0a3a6c5bf0e99 0x248c5e84703835e))))) (q (q (q (q (w 0x2f460e48c10976b 0x268a608c1d31835 0x16f455749a383a2 0x76e0d681da955f) (w 0x48a51bc5bb146d 0x2112090c121000a 0x1afc5b6412383aa 0x2d460e88b50908b)) (q (w 0x2e625b6c3810745 0xb455c4b999056 0x306e0fa8a429573 0x173a60fc2a9175d) (w 0x175c5a34c218b5e 0x11943ac4c23806e 0x301c12e8242984b 0xb404f4c278502))) (q (q (w 0x30ae1e289309853 0x30b603e81d7050d 0x193a617c5e51741 0x247a618c5c30b8a) (w 0xa1a619c1f703da 0xc8a61acc07013e 0x30ac3064c37805a 0x30ae0fb8bb48c1b)) (q (w 0x270c3074c398646 0x158c3b5460f8bba 0x30f61eb89149877 0xf1c1e584c71549) (w 0x2bce57985f6954b 0xc7a61fc5fb0d61 0x226a620c6b105e2 0x2d92621c8930bce)))) (q (q (q (w 0x443a24c458022 0x311e4478007001a 0x218a5d1cba30bc5 0xf5c4494c498cf6) (w 0x17861f185e09897 0x313632684411471 0x30a2627c0d502d9 0x11a614c287180e)) (q (w 0x45c18f44098812 0x314e247866298a3 0x25b262ac4730cad 0x19ec4454c578b06) (w 0x19ec5cb4c59911e 0x1c00680110e8a 0x440dd4c5998b2 0x316e2e08007001a))) (q (q (w 0x6d262ec2c70245 0x13243494c5f8022 0x318e233877698c3 0x21c2632c67b112d) (w 0x296a633c7b90ad2 0x6bc02b8c698496 0x3c607882fe98d7 0x2032636c67b1039)) (q (w 0x179c3514bf397e6 0x52c0a486de98df 0x31c607d86de8293 0x31ce1ca82c706f1) (w 0x7c463acc5d063d 0x1ad43914c778066 0x31ee11b828098f3 0x1ada61bc02f186d))))))) (q (q (q (q (q (q (w 0xa22200c40107fe 0x18bc3294c7d83ea 0x31ce0b18c7298ff 0xb3c1bc80d5063d) (w 0x18363068ba09903 0xc72641c119063d 0x7cc62e4c8583ee 0x2a4a643c31f0646)) (q (w 0xf5c2e94c8982d2 0x2b761eb8adc9917 0x1ac4646cb030d6d 0x324615d830c991f) (w 0x6da649c1ed0645 0xc7264ac011000e 0x5343d64c978592 0x326e0ca88cf1933))) (q (q (w 0x17e2511c5fb1445 0x16bc4364a9d953a 0x327e2098866993b 0x1e2a64cc15b1931) (w 0x13d2650c10b01fa 0x2c743c24ca381ee 0x2c743cc4ca5904e 0x245fa4b1d90fa)) (q (w 0x90c1424bf58006 0x1e92653c003005e 0x3fc4114ca9829e 0x3fc4064cab8f0a) (w 0x52656cca10f06 0x1c38b4caf801a 0x32c6441800d0022 0x27525cbc011172d)))) (q (q (q (w 0x101444e4cb38562 0x2642294cb587f6 0x32e6085830e996f 0x9dc139804f16b9) (w 0x32f60a68a989977 0xe8a46ec4cf11b9 0x26413b4cbf8526 0x330e19783a09983)) (q (w 0x16fc10382e50381 0x44408a81b6998b 0x331e2678690822b 0x6240c280750b09) (w 0x171c2e186ae9993 0x18c02c89709997 0x25c60e7897280b3 0x1c824b9c46712c1))) (q (q (w 0xe3c5204ccd8ad6 0x333e61b88ee9483 0x1d3a493c469124d 0x118c4b04cd18d6a) (w 0x15bc2b5872299a7 0xb94668868899ab 0x335e52086ca99a3 0x333266cc5151371)) (q (w 0xc45d14ccd8ade 0x1fd266dc5e3050e 0x19646044cdd8526 0x33861f886a099bf) (w 0x338e2ed83f713d5 0x183a672c02103d1 0x2e8a607c5dd181e 0x23ba673c5e3006a))))) (q (q (q (q (w 0x1bdc0f44ce982be 0x26c48c4ceb8db2 0x33be4ff859299db 0xe8466c86e119aa) (w 0x12dc24c4cf19646 0x33d60ab86d099e7 0x180a67bc53b0d65 0x9745d0460383de)) (q (w 0x188c30d4cf997ba 0x33f623f865299f7 0x16aa67fc6210ed2 0x16045e64d018ab6) (w 0x266c681c5a90b4a 0x1cb424b4d0594ae 0x199433486ef0d02 0xda4116815302b6))) (q (q (w 0x65a683c383172a 0x2dcc0838311003a 0x341c119822d02a6 0x1f3c42d8b9506d2) (w 0x2a9a684c2bb0706 0xc140c94d0b8cf2 0x56c5828d0d86d2 0xe0c40686bb10ae)) (q (w 0x34460ad83689a1f 0x2c1419683291a11 0x208c4068d0f10c6 0x2e2614e8b889a13) (w 0xc42687c4650b29 0x292c4994d1383ae 0xdac03e8b1a9a2b 0x1f41434b1b832a)))) (q (q (q (w 0x346666681c09a2f 0x346e03e81d704fd 0x34760d0853b027d 0x215a68fc1070da1) (w 0x348e0ad8d218d76 0x31e2692c3270741 0xbc5a34d2788d2 0x34a61af830c968f)) (q (w 0x1b624e0c5631381 0x8146754d2b8dee 0x142633c850899d7 0x16aa696c605175d) (w 0x14c42d24d2f979a 0x14cc5e64d3195f2 0x1652699c5a50b4e 0x41c0cb4d358ac6))) (q (q (w 0x34e61c18d249a6f 0x2e8435b84cf1345 0x20dc4308907187e 0xa4c57d49a390be) (w 0x1b4e31086d29a77 0x173c2e983ed0bf1 0x249421e83ce9a7b 0x6441884d3f8ca6)) (q (w 0x54c67a4d4184f2 0x7646a1c6d919eb 0xacc6a0838903be 0x347a0efc36d06ce) (w 0x14542c84d1f8206 0x35062b086cc8b23 0x23ca6a2c22f06cd 0x160c4b74d4792de)))))) (q (q (q (q (q (w 0x27ba6a4c5a70b52 0x23436e4d4b95fa 0xfc42fb408d8126 0x93c12986430c82) (w 0x34fe2668d3e9a9b 0x34826a7cb051045 0xe0c42c8cef0ac2 0x2cc2677c8651046)) (q (w 0x33bc6a74d51999a 0x1454670859699df 0x1b2c12886e119aa 0x20d41c184d915f6) (w 0x208c42c87cf10b6 0x33bc624886310ca 0x21946a7833d0672 0x33be0ad8b1a99c3))) (q (q (w 0xe0c57d828b1046 0x354e6908d4f9046 0x1b743858a55053d 0x2c9431481c10dda) (w 0x1ccc28e46ed8d9e 0x18bc545451d8de2 0x2f9a385c6530caa 0x2a2e385873388ee)) (q (w 0x1b4e35886d30cad 0x1fd404c88cf1a41 0x1f425f3c8231aa6 0x1c22690c2ad0556) (w 0x1c261b58367018e 0x208c6a9c38314f9 0x29b64fc8a6c9aab 0x34f41f68ccd0e8d)))) (q (q (q (w 0x355e2d78bef0b9e 0x30246038c97199d 0x29b46ab81d7050e 0x2bec193820d1346) (w 0x216c41a8d550742 0x1a5c411838310b2 0x1fd45f3886319c2 0x208a536c6351a12)) (q (w 0x2bec4114c979a72 0x301c5e78b54999f 0x35560fb8b63063a 0xd8c36586831a0d) (w 0x16bc67d8b1b06c7 0x216c64b8d5510be 0x208c1c188370f9e 0x2f9c68487f510c6))) (q (q (w 0x333c14d828b0c46 0x33ea536ca6d10c2 0x32cc6a24be78b5e 0xa2c5e889a30b92) (w 0xe0c4308c9715f6 0x208c1358d0919c2 0x29b44118d3b14da 0x2ed417889f694db)) (q (w 0x32ce2d78668992f 0x333e60382430501 0x279a670c10f11dd 0x75c2e849e78446) (w 0x17f423e86549a0f 0x35660cd818a9aaf 0x34f26adc5af0c3d 0x357e3708d5d8e92))))) (q (q (q (q (w 0x208c35d8cef10ad 0x70451b8a0499df 0x2bc433186290972 0x312426c85af0d96) (w 0xe8419e8cef10c6 0x217c57d828b1646 0xe0c3e7885b106a 0x3552502c8651046)) (q (w 0x2bec1d0828b064e 0x20dc5028cef8706 0x28163fa8d091046 0x208a6b0c15b1355) (w 0xe0c1b54d239a46 0x348c6b2c22f1ac7 0x1b2a691ca051046 0x2bec145829119fe))) (q (q (w 0x348c6248d3b10c2 0x2194411838314da 0xa2c58d4a05940a 0x353c42b4b1b95f6) (w 0xe0c0ad836a99ff 0x33fc6b087f49a47 0x287a67fc82310ae 0x194c3698c270bca)) (q (w 0x2241ea84508da7 0x12d43b48af10e6a 0x1154499847f0dda 0x216c41a86350da6) (w 0x29b42c687cf10ba 0x834193828b140a 0x217c57d83830742 0x20dc68487f519de)))) (q (q (q (w 0xd8c67d46d39046 0x16bc36988610c46 0xe84677820d10be 0x54c0ab814d15f6) (w 0xe0c41b87cf10b6 0x1aec43185471046 0x2c6c6848cff0fea 0xd8e3fa88230706)) (q (w 0x194c2d7862117c9 0xc9c430847f1346 0xe8414582930ed2 0x29b44318afb16fa) (w 0x1aec50288230706 0x2cc21b1ccff06c6 0x7b460446d3811a 0x268e4b785a48ddb))) (q (q (w 0x25ba502c0f70645 0x684699447588ea 0x16044998d48943f 0x2c6e33d87b894db) (w 0x24fa5bec3310f45 0x1f9c1624be5891e 0x33fe2b0887299df 0x2cca699c0890dd5)) (q (w 0x22626a7c395072e 0x26c444c4d67950a 0x1b5c372815c9ad3 0x2ccc30388188daf) (w 0xea41d684e68dcb 0x35b6143817a9ad7 0xa2c03e81d704de 0x6c40638cee9adf)))))))) (q (q (q (q (q (q (q (w 0x35c614c83a499df 0x1740c64d73865a 0x35de19486d89aeb 0x35e604780950dad) (w 0x35ee132825f17b9 0x35f61e9850309c9 0x1dd26bfcb8b02f5 0x11426c0c46508c6)) (q (w 0xa841424d8389ba 0x1d41e74d85846e 0x250c58b87829b0f 0x165c232876a9287) (w 0x3fc5c54b17937a 0x7540068c949b13 0x136e26d8550992b 0x362e008800d02d9))) (q (q (w 0x12dc21180931831 0x15442a98aa1092a 0x158c2ca859307de 0x136c0c94c19829e) (w 0x222c5cb44db8b26 0xa440458274972f 0x1de419887609b1b 0x2b8e0348ae29b1f)) (q (w 0x2e2a6c8c1b50639 0x15843b54d9381ee 0x365e1c987b69b2b 0x36663db814f10dd) (w 0x15b62b8856d0e45 0x13622b8cb4f0645 0x56c26d4b4f8726 0x65c07b85709b37)))) (q (q (q (w 0x367615883688ae3 0x30226cfc14d0329 0xfa45614c0983e6 0x16fc2dd86a09b43) (w 0x75c19383229b47 0xd861b082749b4b 0x369613b8da50749 0x203a6d3c5fb0d6d)) (q (w 0x1c626d4c8570216 0xec42ed4dab82aa 0x108c2a94dad876e 0x33a26d7c55f0b2a) (w 0x140b64ce982c6 0x3064431416d8006 0x216c3e788570f56 0x23246cb4db1906a))) (q (q (w 0x290466a4db38742 0x1c0088cae9b6b 0xc0028172995f 0x36e60ad88069b6f) (w 0x4ea6ddc075030d 0x6e46c84dbd81da 0x366e2b08d9a9b23 0x23aa6dfcb1f19a9)) (q (w 0x370e1a78dc18c0e 0x432554c3471551 0x6b413c410d8dc6 0x3b409f46e3835e) (w 0x371e16f83409b8b 0x25326e4c3f10e99 0x1bdc0f54dcb8526 0xb943654dcd964e))))) (q (q (q (q (w 0x37461eb89e09b9f 0x15422c8c45d0b21 0x1aca51dc5531476 0x1a6e9c34d0d1a) (w 0x256435b4dd5869a 0x375e02786dc92b3 0x1f426ecc8a9030d 0x2df43dd4ddb872a)) (q (w 0x2ccc1988c4696fb 0x26e628189b89667 0x3400380110e71 0x1f4c41c88f6988f) (w 0x212c47b4ddd90d2 0xa26efc7e1110a 0x9945d040298432 0x98c0c342198c9e))) (q (q (w 0x1a3461f42658732 0x378e13080b09bc3 0x1c626f2c67b0cc5 0x31045814de78916) (w 0x15526f4c6b70d62 0x325220cc1590832 0x784610425784ae 0x37b6687876a9bd7)) (q (w 0x1f7a534c41314d1 0x5344964def890e 0x30926f8c8330f76 0x20ba6f9c5971376) (w 0x5343ac4df5845e 0x1c3ea4df78ec6 0x311a6fcc011001a 0xf5c4484c47910e)))) (q (q (q (w 0x37e64358df89bf7 0x1d5a6fec5191065 0x165423287790a32 0x30ec6124dff8b26) (w 0x1dc46574c2588ca 0x30ee49485928ee3 0x37f43c24caf8b1a 0x38062b987ba9bfb)) (q (w 0x22ca701c5611bfd 0x16342c9859508c6 0x219462486cc9c0b 0x13ec01b8b589c0f) (w 0x2eac5db4e098646 0x37fe6ff8e031b2a 0x225a701c4370b09 0x11943bb4e0b88c6))) (q (q (w 0x383e21688969c1b 0x11a423685110e45 0x30260e58c089c23 0x317a707ce0f1131) (w 0x317e00681d5000e 0x13d427d83f90a89 0x15162ff8ba087f3 0x261e01a84ed130d)) (q (w 0x2092709c6bb0f19 0x326c70ac7a5029e 0x19d427a4e17832a 0x3d270cc11718a2) (w 0x314427a813f0996 0xdc0ff40f5822e 0x387604c82749c37 0x387e44b8c651709)))))) (q (q (q (q (q (w 0x1eb2238c47112c1 0x15c2710c9a7116a 0x1afc3c64087810e 0x7cc10f85dc8ae3) (w 0x1e5c28388609c47 0x38964af886e8a0f 0x1ce2713c67b117d 0x38a638b8745129e)) (q (w 0x3312112c2250811 0xf245ed4409835a 0x31061a28c4097b7 0x247a606c3bf1819) (w 0xf244c7491f9862 0x2bce2dd8af2931f 0x296a552c4c51549 0x6bc6344a5b835e))) (q (q (w 0x33161e38d2c98d3 0x3532682c19b1a09 0x6c415c41bd837a 0x1c2e0e8870a8573) (w 0x27da545c1d11515 0x248c64b49f79246 0x30361e48c0c992f 0x33124c7c3ff131d)) (q (w 0x30c469f4cc5877e 0x2a2e1558a8a9a5b 0x224269fc465089d 0x387e44c8d4d9c3e) (w 0x2ae655c803116a5 0x38225a9c25d1929 0x269a5fec31f17fa 0x15a426c4e0981fe)))) (q (q (q (w 0x20942b487a49c57 0x38be2ad8a1e9c5b 0x38c62d2853315f1 0x13944e383d710d9) (w 0x38d63118bd69c67 0x20d271bc467170d 0xb3c0dc4d6b9ad6 0x38ee0fb860e9c73)) (q (w 0x208e4118505104d 0x310a400c0011001 0x1eea71ec6a7085a 0x21943cd88331c12) (w 0x390671d817a9c7f 0x390e0fb89131aa9 0x183448f4e4582f6 0x1b2c2b48b1a8c1b))) (q (q (w 0x2c6e3658bbb0d9e 0x1ed25ddce3d1c1d 0x217c41687951c12 0x391e34287229c7b) (w 0x392641389bb0f49 0x392e4de86bb10dd 0x333a5fbcbf70c19 0x2e843068e4d8436)) (q (w 0xec41e18a029c9f 0x2a461e88a909407 0x17ae2f585e911ed 0x1eba47bc05714b5) (w 0x38b426c4ba99752 0x1bb60e586ec9c5b 0xda2557caaf1459 0x2aca728c38b029a))))) (q (q (q (q (w 0x2fd41924ab389fa 0x15e45ed83ce9ca7 0x1c422145778aee 0x37462d78dd080e3) (w 0x2264430850510f5 0x208e41188329cab 0x269c2d780f715d5 0x2bae27e8ba90f32)) (q (w 0x174a72bc0f71365 0xf443348387870e 0x396627a84f9090e 0x325272dc2cf1905) (w 0xed45014e5d846e 0x16bc72c4a03877e 0x20b471388309cbf 0x7b46034e61905e))) (q (q (w 0x39961698c829cc7 0x22cc3cc85e716f5 0x399e5dd8519115e 0x69237ac1190de9) (w 0x39a605c80b500da 0x1e62735c09904f1 0xcfc3cb87951c4e 0x20bc53b87969c4f)) (q (w 0x389c7334e6d95ce 0x4644bd4e278b1a 0x188c5164e6f859e 0x22cc45288a70f22) (w 0x1a7428c850f115e 0x16347338e270d3e 0x389e7368a2d8d7a 0x1c8c57d8b230d69)))) (q (q (q (w 0x1e443be8787124e 0x14546fe88b31162 0x28b471385190a1e 0x1b46ac48b18b1a) (w 0x26f435f886e9167 0x2cc41d14a2d95ce 0x33546668a411ab3 0x45c6014e278b26)) (q (w 0x39b663c8bd69ccf 0x249c3f2884f1126 0x16fc34c867b0c46 0x277a738c5150a1e) (w 0x217c2f38e738c46 0x39ce6218e729ceb 0xe9435a8cd5158d 0x16e41588c51064e))) (q (q (w 0x198c33381b3075e 0x45c27a84871ce6 0x13f45918e711cea 0x397a738c5150a0a) (w 0x121c4a34e5f822e 0x225c72a811709ea 0x13f4738889118ca 0x1af4458858d145a)) (q (w 0x28dc12883a2945b 0x15bc2b586a10d96 0x1f845dd84d90672 0x225c63288911096) (w 0x28b47308ae70706 0xe841c188309cab 0x290a730c69d0cf6 0x22c2739c32501be))))))) (q (q (q (q (q (q (w 0x225a738ce551ce2 0x75c738889117de 0x13d427c83d11ce6 0x13f42828363022e) (w 0x395651688b11caa 0x66c04d806d016d 0x39545738e4a9ce3 0xc8c35a8a749c97)) (q (w 0x249c2dc81d70e46 0x229445385cd122a 0x257a453cb230bce 0x21b41c189278ac2) (w 0x145428788a7105a 0x45c27e84f907a2 0x13d4252850506c6 0x13f42828363022e))) (q (q (w 0x22c45168e551c96 0x1b3c30885cc914f 0x15844c48d410d32 0x2244417886f0706) (w 0x121c25283d1114e 0xd8c08b84f509f2 0x395472584fd0a0a 0x1e62308c8b1145a)) (q (w 0x1e1c3bd878d1832 0x224a453c7910efa 0x22043da886d1832 0x3382458c7dd108e) (w 0xcfc3cc4a2d822e 0x338614988d29833 0x392e071819b0275 0x13f428284f506c5)))) (q (q (q (w 0x354516877e9cab 0x37f445a8baa9ceb 0x64a73bc0f7022e 0x399c3bf4e7981ee) (w 0x399e0cd81848eff 0x70c0e3812706b1 0x135c501877f1b22 0x4fc49e813a9b23)) (q (w 0x70400d8dd6927b 0x22641498cd29baf 0x2262402c611100a 0x21ca73dc6110fde) (w 0x39ee3088e7b0d7e 0x11b425b82df18f1 0xe842c98daf06d2 0x2db40a88d351382))) (q (q (w 0x17aa0a8c3810ac6 0x26c4322855f0aba 0xe8c1bf837d08c6 0x225444688530fd2) (w 0x21cc73d88331132 0x2a7c50d45eb8c22 0x27064d8855d1372 0xf9447183fd0169)) (q (w 0x13f44e0836309f2 0x233c07b801b15ce 0x1de404d806d116e 0x1eec2f5828b053a) (w 0x214c3f4887302a2 0x39ec4198805111a 0x5463088899112a 0x1ad41fecdcf0741))))) (q (q (q (q (w 0x1c8c57d83830c46 0x12f44dc83d70df6 0x36fa2f5cae71362 0x64c3cd80950a2e) (w 0x1fa407b8117032e 0x632471c88d10a6 0xc7c5fe82ed05de 0xe8419388e30d76)) (q (w 0x1b42ad88330706 0xd8c57d829d0ef2 0x2b9c4d88e010bd6 0x223442987e902a2) (w 0x39ec4198899112a 0x17ac43248e38c22 0x225444688530fd2 0x184473d88331132))) (q (q (w 0x164c55985508bd7 0xbd409b83589373 0x1fcc19280e103da 0x46416984a91cca) (w 0xf9c04a840e826f 0xf441f284511146 0x13f425e88731596 0x2b9c4d884a70942)) (q (w 0x46409b8b5908c6 0x238c3a280bd0bd6 0x22343f4858d100a 0x26e2169c6111132) (w 0x26c22f5c19301ee 0x5ac3dd88730ac6 0xb4c308889902c6 0x11b428185968ac7)))) (q (q (q (w 0xa5c14d8dc6900b 0xda407b88c09147 0xe04460c1930742 0x5440b288330f76) (w 0xb4c0a386110ac6 0x136e26d886482a3 0xdb4247837d0585 0x144027855506d6)) (q (w 0x1c8439187110dbe 0x136c46781090aba 0x21946d78805116e 0x51c44688530fd2) (w 0xb0e4398833017a 0xb0a26dc8dd0ced 0x35444c830116b2 0xb4c0a8874501ba))) (q (q (w 0x228a161c6111cf6 0x2db41d08369024e 0x20cc3dd83811c7e 0x39ec161816116b2) (w 0x5443a280d501ba 0x51c30888990602 0x1314605415185a6 0x2842161c4b1078e)) (q (w 0x1b2433284950852 0x381c624838f1512 0xb4e431885b106a 0x218c2d7856113e6) (w 0x1414287851510be 0xd6c18084c5937a 0x2842308c6bd0ac7 0x199433185ed0196)))))) (q (q (q (q (q (w 0x2c8c2b5867b0d42 0xc042d7859315e2 0x21b4434883906b6 0x184443888570a0a) (w 0x397c3dc46118d7a 0x14640a788a7100b 0x2ee42c985eb09fa 0x1ed2451c17b1162)) (q (w 0x14640a7877b100a 0x2ee42c985eb09fa 0xc9c04348058c22 0x3962043c29106ae) (w 0x229e27e85af1b26 0x132c1cb84c70319 0x13d45548c5d0962 0x1b408b819b12f6))) (q (q (w 0x222c3bb87991163 0x22c43b948b78016 0x22dc4538883115e 0x26f427e8519010e) (w 0x1844005858d02f6 0x26c59c4087900a 0x7b4151800c914f 0x1e4c03e8289050a)) (q (w 0x22c607b8117032e 0x22c427a8c0109f1 0x5444de84fd0a32 0x8f463986110016) (w 0x21e35e8805010e 0x3dc72c895516b1 0x16bc43688711716 0x21c43688710016)))) (q (q (q (w 0x24a45a748058c22 0x15ac24b48b18f5a 0xdec38884d90e4a 0xac406583790582) (w 0x19ec1ad86650cc6 0x8f41808b230b5e 0x135c43888050fee 0x1af4043886d0c22)) (q (w 0x217c2d782d2810f 0x1654282850f0a2a 0xb4e2c689290b26 0x32ca308ce6f1b21) (w 0x18442b147f7891e 0x246a402c0870b1a 0x13f427c83a50516 0x396c1938119137a))) (q (q (w 0x4642cd81ed175a 0x163440285631b22 0x158e35e808702a2 0x1a8419e85ed1c4d) (w 0x201633d842d1646 0x1a8433285ed1421 0x2bc433d8b230ad6 0x20e41ad83010b26)) (q (w 0x21b42d780bd10d2 0x215c5168e58916f 0x22dc27e85051756 0x1f5443688710b5e) (w 0x21e35e8563010e 0x158e4e38c4b09c9 0x2d6245bc0f71afd 0x237673b82c38586))))) (q (q (q (q (w 0x1f12471c33d1ae1 0x27060d781b106da 0x26e2508c5051379 0x37bc27a4a8982b6) (w 0x13f44118117153f 0x16342b089bd194a 0x158473b8a889553 0x2aa45088363137a)) (q (w 0xa9c7314a11810e 0x2aa66b0817a9513 0x3642559c23306d5 0x94451b4137826e) (w 0x2bec59186a10d96 0x109c2b5867b0706 0x20e45a7c5970b26 0x21c4412886d0fa6))) (q (q (w 0x30061b1850517fb 0x312e15381ed0501 0x2c8c26c85151aa1 0x31ce1c1880515f6) (w 0x14542b7833d1bb9 0xe8436582510a1e 0x2bec5a78b2309b2 0x1f4c41c867b0706)) (q (w 0x2844438882510da 0x1c946d04c79810e 0x2c8c1478b311c4e 0x165c2c98afb0ad6) (w 0x1f4c43488390a0a 0x1742392c659104a 0x20e451b8ddd07d2 0x39c43b54cb38fa6)))) (q (q (q (w 0x301c0eb8cb3052a 0x1f5269ac28b08aa 0xcf43c68d35118a 0x2c8c1d08a07064e) (w 0x2bec494856f0ad6 0xe0c2c685930b2e 0x1414392817b118b 0x1c96412886d06c6)) (q (w 0xa3c384826d1965 0x2c8c2b583a1051a 0x109c434838315f6 0x196418085930b2e) (w 0x33343664a0790da 0x2c8c1d08b310d3a 0x32ce28a838315f6 0x21a441c817b140e))) (q (q (w 0x1942503c8250fa6 0x13e45d6862111ca 0xa2c34e8e770d96 0x231457d83a109fa) (w 0x281c09b8a890706 0x21b44128c790e4a 0x5442c680871422 0x213c3f28cf0810f)) (q (w 0x1f9471341378cf6 0x24e43654651909e 0x1afc04348c58d42 0x1e1c3be8c7291cb) (w 0x2c8c6a849398f32 0x28463ee882d15f6 0xe0c41689471061 0x32ca5d6ce610d9a)))))))))) (q (q (q (q (w 0x20c4444884f0fca 0xebc2dc8a1098e7 0x2eb46398663128e 0x2daa508c5151cc2) (w 0x5ec2ac88ab1b26 0x1942455c5930ab6 0x10cc19e867b07ce 0x17942e186a70d42)) (q (w 0x11544558b230ff2 0x21c0a885971b46 0x24e2328c8e502f6 0x45c6fe88af0f22) (w 0x14641b186f516d6 0x5ec32884fd0a0a 0x194647280870b1a 0x193466a862119ad))) (q (q (w 0x6c42f283f1075e 0x24fc3508663067a 0x368c22a867b085a 0x231412381369157) (w 0xe84145833d1c9e 0x22ac418838315f6 0x164c2ad8559090e 0x4de6d1859708aa)) (q (w 0x335430e822d0dc1 0xf9c418884f0fca 0x10cc19e86c30cf6 0x17942e186a70d42) (w 0x368c09b840d0ff2 0x164c2cb84551646 0x10ce06f89e2826f 0x21c47281370ca1)))) (q (q (q (w 0x22469f413782a2 0xa2c57d87630ff3 0x1940348b39050a 0x45c6fe48ab881a) (w 0x1b3424383831caa 0x39842828363175a 0x20b45778a949273 0x16e4480871b0b5e)) (q (w 0x247a4f1c663075e 0x2bec365828b0c42 0x121c4f188310706 0x156c2c7856f0ab2) (w 0x143c73088ab1272 0x1bd46c88a890a2a 0x14141b1858d09fa 0x21c4728651026e))) (q (w 0x1a64331413782a2 0x22bc3cc8aeb0b5e 0x194628c858d1bfa 0x21e04386bb026d) (w 0x10e30480430815 0x14146d88e7909e9 0x2ee40bd859309fa 0x9bc14702c6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(20,126455515504777),(21,109412682498185),(33,40047374898444427758836872034806734993),(44,584376614251204040031361687691),(47,111611974123661),(53,61057026490673648194666635),(56,71334740861516989502693515),(67,74961887142624318423244897),(70,14942159963120948363279),(103,544757697290793403921059741836),(115,64383048328715367900954771),(120,4949432886693967323635782427803794),(122,65289927187904618030137497),(134,118477903405421912725274630),(138,7932973744041330139274),(144,117659959230615),(145,1026919683100868776),(155,4908882929416338064158246516498529),(164,15089733908563463725062),(168,9150666050926625734753),(182,119857237680263),(183,119859250954395),(184,819735405792378934),(189,1425454),(213,80273610948643),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,13282196227155414196269),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(237,2089335797133173826439968242941962),(239,247607957310063222529385119778),(243,2271877479334687806636249575604240),(244,10847144907794660253702),(245,10847144912192706764806),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,1121523865060548665),(261,14563418204),(268,132506721951920),(274,128103306305670),(282,10994520702001000833034),(287,102266259734699),(288,95669055742090),(289,102266125508746),(290,102266259726474),(298,5838684185),(299,1026919682966642856),(306,544750745893543643508466991252),(345,32439284441130),(348,2028404386284037923462673126735878),(352,11289668611578937106450),(353,73148498570861897797746822),(354,11289920815357093109778),(361,2765621836168703711978478408303025584129654838),(362,837769598330101906),(363,1089973376620331187),(364,1089971177462849682),(365,1089973376486105234),(397,828762947891413043),(416,614054529363309102598229131288),(425,136351858450599),(426,136351858475160),(427,3758481425),(432,2250768515762013560846),(433,14362820694),(451,6752183927553227538483),(463,299615645351229325294250197026),(467,80273610948675),(478,14794739153262386675778),(494,12027736550504451858438),(497,117661167575174),(498,126457260597382),(506,127558852821063),(508,74961665925842512922214550),(510,7248248885),(512,136903225057464),(516,1819518574713471015),(519,247615514018863101733507317766),(522,1121520016703504534),(524,6107578379),(526,13691871370),(527,14631395466),(534,66528171720760),(536,1026942225639629000),(537,116010826260627),(538,15906611372),(541,1013430876196044941),(568,62128916922385),(570,75264044999737504878313617),(577,123159598211216),(578,131955691233424),(587,12470404365078758055954),(588,12470512451469814947858),(589,12470512453668838203410),(597,1089990970954121427),(598,981902380739747986),(599,1089988771796639890),(600,1089990970819895442),(601,1089990970954113170),(610,5030636814205758768485582061912118),(620,66528171753532),(621,74962366951659658565591218),(624,517963990832963654),(629,119861331779735),(633,972895731106103367),(635,69521204589670402100478086),(643,8855401009271242760281),(644,134704335314994),(654,2434136767347830231678982132613144),(657,118211795427475),(670,9187505488733100589209),(674,1085494515601866921),(689,8929260009623403552790),(694,123314123386407213708361757),(696,102814538481688),(699,72846304054487886520344770),(702,8412710713539151020189),(707,123160135155868),(708,136905573990569),(712,66526963793993),(717,842273746773524627),(728,194621209362531),(729,118210788769875),(730,1982691),(752,70126220897290829648224390),(757,968327252373364762),(759,544992186337779753),(762,13282160193960348811304),(763,13282196222757367775272),(764,13282196226605859799080),(769,1121523315976298665),(773,1080992019110232232),(774,9150670554525783654568),(775,9150666051479267508390),(776,5030607101831464380710048117112966),(792,16108069036),(793,1080992019110232231),(797,968376736504135827),(808,337600321797930028738406542606886293413970),(815,517964540253012019),(824,134704335896755),(835,2434178864865468816020628893401122),(836,13724918087124272185396),(840,136355885498580),(841,134706416484532),(842,136355885252788),(858,15089945614031377539106),(872,14351864145614343323654),(873,247607957051781782249547120655),(874,14499438098204019736582),(875,1825580289944514897476308764278790),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3154403342),(882,75264229273503114548084790),(883,3318043),(884,3350811),(885,5838921742),(886,8929061902373466005673),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187043),(890,986407080079843475),(891,3186983),(893,6241755206),(895,3186987),(897,163425616307353245215308726278),(898,3350827),(900,2312442300960211771139970346336296),(901,75264524556531677361733805),(902,3186995),(905,3350835),(906,783706608773414958),(907,1035908187906162790),(908,2028448957264014187361744988487686),(909,3187015),(910,14647165200672710262850),(911,3285353),(912,14942313105852063088706),(913,15052993570294320398402),(914,40379965865982201046438857667838222426),(915,118761685434439),(917,3187027),(919,1089951383434608754),(921,8892357580805304238225),(922,2028478672963555933725056765018140),(924,1080944184179867760),(925,702641815480746012),(930,1116972981198831736),(933,68010231737543660301041803),(934,297140974714950986839901093940),(936,1884387),(937,136355079839911),(938,122408203798455938494070850),(942,409875400350056518),(943,2434171435411844410366175868420162),(952,810742502202146832),(959,64986514970218716728049688),(960,1121529912375042229),(975,56630956449872),(990,53199119357155448965939336),(991,7932924192900087103622),(993,1117010367546572857),(995,837749804301860922),(997,7584153680),(998,1085489020191482032),(1000,963869287847886934),(1002,981864992377716826),(1004,1008886590141939808),(1007,6174761042),(1009,6174761019),(1011,11326598117525976858630),(1013,837771247530205330),(1015,7584096347),(1017,1094493471136735379),(1019,517970588104056882),(1020,6510166033),(1021,1085495067505270953),(1022,50033618018359),(1023,9150634522432981614804),(1024,1338782651207984607975840436797446),(1026,2454456319384417399549834159317026),(1041,9150593984536695742522),(1058,968382784086392978),(1102,1094495120471548102),(1103,14026547292),(1104,62128917135430),(1105,40213812366509388683059800698321117275),(1106,6980165699),(1107,1085463728873414795),(1108,1026942225639678146),(1110,9150621011627119288416),(1112,8265123215510673973338),(1113,66497856761726133561598091),(1114,6107389974),(1115,1425559),(1116,7583760401),(1117,1008908577555570715),(1118,8412692696941886718105),(1119,544999334170386520),(1120,100609340956698),(1121,74962256293719262832951494),(1122,72845455270016133605556284),(1123,463901001410535466),(1124,7583760431),(1125,1080949679992578107),(1126,981870486714015800),(1127,6107389966),(1128,32438814629902),(1129,544997683829014576),(1130,282280554095039643588122443794),(1131,66524144877606),(1132,9187564043217656315964),(1133,3959881776),(1134,337600321797937465144461391364354604802137),(1135,132506722082992),(1136,109962371203209),(1137,8120508433),(1139,544999333566062641),(1140,1044962122311065775),(1141,1121523864993988761),(1142,1121523865665077401),(1143,963850593868234838),(1144,55314591967526261657600136),(1145,1085491219751575712),(1146,707150362641645626),(1147,247610677356250354299502420008),(1148,1040432131183337622),(1149,9150593984536427307062),(1150,1121530462063755417),(1151,1117015865104793657),(1152,14315123807345938333762),(1153,66196252509633430609363084),(1154,14430003350),(1155,9187528005075795230806),(1156,463924643125338182),(1157,1040432130981970062),(1158,393245),(1159,1089973374874959933),(1160,132506654998729),(1161,15503745190),(1162,544997684231585830),(1163,1008926173768187931),(1164,842269899086741643),(1165,8892375605098747134086),(1166,972895731307430035),(1167,9150670557827942449320),(1168,1035930179346415643),(1169,16711983288),(1170,132505715417264),(1171,62128917274684),(1172,123159933321309),(1173,32989308641306),(1174,32438747373594),(1175,118761685803158),(1176,15906472108),(1177,8892357587952331268290),(1178,2028404384168011861222355525255174),(1179,247607957051772772851671777286),(1181,32438747447310),(1182,455612715245090992391564951686),(1183,66528171671602),(1184,102266461053066),(1185,136351656902713),(1186,1116994973847191595),(1187,63779392774226),(1188,7584153677),(1189,463924642386993199),(1190,8120623152),(1191,544997684231733304),(1192,103915594293390),(1193,517946946456313882),(1194,1089990971155439762),(1195,282280555275775397087943393298),(1196,9187451427388851503174),(1197,131953073455153),(1198,131951059410991),(1199,7584055356),(1200,7583957040),(1201,8412728729038447247554),(1202,118211594215559),(1203,8412710712439907877058),(1204,1080963428250878096),(1205,74962293209726508034818248),(1206,8412728726839155589314),(1207,9187505493132019597506),(1208,136351858401432),(1209,7583694865),(1210,616567288431679170618536394952),(1211,136903694680169),(1212,75264635363109006095352008),(1213,8486326530506415587462),(1214,1121529363693240532),(1215,8597209675625951494338),(1216,1094477526070509718),(1217,123709555318944),(1218,72846193360509896198996128),(1219,14564253847),(1220,53332421525578),(1221,458781),(1222,1080987620124303517),(1223,136905439715529),(1224,62128917135374),(1225,7584104522),(1226,1121528813870252208),(1227,50583642390587),(1228,2028466291749516060052333485178886),(1229,8412728726838417309849),(1230,1085481867526471705),(1231,6174760989),(1232,1085495068847743184),(1233,75264044999739153810210976),(1234,213009),(1235,3959660566),(1236,53332421459994),(1237,385050),(1238,544997683829080120),(1239,508966138433773641),(1240,7584096348),(1241,180241),(1242,62129655578721),(1243,1085494518957400233),(1244,7932775544971701477402),(1245,6510280733),(1246,6510305368),(1247,1000291823649710299248450928710),(1248,12482535450),(1249,127008761258150),(1250,1013428677374058641),(1251,517963990832963606),(1252,8486475169637500256450),(1253,7969961829223346929810),(1254,74962293182703809416757448),(1255,109413756493959),(1256,616567892894588977933727752392),(1257,1121520017039089872),(1258,8486331036855090659496),(1259,56630755123282),(1260,5838921754),(1261,130307229155533),(1262,32887555829238513381268620384438596216240074268744),(1263,544999334170427496),(1264,544997684231815238),(1266,1121523315976634537),(1267,1040455771153162409),(1268,1121523315976364201),(1269,8560329705974331408578),(1270,127008761233513),(1271,1121530463808970968),(1272,75264118786712700272050370),(1273,6510305360),(1274,8117409665079062012051),(1275,75264561576132708304060583),(1276,16442425404),(1277,132506990280785),(1278,745501),(1279,544986138419888185),(1280,517963990832963609),(1281,1117015867320197303),(1282,101167352037399),(1283,4929195051998747369992743075717210),(1284,891353100192596835057327996998),(1285,5369315345),(1286,1121530461929537689),(1287,47832514355250),(1288,599232499111485678535874068527),(1289,6107578394),(1290,50033618018329),(1291,123709354016928),(1292,6510215197),(1293,508963389251969098),(1294,1121528814205984976),(1295,8412728728487013326993),(1296,102158511920029105136517204),(1297,75264524642109965081100456),(1298,3691380761),(1299,6107578427),(1300,3959881757),(1301,14160715835),(1302,6752197464743073595478),(1303,7785553979),(1304,50033617985565),(1305,1089990971021205705),(1306,8929264583050610270409),(1307,2454431560583041301546289728946210),(1308,132506722107596),(1309,284756435575738605669514952710),(1310,2028456387322249135360833805762570),(1311,15089828501748159987722),(1312,1842027227269890082),(1313,8929061901822569136274),(1314,414381198463688733),(1315,9039931538342447481026),(1316,30790016974873),(1317,9187573055923462873301),(1318,9187573055923462799573),(1319,6107578397),(1320,968374537145409671),(1321,72846082643984215020601369),(1322,56630217678855),(1323,123708816728209),(1324,123616539322239865447612450),(1325,247605539200129040543652315146),(1326,2292159900726768337505962799939599),(1327,12507189738243388162054),(1328,596757225045801650684908077250),(1329,6107562001),(1330,14563418203),(1331,62129655119889),(1332,7584047121),(1333,16617053857906804222980023630287929378),(1334,616566985757479887344309108893),(1335,6174760986),(1336,9187564043226448634064),(1337,50032745603101),(1338,1515568),(1339,8120655897),(1340,132506655072457),(1341,136905574121529),(1342,1450044),(1343,132506722107452),(1344,63227757641747),(1345,63228898762839),(1346,132505111232621),(1347,1085481865580085297),(1348,1085468127255666827),(1349,9187564032778806075537),(1350,7785381917),(1351,66528171745309),(1352,118761684787223),(1353,7158129430352400441490),(1354,12027736550504988753992),(1355,66526292623385),(1356,3691200537),(1357,134697892724818),(1358,2434166482744992868098160277864488),(1359,972895727079096411),(1360,6107144206),(1361,2271889873848535090615370251567138),(1362,1080987619922960528),(1363,7785553980),(1364,11677687867),(1365,127558852821031),(1366,6107562054),(1367,1293597046426616812937545711566062309217730594),(1368,75264524642109967228797122),(1369,32989308469259),(1370,1121515060645560377),(1371,7969961822627082592394),(1372,73148055835457595490033799),(1373,9187568547375831818456),(1374,1121528813870399686),(1375,108807788399861599707005000),(1376,50033282596923),(1377,102158438020457321854566470),(1378,7785554012),(1379,66528171925596),(1380,7674566190327676338225),(1381,8929206035155875692742),(1382,1085494518957547718),(1383,1085494518957662409),(1384,124806583189619),(1385,132505110683753),(1386,1121523315976626377),(1387,9187505488733838868674),(1388,132506990485703),(1389,972895730301067417),(1390,2312449737668461176812097617018914),(1391,123615616849935886723506194),(1392,1378133375638200343),(1393,15906463915),(1394,20106926473090276269509791982956380226),(1395,7584096344),(1396,7584153697),(1398,7785513019),(1400,6577430605),(1401,297137347494716228791800496162),(1402,1040450275608289415),(1403,1040450275608019079),(1404,72846193360509895997669536),(1405,483376),(1406,8560329705974532849858),(1407,75264561580636860640370904),(1408,1121529364297220297),(1409,134706416525492),(1410,483384),(1411,517970588104065111),(1412,118211594469399),(1413,1121523863249158325),(1414,14942200505962955161606),(1415,62129387085872),(1416,74961665777173691131297888),(1417,8523413684425008275478),(1418,1013428126947156118),(1419,119856431898712),(1420,59379802398749),(1421,8929206002164217774140),(1422,8929233021562958790748),(1423,15089733922307694616582),(1424,458805),(1425,991285),(1426,753717),(1427,14315123789751940145186),(1428,14942272563556993163270),(1429,8412728729037172129949),(1430,68917073725758914401157277),(1431,3959857177),(1432,14905419600110645796898),(1433,9150404814659709632569),(1434,819734303528853558),(1435,792729752825897095),(1436,1085463728873414798),(1437,1085463729074946190),(1438,837765749099577482),(1439,1085463728604979342),(1440,1044962122311000233),(1441,6577414186),(1442,9187568546825404866761),(1443,1049465169229701263),(1444,1040428282691272873),(1445,544755278406032920444406988938),(1446,8265118744350733107257),(1447,299616249924842123845324726306),(1448,9150670557827942441133),(1449,1067478468093370536),(1450,873796744135131270),(1451,7785119789),(1452,1035946125889290374),(1453,8486488680432355401862),(1454,16616688737389691836617105506075492358),(1455,7583784977),(1456,8117553796213009236106),(1457,1040432681274695830),(1458,7158124910807975280774),(1459,8523413684433464967302),(1460,1040455773166289031),(1462,3959816221),(1463,15369437304),(1464,517946396499173414),(1465,29922832695026112912244742),(1466,128107534688406),(1467,118207567044679),(1468,127008760782983),(1469,66528171851832),(1470,1116992773615460380),(1471,114906549289008),(1472,1121528813870399654),(1473,1121517817747382456),(1474,63779392774194),(1475,56630687957006),(1476,7584153617),(1477,385046),(1478,463901001410535438),(1479,1008885488952279121),(1480,48384350765111),(1481,1080966175620202523),(1482,3959832618),(1483,1089970077414260850),(1484,837768498281513018),(1485,8412526042313250930856),(1486,56826413423925238221193362),(1487,15906513068),(1488,132506721845420),(1489,1040455773099180166),(1490,101716571013289),(1491,127008760971335),(1492,9150593952648576835612),(1493,9150566928848098377817),(1495,72846340947976033335263408),(1496,6107561998),(1497,8966153565944704819334),(1498,9187577558973266985127),(1499,6510280721),(1500,119857237205085),(1501,74962330121229046781771832),(1502,8302016736649549185180),(1503,56826413423925238221193367),(1504,1035927977571672118),(1505,842269348727054478),(1506,995390085313699978),(1507,121510666248348),(1508,1040455770549117063),(1509,1044962120163614886),(1510,8412728724089973784721),(1511,96768768532615),(1512,136905372336297),(1513,6789226075725338370219),(1514,102266997956777),(1515,544997684567400496),(1516,65289410570967669760229521),(1517,132506655137993),(1518,1121528814205984944),(1519,8597223194671640666322),(1520,72846193360509896266252482),(1521,14026547288),(1522,544998782938046514),(1523,63229502742570),(1524,599232500292505206097327055048),(1525,131957033476281),(1526,8043744303020015943879),(1527,63228831383590),(1528,9150422813659485626426),(1529,9150548930945954291766),(1530,118761685573767),(1531,9150670554526656102568),(1532,1117015867252736089),(1533,1103483076057931942),(1534,599232500292370046423740923992),(1535,57181517570086),(1536,599232500292496182949045870682),(1537,6752183951195412414550),(1538,8597218685024632193218),(1539,96768768655499),(1540,8929264565456276480169),(1541,8486475169636828758150),(1542,1085491218744606873),(1543,74962256293718159898493070),(1544,616555801939071663091001532552),(1545,1080963972637270070),(1546,68917073721255315042222240),(1547,65288783476248604570755208),(1548,1089954680828477497),(1549,73146875099735434166681735),(1550,1008925627905581208),(1551,596757225045819665082477830289),(1552,63228898762790),(1553,128106460790951),(1554,8043483056850581823569),(1555,1067455378080784550),(1556,792729752825946256),(1557,75264635363083714307678375),(1558,96768767614991),(1559,132502963716201),(1560,16175112368),(1561,614091105974070521880817033383),(1562,792729752825888902),(1563,101167351849095),(1564,75264635363083714307678358),(1565,1008926173768196184),(1566,544997684231725094),(1567,1121530463808970936),(1568,1121523862846480534),(1569,9150675058121249792105),(1570,4624869764775942602002249773301894),(1571,1080962878159519856),(1572,1089988765688963158),(1573,1085468127255675049),(1574,132506722107533),(1575,981870491076845706),(1576,968375087236792473),(1577,522480785270988887),(1578,8892393620598513311920),(1579,68917073748281861346967709),(1580,9150675030637351862389),(1581,124806650757288),(1582,8412557571359201657000),(1583,1026919682631073959),(1584,134706416476340),(1585,1089950282312196177),(1586,1090003059340124272),(1587,1089990967061004381),(1588,247606446115881703097323814922),(1589,247610677466957843638193053736),(1590,1116992770998689846),(1591,544999334170386488),(1592,123615100178949695544115210),(1594,68915671629080378624770198),(1595,68915671629080378624761991),(1597,842269899086995622),(1598,824254950485901447),(1599,1085481873164337325),(1600,6936818046012461760659),(1601,968375087236792467),(1602,1040432681274720431),(1603,69823878640316744065187990),(1604,66195846802871445708161179),(1605,56631426211878),(1606,9187582063672540201140),(1607,1121529363692978356),(1608,517946396499173398),(1609,828762948495548566),(1610,1026919682631098536),(1611,75264561576132708304052391),(1612,119857236893723),(1613,119857236893710),(1614,1035947768780972122),(1615,123159932829771),(1616,117657945169943),(1617,118761685925911),(1618,8264979098123574673466),(1619,6862981525173181931655),(1620,837755298705260571),(1621,963872585039691799),(1622,117659959230487),(1623,119857237205080),(1624,1035926881885814886),(1626,1094502817254269129),(1627,4966629423),(1628,47832514355238),(1629,136123914136696357036982884273683326713862),(1630,32439284244505),(1631,7583793199),(1632,3221610534),(1633,4026982425),(1634,9187564041576979701936),(1635,136355885498585),(1636,4543799557155107736773363735101585),(1637,16711983320),(1638,14942313113000029519938),(1639,837766299459616934),(1640,2434178864865948503441732438204450),(1641,7584096304),(1642,15052993577442286829634),(1643,15089959129231527313442),(1644,8120967241),(1645,8523413693229155344550),(1646,963865985352908849),(1647,6863017558368784269427),(1648,544997683829014575),(1649,8560329705974331482306),(1650,10847144907794660253719),(1651,1040455773099180183),(1652,7896048723000072126550),(1653,2069053383298171102396776995635206),(1654,842269899086766219),(1655,282270278373146871828672757766),(1657,12470512453119216607250),(1658,14351864159359312551942),(1659,1121530462734844057),(1660,9187564043776405405867),(1661,7584104490),(1662,1085497267669303441),(1663,1117012562409168989),(1664,1013428677374115933),(1665,68917073725751215135105169),(1666,8412728714190879137937),(1667,91816201084998),(1668,117660227911766),(1669,16442597436),(1670,270248417060904986),(1671,6510313489),(1672,50031806079026),(1673,91812912316438),(1674,616567590700032066023480500418),(1675,96768768655375),(1676,2028481148842970340620963707944994),(1677,792729753093464079),(1678,75263934134590289566924945),(1679,14351864157160289263626),(1680,8892294512816187121750),(1681,6107389994),(1682,1515580),(1683,18777373921608059924081185396179214370),(1684,2250768520160596942870),(1685,10884029392041627942946),(1686,8892326058356624605360),(1687,564568668109027014758045581457),(1688,75264524628598618993475744),(1689,5838921745),(1691,3691102215),(1692,1515579),(1693,7583785007),(1694,108807751488354105707266086),(1696,63778184716348),(1697,2028404386283927211470834052063238),(1698,32989308665903),(1699,616566985757479877998930313376),(1700,75264044999732556069077149),(1701,616567892931491474929736138946),(1702,8929305122037950185522),(1703,6973711533059362496566),(1705,1450043),(1706,8523269561548874842287),(1707,1085494517279621265),(1708,14905419604508893634594),(1709,63228831416362),(1710,123314861323729655803740198),(1711,19940691821695221934719340174572306466),(1712,6107389999),(1713,3959767066),(1714,3959808026),(1715,9150521906047507890285),(1716,1117024657037074524),(1717,14361845782),(1718,96768164479022),(1719,3288653839),(1721,3691323409),(1722,66497856824778177679360139),(1723,117269494108169190139822114),(1724,222849156487367541195838472207),(1725,1121528813870096557),(1726,53332153016342),(1728,131951059804241),(1729,400868200960679950),(1730,842269349196734606),(1731,68916594038347704447410317),(1732,5838856217),(1733,68916815309192502525001883),(1734,3154460689),(1735,1116992772810154000),(1736,74961665925826565708529798),(1737,1237039),(1738,981863890114289680),(1739,131951865233469),(1740,1080983767806246939),(1741,53332421566523),(1742,98410317701146),(1743,3959660558),(1745,8121000024),(1746,824241198402494478),(1747,1121528813870317752),(1748,981902378725490711),(1749,16617195854582279560451134473835200518),(1750,15571148995),(1753,131951864774703),(1754,247617327739620402908436430882),(1755,119859250946183),(1756,837769592356388891),(1757,66498483964537087903039633),(1758,55617266144289887205113992),(1760,9187564034427402395801),(1761,1121528812796190873),(1762,65288783476248604570755222),(1764,2434178864865653283477311055216692),(1765,66528037232687),(1766,16949685320931284633034605010952142854),(1768,544998784414572631),(1769,1121529912375025817),(1770,75264044819568778020069511),(1771,16616688715104353277841031299877453839),(1772,4624926718783162843926515575586956),(1773,64684505060910222651138134),(1775,594245071879327059109264850984),(1776,9187573055923462537397),(1777,71635238106271946609098888),(1778,66528171802706),(1779,156546505898354161178027518096747805097990),(1780,9187568547372878717078),(1781,517971138664914991),(1782,981863890114281562),(1783,14160724059),(1784,1116994972639232047),(1785,85771571437656),(1786,1080966172666880043),(1787,837755302261776400),(1788,981883686357368922),(1789,1080990361923018823),(1791,1117012564557037665),(1793,1008927827197329617),(1794,1117024659184558172),(1796,47832715468825),(1797,1090003058870198353),(1798,1089950282312065105),(1799,9150675063618673508408),(1800,1010193227901060130431339872281),(1801,133600864059416),(1802,981886983817609243),(1803,119859250954254),(1804,8966090515552203628697),(1805,1035937327380496551),(1806,3221610538),(1807,9150675063626592550962),(1808,119857236893718),(1809,1040455771018895529),(1810,1080983763511099452),(1812,614090803520885369427733446712),(1813,544998782937825309),(1814,65893320060420780015976506),(1815,8412728714190610636893),(1816,72846193360509894789431449),(1817,8486484121852985401366),(1818,66528037625904),(1819,508963388580306958),(1820,7158178974346951868550),(1821,74962256293718160435437736),(1822,8486466146491702640742),(1824,74962256293718160435380270),(1825,1040432681274704047),(1826,1040432681274703918),(1827,123314898239734150616121410),(1828,1008908581582078010),(1829,55616380669045303061651592),(1830,8597020504648110669993),(1831,74962293182680717524852908),(1832,3959832605),(1833,7969961814379671502983),(1834,7748470262960195641433),(1835,1237009),(1836,65289927183382873440575586),(1837,968376736571383955),(1838,8412557569709665771688),(1843,56825306493165181198278796),(1844,554660008236408864685138469000),(1845,3154460710),(1846,164715443125929961321696156077905733386274),(1849,8929174493463661822102),(1850,55314075418151553732362264),(1851,614084153875655335481233383513),(1852,1237018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba34cc9bd0fa9 0x1a6634c88ab82be 0x33a442b82d310c5 0xc0430886990a0a) (w 0xb4e1ad80870b1a 0x228c308c8b110e1 0x2c0b181370966 0x4de043858d05a6)) (q (w 0x141472a8e7706c5 0x21b4402887085a7 0x1a664de8da31072 0xb4c1b180dd11b9) (w 0x5ec4e086990a0a 0x4de0438147026e 0x58c169c8a71be5 0x54409b808700ce))) (q (q (w 0x21c447a88b08d33 0x13161ad858d098a 0x1a6426288ab1b21 0x1a66043858d0602) (w 0x2016282890d0f55 0x1e343cc8a8f1751 0xa2c40284f5022e 0x2c03381631526)) (q (w 0x4dc043858d001e 0x201634c851909fa 0x20142628e7509e9 0x141427e80870602) (w 0x1842262c6990a32 0x58c5dc858d0bd6 0x131406e84b30efe 0x51c34c85050a32)))) (q (q (q (w 0x26f460044b3810e 0x45c6ff44c58966 0x229c00584c50586 0x5440438067026e) (w 0x141446e8362826f 0x4de259800b026e 0x131625989bd17f9 0x1dfc73a80dd1ca9)) (q (w 0x1314282851906c6 0x4de04384b3026e 0xe4c259c57309b1 0x5a40b5873b0e5e) (w 0x359472444c582ce 0xb4c0bd46118b1a 0x51c03381650c22 0x1c5c0d58b4e85a7))) (q (q (w 0x6ae3e3872f074e 0x92446a867b1189 0xe8416f828b041a 0xe0c1b483a306d6) (w 0x39242cb84551b46 0x6ac05e81610b1a 0x13140a3830105a6 0xa2c53a80f48357)) (q (w 0x5ec4538a93034e 0x395424386511422 0x280c27e81471cf2 0x19c2c6850506c6) (w 0x14141b186f502ca 0x34e419040f589fa 0x39d40dc81b50f8e 0xd8c50186f501ea))))) (q (q (q (q (w 0x6ac27e85050a32 0x5442c68137098a 0x4de35e80f5810e 0xd8c28289bd0e49) (w 0x281a0d3c13701ea 0x6ae07a8137137a 0x39dc169c5611371 0x281c0d38087028e)) (q (w 0x6ae0d5813701ea 0x39dc1698afb1049 0x229c142828b162e 0x51c6c8806100ce) (w 0x6ac2c681a7010e 0x320a09bc13702a2 0x36c06e87f309b6 0x3d404381a7026e))) (q (q (w 0x21e07a86bb0ea2 0x2d0a06dc4cd1391 0x124c6f340f58b5e 0x69e27e84f4826f) (w 0xa1c144821d1cb9 0xb4e0028ab88357 0x632190c68b13a1 0x4645ad43a781e6)) (q (w 0x136e2938cca898b 0x18461da83b109e1 0x1946145828512b5 0x1a6651c85c31399) (w 0x1c962e185c50c99 0x156239dc3fb07c9 0x30223bfcb3d00ce 0x3545b0480593ce)))) (q (q (q (w 0x4bc08e48a38016 0x223c42a83ce9157 0x183a457c5270a4a 0x299a458c1b50386) (w 0xe4c4af48c5853a 0x23764fc86ae91ab 0x74c0e683511245 0x24e62fd8afc91cb)) (q (w 0x20ba4adc6230c39 0x21824dcc7a511aa 0x2f424e0c7ab11aa 0x17ec2ee89cd842a) (w 0x14a42d249e39446 0x293424f89f093cf 0xd4435b49f18a4e 0x27bc4f285fb0d1e))) (q (q (w 0x131c269867693cb 0x281e59585a49407 0x3ca508c3f709e1 0x37d41b54a2381a6) (w 0x2ae64178d9714cf 0xa2c142817b0526 0x2bbe49687ba95d7 0xe92496c92d0f45)) (q (w 0x276c3298b178516 0x2c5c6034b4f8b3a 0x162c26384f10ea6 0x167439289a1169e) (w 0x2d6e2a88e24969f 0x38825b0cc23156d 0x276c4b54b6b81ee 0x131c339858b0bc6)))))) (q (q (q (q (q (w 0x19ce3928bc709e2 0x2dac403894d1065 0x162c4ed86530516 0x2d541f285d51406) (w 0x2d843398bc7006a 0x1af42ce87251342 0x2bdc3ef87d48bab 0x131c2c589db12d6)) (q (w 0x156c27a84870952 0x194a339c725178e 0x17543394a03984e 0x26446845d58b3a) (w 0x201c5c6882c8ce7 0x27a339c6730132 0xa8c15481a31baa 0xa2c339817b167a))) (q (q (w 0x276c33686530d66 0x29c4303858b1392 0x26845b085d513e2 0x16745e386bd0e4a) (w 0x19e41c186cc8bab 0x176427a8b550cee 0x2fd40da83e50952 0x2f1c2ad8b3d156e)) (q (w 0x2bac4a645d98d7a 0x91464c892d15de 0x175435e85d902f6 0x19ce4fe87a48bb3) (w 0x1af470b492d904a 0xc401684f893e3 0x176403e89f095d7 0x299a2ecc6bd125a)))) (q (q (q (w 0x5ec64c83a30526 0xe0c46e8b61167a 0x1f464d49f18d7a 0x1e924f8c9f114cf) (w 0x27c44cfc825133e 0x1af42ad85d50bb2 0x2d3c4d28d8e8bab 0x326464d809902f6)) (q (w 0x8a43a5858a8bb3 0x272c3a5c36b098e 0xe0c64c85d90342 0x1766533800b0d7a) (w 0x19b427c88ab0d65 0x1c9453889c907ca 0x22ac2ec892c9157 0xc35e859d178e))) (q (q (w 0x2d6a2eac5d50016 0x388407b84f5090e 0xe822ecc3831932 0x156c2ec49cb9286) (w 0x27c604c817a8bb3 0x1af42ea85d91259 0x19d43a983248bab 0x1f522ecc4f509f2)) (q (w 0x394a496c11b0fc6 0x24b427a8c030cea 0x13d233ac7f309ae 0x1f471080f70e96) (w 0x326435e83831936 0x267c2ea855b0cea 0x13d22eac6bd0ab6 0x17545de84c716d6))))) (q (q (q (q (w 0x175635e855b133e 0x24cc3a5c7e310d5 0x65c044876a8fe7 0x299e07b899f916a) (w 0x2bbe40a80fd0f25 0x26ca57bc15b0aa1 0x1e143b18b4f81fa 0x13c25adc19d033e)) (q (w 0x2d862d483f71bde 0x26845958a6716e9 0x16a42ce819f0e4a 0x16762c0855b0fe6) (w 0x3dc27a848715ed 0x2d7c43747f3916a 0x67c3f9c7f30ed6 0x2bde2ea859d0ab6))) (q (q (w 0x16a43f9874b1799 0x16742c0855b15ee 0x395c3b1459d8baa 0x23cc4d0819f16ea) (w 0x20ac59585811266 0x1fce14e89728e97 0x2d840cf88f38ec6 0x2094595874b105e)) (q (w 0x156c2ea859d1056 0x120c701459d8d7a 0xe0c54388da8907 0x38641a585d88bab) (w 0x23fc2ea474b822e 0x25ce0ad85ea8bab 0x37b443345d58baa 0x354c3294a878baa)))) (q (q (q (w 0x30142638585087a 0x26842ad8a8714e2 0x1762543c4830e4a 0xa8c45b45d994ce) (w 0x3426384f90e16 0x18143c08c0507ca 0xc2ec8a710c0e 0x26842ad8a870cea)) (q (w 0x120e2ce84830e4a 0x2e322ecc3831395 0x1f7c407886d0132 0x2ce4329817b0516) (w 0xc575843d0486 0x131c45585851516 0x181460284870952 0x156c0cd85d914e2))) (q (q (w 0x167424185870d7a 0x2ca455c7251342 0x36dc0b98061044a 0xd4417a82f31992) (w 0x19b42c286b3087e 0x181c60284a9098e 0x161c35e85d914e2 0x1c944d0859d0906)) (q (w 0xcc458242259156 0x203c2c3c8730953 0x1f7c6fc45d58baa 0x19b454586b3069a) (w 0x181c6028487098e 0x268411285d514e2 0x1674241855b0e4a 0x22d42ca8866844b))))))) (q (q (q (q (q (q (w 0x161426384f501ee 0x156c1128455086e 0x131c54542258b3a 0x176653b878c8bab) (w 0x1d2c336c7e310e6 0x30142ea800c8e97 0x1d2c53886070f02 0x1c944d0855b0cea)) (q (w 0x19b22eac483044a 0x13d44e4811713de 0x11f42c284c709a6 0x156c11285d5086e) (w 0x265a112c4830b3a 0x21ba241c867193e 0x156c24189731362 0x255a112c59d044a))) (q (q (w 0x164c2f584b702aa 0x117432c84d70fbe 0x20942ad859508ae 0x8942ce88271052) (w 0x354c69642258d7a 0x8942ad84830b32 0x188c58c87ac8b3b 0x1756435886f1656)) (q (w 0x156c2ea855b0fc5 0x167424182250a4a 0x104c52244838ab6 0x8942ad820a8b3b) (w 0x2cac33944838906 0x164c41345d59056 0x156c4d084050baa 0x89441588a909fa)))) (q (q (q (w 0x101635e8483104a 0x26e462b89b1104d 0x8942ad8405105e 0x89635e84831056) (w 0x24b2202c3351625 0x38a2241c013001e 0x5c419a84050d32 0x149c29487890906)) (q (w 0x22bc27e80f70b32 0x184448288210b0a 0xf0c00780130782 0xedc00483bf0762) (w 0x8962ad86bd044a 0x2622202c68d13dd 0x27fc1d04483890e 0x78413c45858b26))) (q (q (w 0x10de21b87cc8b33 0x13de00280d709ed 0x175619981dd061d 0x3142336c0d70fd5) (w 0x332c4bc46738696 0x1d2e311887a8ceb 0x21ba3e6c32f0e11 0x104c4c947e388c6)) (q (w 0x22ae23d89c48fd7 0x4f2457c2a91aad 0x1b62496c0e30222 0x250c1d249738672) (w 0x1dcc0f0876092f3 0x15160e485449343 0x2e624dcc1f9166d 0x13ca155c2ab055a))))) (q (q (q (q (w 0x143c4ab44f3890e 0x1b40398240938b 0x13d4243854e93ff 0xf840fc85e2948b) (w 0x299e209845287c3 0x36a53bc23d036d 0x78440c40db898e 0x2243b14a879122)) (q (w 0x1fe620987f895ef 0x219c43d8a690ed9 0x13ae275831e94d3 0x8944e480db17d1) (w 0x2cac62b8a3481b7 0xc3c1458d1a9627 0x6da58cc3a5032e 0x2cde1928a510232))) (q (q (w 0x32325b0cd2516c5 0x31f25b5cc3f0bf6 0x1afc4384ba9805a 0x36e4b180da975b) (w 0x22c5dcc28502f5 0x13ac33b4bbd80fa 0x2af41d8893889d7 0x2f1e1eb8cb09273)) (q (w 0x16825fac02f0401 0x80461a4bfd92c6 0xa045a382849803 0x21b45c38856968f) (w 0x64c45a8ca89813 0x315e0eb8d3c986b 0x1914321825315e5 0xb4e01682d298e7)))) (q (q (q (w 0x114263cc23704d1 0xbdc6304c7d9522 0x61a646c9ef1b4e 0x15ec5894ca980da) (w 0x144428b87229627 0x32ce17b8350995f 0x27362fd89cd1795 0xc9c1458d5502f5)) (q (w 0x33c61d18cbf0742 0x2fee1a28bfb0d65 0xa844dc85b51745 0x25c64b88cce9a37) (w 0x320a69acd2d0b51 0x46448e4d3f8592 0x2d403981a4923b 0x16542158642834b))) (q (q (w 0x25dc320446988d2 0x354604c845092ef 0x1652038c62f00e1 0x31e26aac4570abe) (w 0x1cba6abc39700e6 0x13b435b4d658232 0x359608d8d649ae3 0x182a6bfc3930f71)) (q (w 0xa743bb4d9196ea 0x36be133818c9b43 0x36c625c80c90e31 0x14c010820716b9) (w 0x65413b82750182 0xff25aec2e3032e 0xff666a86e11482 0x26520d2c1a50171)))))) (q (q (q (q (q (w 0x2bca130ca1d04c2 0x2d741d14db78426 0x2fc0c94b5d874a 0xc8a05fc0f90252) (w 0x13e435b83fb0c66 0xbfa6dfc52f0696 0x51c0cc4cc7998e 0x61c09a80ba9b8f)) (q (w 0xdaa6eac0751b9f 0x101c0234ddd8452 0x37b64de88709bcf 0x16aa2bac7370ae9) (w 0x93c37045ab9336 0xe841028a408e6f 0x30ac13f4def874a 0x7d416781b49be7))) (q (q (w 0x178a6fec323063e 0x123c2a84e0183ee 0x381e24785549c07 0x1dd270cc2a702f5) (w 0x1c6224e278112 0xd3464a4007801a 0xaec4174c45869e 0x1ae61a686b89c53)) (q (w 0x1e3a71fc28902f5 0x17ec6d64a019402 0x2d8c35688e89c93 0x20da729c8911032) (w 0x30143574e5d8c22 0x2fa42554e5f93de 0x27ae6d689ea97d3 0x4c00a4e618bf6)))) (q (q (q (w 0x1f459e4015801e 0x399624784e69cc7 0x30d67108c351049 0x15942aa84191b55) (w 0x1f7c1ec83d30ace 0x198a1e9c4130eba 0x187a20cc5bf0b72 0xf4a6d5c1af0366)) (q (w 0x123c3ae84190752 0x139a1e9c4131b56 0x10662aa81990896 0x36ae04e803b0171) (w 0xbac0c289ff06f1 0x2cac71849ff85ea 0x44c4784c0d981a 0x349409d48f1807a))) (q (q (w 0x5fc3e8803d1cf2 0x51c1bd8397072a 0x51c73c417f99d2 0x21843e188b89c43) (w 0x3414606853b0ed2 0x20dc27e89bd10b2 0x23c68f4e3190ba 0xe8459183910db2)) (q (w 0x219441a87cf10b6 0x80c4068327069e 0x80e0a381950326 0x50a737c2510d9d) (w 0x33a401e82031c62 0xd8c0b388571c42 0x218469080ba807b 0x5f46f187d08407))))) (q (q (q (q (w 0x38c442b4de381da 0x4f2738c36302ce 0x64c03e80f71bc6 0x21826f1c147032a) (w 0x39c46f14cdd99ba 0xd8c674803b007a 0x39e453a81429bc7 0x38c4674803b028e)) (q (w 0x59e1b1816710ae 0x2ec63c873319b9 0x3bc076817d0fa2 0x33a401d885d106e) (w 0x39e409e417d8516 0x378c0b3817d1ce2 0xec01e817f028e 0x218201ec36319d2))) (q (q (w 0xe5c6ed41679b96 0x217441b8d0482fb 0x31e60cd803c82ff 0x65a054c0a91bb1) (w 0x1f409e8cdd81ee 0x59e399816699d3 0x87405d87f510ca 0x50c036809b069e)) (q (w 0x217441b81250386 0x33a407180ef101a 0x361a6ecc19b007e 0x21940b380bb0816) (w 0x50c1a7821d0446 0x27401680310fea 0x20dc67480ef1bb2 0xfc0cd880d10ba)))) (q (q (q (w 0x1f3c42d8b5c82cf 0x17fc32a4ce9906a 0x1d423b80ba9b0f 0x2a407787329bb3) (w 0x179435340a98336 0x21943e180a90caa 0x217441b8dd90a7a 0x13f463c803f0336)) (q (w 0x1f0c4d640a982ce 0x20dc03a853d10ca 0x13f40bf885910ba 0x2a6054886102ce) (w 0x66c0548be30175 0x13f401f817f10b2 0x33a43fa40a982ce 0x1f4054828b054a))) (q (q (w 0x59e57388588153 0x2645ae4ce982fe 0x232435b87c29bb7 0x34845f180b89bc7) (w 0x21640cd8ce910c2 0x2a401f81cb02fe 0x6242ad859499d3 0x2e422a83a106f6)) (q (w 0x66c0a28327043a 0x31e401f817f10b2 0x51667484fd0152 0x70c1e783f70071) (w 0x85c058806d00ea 0xfc0cd812d043a 0x25fa01cc0e301de 0x2c6058822700ea)))))))) (q (q (q (q (q (q (q (w 0xa9410f8de30fe9 0x50c09280330162 0x20dc39988610072 0x2a401f819b10ba) (w 0x38c0778ce909fa 0xd42054039828a 0x1d40a181c3079e 0x2cc10e821f00da)) (q (w 0x3bc07180390172 0x2a467484fd028a 0xfc0cd885d106e 0x2a6145894c8073) (w 0x304409e8865179e 0x614664843f099a 0x36143e880ed0312 0x203441b803b0d7e))) (q (q (w 0x342401c817d02fe 0x2b22058c19b007a 0x4c44f983a508aa 0xb3407082ff064e) (w 0x1b426984c711de 0x3b40c481851992 0x1afc6c288570fa2 0xe40be817f10b2)) (q (w 0x2c40cd803d1a12 0x1ccc4d888608163 0x1cc0c580b30ab6 0x20dc07780ed0fa2) (w 0x1f42059c19b10ba 0x61409f807313fe 0x23ba092c17d0336 0x2e743e8803b0476)))) (q (q (q (w 0x49407180ed0166 0x13f401e803902fa 0x15840cd80b10b26 0x216468486bf10ae) (w 0x2c43fa8d9302fe 0x2c603e8cdc807b 0x82c09e40b3807a 0x6240c2855b014e)) (q (w 0x5f40bf88590336 0x2cc01e8d090072 0x11542318202814f 0x2e72059c03b0b2a) (w 0x156c05988ef00c6 0x3b43e880730316 0xf463c80a701c6 0x5fc42c803902fa))) (q (q (w 0x2c2a01ccd090336 0xe43c5403d85e6 0x1abc65986b6814f 0x264c47b861a8167) (w 0x4b66b7830e824b 0xa02098c37b0741 0x16520a2c28517ea 0xcbc053417d9c22)) (q (w 0x203448683a50f56 0x5fe06f82d8814f 0x1b6a0e1c5391155 0xc2c187838f0186) (w 0xe9414d82970742 0x85e17086da8407 0x59e27e853b02cd 0x19e4365839d12ed))))) (q (q (q (q (w 0x1f0c19386230d66 0xcbc3c587c302ce 0xe46564167901a 0xa743d58769061e) (w 0x20340b383a51316 0x1eac2b989c082cf 0x5f60be85928477 0x102e23685170b2d)) (q (w 0xff221fc29d08e1 0xa6c14b817d0816 0x1e2c1978a251bde 0x188c21f87690072) (w 0x20d43e7885b0476 0x5f60b38635101a 0x31c594804d02b9 0x65c1868193003a))) (q (q (w 0xe3c0e086e7195a 0x1e2c19783a11316 0x203441a87cf10b6 0xa6c0b38d0906b6) (w 0x20dc7174167852e 0x18d401c89c110ba 0x1e2c0b38a248477 0x5f442c880d0476)) (q (w 0x59c3f9876882cf 0x1794671865482cf 0x8ee1088aa282fb 0x21942fd88371a95) (w 0x1aac5808ab087fb 0x369a205c865106e 0x20dc1fe840b15fa 0x59c43088650bf6)))) (q (q (q (w 0x1a5c3e186a287fb 0x218441b817d0817 0x5f640680a902ce 0x102a21fc19d1819) (w 0x5f2238cba10bca 0x2e820bec3fd1892 0xff60a28b470392 0x2184684823708e1)) (q (w 0x59c43083fd02ce 0x2a60be880d0152 0x19943a483031a79 0xe941d1832d1482) (w 0x217c3e7885b0b5e 0x2f440a243038516 0x7021fec16710c2 0x77431482bd161a))) (q (q (w 0x173c30d8665004a 0x17943e885cd05ba 0x2e845e885af1ab6 0xc0c1fe8229046e) (w 0x203441a87cf10b6 0x59c4308d0910c6 0x2a4432817d10be 0x1b841ea8722804b)) (q (w 0x186c0ee86290c4e 0x16bc2f285cd0b9e 0xff411482371742 0x20d43e7885b1a12) (w 0x217c0b38861101a 0x19ec43286810d06 0x1864635861a8153 0xe941d1832d0d8a)))))) (q (q (q (q (q (w 0x1a0c054828b0b5e 0x216c0be885f004a 0x218c684835b101a 0x2a52012c5b504d6) (w 0xcc41d040a98e36 0x12e02586d682fb 0x32bc181ca410741 0x1eac01c878b065e)) (q (w 0x1f3c42d856f0ae6 0x1fd4147880d106a 0x59c430847f10b2 0x21642cb8595014e) (w 0x11540b3886108fe 0x104c42b4039804a 0x1da4045844f0d7e 0x1fd4684803908aa))) (q (q (w 0x31242054039804a 0x22e0458b5c87fb 0x195414580a70ed2 0x37ac4838864814f) (w 0x59c40685e507fa 0x29c01287f510c6 0x218441a87cf10b6 0xe401287f502ce)) (q (w 0xe6209861c804b 0x92053c0c702b9 0x2e6a012cd090d7a 0x284a0aec397072a) (w 0x24d20b3c80f091e 0xdac027801b045a 0x1c8a1fec193032a 0x205a205c4ff0a06)))) (q (q (q (w 0x1c8a238c81d129e 0x1392269c45f08b2 0x2d0c407453987ae 0xb9c49a45738b5e) (w 0x4a41078019049e 0x65c09583a5017e 0x83e1c186ce817f 0x2e4a355c67b0d91)) (q (w 0x36a36dcd990d7e 0x387a373c9d30a4e 0xc7c158871b992e 0x1af41bd83a1064e) (w 0x3964430478b83ee 0x383c3cb84fd0a1a 0xd1419383431132 0x221c62e8c47063e))) (q (q (w 0xc4c38d47ab912e 0x1eac11b83790562 0x7b435e88970b5e 0x1c6e3c581f71122) (w 0x15441e885b310c1 0x1ce22d9cbef1c06 0x16ca3c5c15f02c6 0x75c0b4886f0ad2)) (q (w 0x1e2c3db81471122 0x7dc44b81f50e36 0xa2c48647ab8d7a 0x18411b87b7050a) (w 0x1c6c3c587ab0e72 0x16cc44b47ab83ea 0x5ac43786bd0ad2 0x2a322d9c1471122))))) (q (q (q (q (w 0xd1435e889918ca 0x21bc2b48dfd0f6e 0x311c2d9873902d2 0x7dc0eb884d0f56) (w 0x1c6c3c587b703da 0x1c6e19185b383ea 0xa045d2825f188d 0x2c5c14047ab85e6)) (q (w 0x8f438d87c3864e 0x16cc3e147cf8b66 0x2de46a647c38e36 0xac444381ab0b6a) (w 0x1f3c1678739058e 0x16cc4c088990e36 0x311c11b87c28f9f 0xb1c38d87cf0692))) (q (q (w 0xd0c1a38c468e37 0x16cc38d83248f87 0x2fe05f83a08b67 0x65c0c9871b809a) (w 0x1f3e44287e11096 0x218413f823d166d 0x1f3c0cb850d00fa 0xc5c19380f7109a)) (q (w 0x226410e85b3062a 0x1fce3e18c470f2e 0x301c144809b055d 0x2c42d947f5847a) (w 0x1fd60e587f4901b 0x2cdc430850d0f9d 0x1fcc40687f50512 0xc9c07b884d1132)))) (q (q (q (w 0x1e5c2d98315062e 0xd2462347f38f86 0x313a3f9c7f3068a 0x2ea41bc878b00c2) (w 0x221c35f81ab0f56 0x73c2d98315062e 0x64a030c7f3046e 0xa2418c8379028e)) (q (w 0x1dd20d5c5b301ee 0x6ac3c5c09b1366 0x18407b8c810e72 0x64a0d5c5b31752) (w 0x3dc443815d1b32 0x38ac3db47ab8b66 0x1eac12f8c47072a 0xdec1b7831d03da))) (q (q (w 0x1afc44b886f0356 0x1eae44c80610d7a 0x2184286833f0f9d 0x44c08d87cf8f2e) (w 0x226407b831d16aa 0x16cc030884d047a 0x396c3e747f38f56 0x1fcc0fa8739021e)) (q (w 0x18411e889901ee 0x21ba3d5c7ab0b66 0x13f44ac47cf87a6 0x1fce1eb85af0a72) (w 0x1fcc44881f719cd 0x1eac03085b301ee 0x1af444b85b509ae 0x46408d87388fe7))))))) (q (q (q (q (q (q (w 0x1fd43f988608feb 0xbec61547f38b66 0x8f43c58288906b 0x16ce3f985b301ee) (w 0x1e2e40689190fe5 0x1e2c12f8835188d 0x16cc0f687ab00c2 0x1863f9823d0356)) (q (w 0x6ae2708da909c9 0x2092270c3311065 0x1bac40d45b3919a 0x21bc0ad882e8f17) (w 0x14602886d08f57 0x9ca3f9c2bb06d9 0xa9c5a4480d8526 0xeac1d78618906b))) (q (q (w 0x233626086889157 0x23de1c1820f0d96 0xcb41bf8d430329 0xe941d181070652) (w 0xdf436c4907832e 0x24660c88d1f06d2 0x64c1868cf51aed 0x25415cc2b91232)) (q (w 0x241c1bf832d011e 0xe82483c3a3074a 0x814106830b06ba 0x24660cd8bd886bb) (w 0x2dfa240c98d0901 0x44c5164935853a 0x25fe1978a4892b3 0x4ec09f840712cd)))) (q (q (q (w 0x504055813e880f 0x259e4548d2c8157 0xa044c0c2a30245 0x1c524e0c2c71896) (w 0xa2238ac2cf1b26 0xc6438a89ff86e6 0x27f443747158162 0x28b62d788789427)) (q (w 0x5ea524c29312c1 0x30dc18c8d9313fe 0x268a18ac715062a 0x1c565958a57033e) (w 0x21ea4d1c3d71cc9 0xc6414445078a0e 0xc560588315047a 0x5ea4ffc4c90961))) (q (q (w 0x365c1d14315862a 0xc566c98314951b 0x2a8e6c08b8f10f5 0xc7a558c07d1b3d) (w 0x1eba564c0f71b3a 0x24a441388670b3a 0x284e50987b69617 0x5ea586c9330c99)) (q (w 0x14d41a84b7f8542 0x2a2c3458a4d187e 0x9821a8c1c9039e 0x114229ac1d11a2a) (w 0xfc46db4b8f88ce 0x2243b04ba58c82 0x2f661a28de09753 0xb2c34684eb0f01))))) (q (q (q (q (w 0x1aa42754bf5868a 0x23b61a588ec89d7 0x18fa606ce491099 0x64a608c3e907da) (w 0x175c3194ac99592 0xc5618a83228c67 0x24961e7892517c1 0x12a615c5050b25)) (q (w 0x294060810902ee 0x12e4d280891366 0x1952052c3150639 0xd2405241778c0e) (w 0x17145a941f183e2 0x2d4e0448778862b 0x331261bc2931be9 0x142624c498792))) (q (q (w 0x14d67248534898b 0x167255bc611156d 0x30c44b3459d8ad2 0x25ae392896a92cf) (w 0x2bf24e4c6111391 0x332c55d4afd9b5a 0x30163088c049577 0x228a190c3c70641)) (q (w 0x36b467148a381b2 0x1e0ea8006989f 0x8ea0eac0df09ed 0x39241a8423b8b76) (w 0x10e1e3804286a3 0x375227bc3ad1b61 0x135c0d54c6b8336 0x4de1d681368357)))) (q (q (q (w 0x25d2240c3c70901 0x184406d49759996 0x13ae35684ea81b7 0x2732043c697010d) (w 0xf3419049cd9c92 0x2dae0e78b6a8643 0x1202021c47d0085 0x45c6df44818796)) (q (w 0x2eee34b8bba98f3 0x320636b804d0dd5 0x2f744ca8351173d 0x2e7e146823a86a3) (w 0xb12659c28b1a2d 0x19bc2784cc58206 0xe261c48b568cdf 0x21ca5abc25d123d))) (q (q (w 0x25b2671c7bb13fa 0x302263fc1d118fe 0x3fc3c64c099762 0x2cee59d817a99cf) (w 0x292674c0890ee1 0x7b40bd4d0983ae 0x18ce1fd86329a2b 0x282a68bc5b50bc5)) (q (w 0x203a505c76d193e 0x632690c78d01fa 0x16c0c74d2d80e6 0x62202dc17302de) (w 0xcfc419416f84ca 0x8542a241738f0a 0x87c5a4418f83fa 0x36140bd41fd9682)))))) (q (q (q (q (q (w 0x87e2eb86b6842b 0x996002800b013d 0xe25a0cbb1101d 0x33ba6a5c8670e96) (w 0x3536188830f05be 0x2c424abc4b712ad 0x22b643d887f115a 0x2262270c4e1100d)) (q (w 0x1ad2588c8190662 0x4440704d5b8652 0x36061a688fc9aef 0x36161c183930f49) (w 0x6226c9c3830b09 0x28dc11d405b80b6 0x260615389809b2f 0xe926cec0750315))) (q (q (w 0x66c0154dad8676 0x1682015c0b7016a 0x29826d8c96b0a4a 0x114a530c4cd1152) (w 0x25bc35b4dbf80fa 0x3786231882e9bab 0x341a0bbc2a702ed 0x117466a4d078bca)) (q (w 0xa7a6f1c5930b2e 0x11742318cd51cde 0x2c9412886d89bdf 0xe8c1d0820d0d9e) (w 0x352423d87149c07 0x70c4b185a69c23 0x2f3423f84809c57 0x120652b8c1512da)))) (q (q (q (w 0x295e2fd8a6115fd 0x892530c34b19ed 0x12c1d14e2f92c6 0x385664c8e148097) (w 0x1d82718c53b1b4d 0x39660c9810b134a 0x5ea732c50d1339 0xcbc3c64b499692)) (q (w 0x36e66dc880e9cdf 0x2214425895d16b9 0x32fc5884e718fc2 0x37444364e758742) (w 0x15b26e8c87310ae 0x15b62ca85970a06 0x2eca73bc6bb0449 0x30942cb4bb3800a))) (q (q (w 0x40429c4c258b26 0x39ee19f877a9cf3 0x186273ec6591601 0x173a211c4230852) (w 0x2652214c213040e 0x20b273fcbdd0872 0x14142cb4e818b5e 0x17e63a485f89d07)) (q (w 0x1c62742c1c312c5 0x12345a1805307b6 0x114c21183e9092a 0x2ec43ef85af14de) (w 0x11742ca4e878826 0x3a2e61982869d13 0x253a045c2910115 0x28b44c9494f867e))))) (q (q (q (q (w 0xe4c3da4e8d90f6 0x2224629885a9d1f 0x216e2df85b910d2 0x2f963b58be50ef1) (w 0x314e4498e351135 0xc8c192822318b9 0x280442c4e358b86 0x21ea500c86710fa)) (q (w 0x306a748c8271a76 0xd0c6de4c1b800a 0x9a421e818a9b7b 0xc9c4e7426980f2) (w 0x386e70d84f89d27 0x314416389811235 0x246e08b832303ea 0x1d4c48d83c907c9))) (q (q (w 0x13e408b832303ea 0x1afc2584753822e 0xa40a084f50996 0x45c1918e5b0ea6) (w 0xa02014cc5105a2 0x5060fa82370546 0x25a2025c29d0095 0x45c5b147538396)) (q (w 0x164c34e8d409237 0x7e460749698742 0x88c3074e9596f2 0x36141d042238bba) (w 0xcf434f8aae9d2f 0x18dc66b4aaf8672 0x18de109879d0f62 0x1b2c32182e30e6d)))) (q (q (q (w 0x17c466a86370c46 0x1e743d886a10426 0x2aba31bc67b0f4e 0x1e743d886370a2a) (w 0x18de2b5867b0f4e 0x2a9a39bc42d0f75 0x335435185f31482 0x1ec431b87370a2a)) (q (w 0x1eec33d87a70f3a 0x2b1c3dd45f38f5e 0x23122f9c5f30c6f 0x1d6414e83a30d8e) (w 0x24d43ac47378342 0x1ea43d98a1f0b4e 0x2a9c39b855b0d8e 0x1eec33d85f30c6e))) (q (q (w 0x1c8c2128a948e6f 0x25e459186b50e52 0x1e9c3ce87b10602 0x19ec637851b0a26) (w 0x1dec28685a108aa 0x10b427e86370ab6 0x17cc3dd87371cf6 0x1e842da88e88a27)) (q (w 0x179428987a31b66 0x39ec63786a30f6a 0x19ec32c86350e6e 0x274c55145138f76) (w 0x19bc56745f388aa 0x27bc51c83cf07ee 0x30c473f8ad7149a 0x2e021fbc5fb1c92))))))))) (q (q (q (q (q (q (q (q (w 0x16a231bcc5f18b6 0x19b433b466f8a4e 0x127c34584f50d66 0x181c3fd86b68cdb) (w 0x1e8624f89c88e6f 0x1e9e293893308f2 0x1e861e385210f41 0x1d5a3fdca111391)) (q (w 0x34ec39c493596be 0x127c5ef866c9423 0x290c1b983248cdb 0x345c5d18005006a) (w 0x261c0594bdf8b6a 0x2b4e22a8ad298b7 0x335e0d781b31685 0x23da5abcb57168d))) (q (q (w 0x1ad432e88f78e9e 0x188c159861b172a 0x23da68bc383154e 0xca41d048f78d6a) (w 0x37243204db38706 0x186c5ca8d170cba 0xe0c55384c10566 0xace311820f084e)) (q (w 0x109c15983f114d5 0x236c4b08641065a 0x83c1c18aa70982 0x185c22642b38c46) (w 0x114400d84e494d7 0x152406484970dba 0xfcc53586691326 0x214c3f4872307da)))) (q (q (q (w 0xe0c55384c1111a 0x20cc1198623041e 0x16bc57945498e62 0x18f42a483b915e2) (w 0x188c47b86b5041e 0x1fa414b81c11066 0x1f2a1dcc88d0536 0xaec4a983b909a6)) (q (w 0xacc68b86b511ee 0x130444688530fd2 0x188c1078383154e 0xee64198db31066) (w 0x65c0c9808319e9 0x12060cf84808a93 0x23de0d781b30c35 0x80a535c28102f5))) (q (q (w 0x206c0eb8331160a 0x310c40188e90bba 0x25843e582930bca 0x226c2da88890fca) (w 0x277c34284d29a2f 0x213c3f2863d0d6a 0x25826d9c6231112 0x1ddc22a8dc9853a)) (q (w 0x21444458e111a92 0x3a664cc875c9cf7 0x112474c848110c5 0x22243f2808f012a) (w 0x214422f84590826 0x27f43dc8c631116 0x2f5c2d84e99912e 0x8c36e873d1b66))))) (q (q (q (q (w 0x6540cb815502b2 0x226c5918e9908a6 0x27f43dc819f1c22 0x2144445884f0fca) (w 0x318c3f584130c46 0x12243ef4db3912e 0x18d46d944898aca 0x36860cf8da09b67)) (q (w 0x1c626a1cb2f1a85 0x1594531815908c2 0x20c435f88710ace 0x269406080fb1a86) (w 0x1ddc4d982950532 0x222442787e5033e 0x1c6607f85388533 0x265427e88631126))) (q (q (w 0x68c23f85a113a6 0x262c19f889b0f32 0x225c2ad82990f72 0x258a14cc7990516) (w 0x15e669885791a8e 0x13041f884571b2d 0x1a9c2cb82e9049e 0xe8458e83a50d4a)) (q (w 0xcfc2c6884f0fca 0x1c2258ec7990a32 0x22245828d47873a 0xe0c3e68b049b2f) (w 0x8bc57d828d051e 0x20c23e6c8031112 0x1e643e68e998d7e 0x784170830a8f9b)))) (q (q (q (w 0x265439188930dc2 0x115c145828d051e 0x226c288851708aa 0x164c2ca8a250742) (w 0x222442787e5163a 0x200c19788c9112e 0x1f3443885610f32 0xbc405282da8a23)) (q (w 0x275435981ff03aa 0x290465741d59b4e 0xe941d0828f137a 0x222442787e5064e) (w 0x342413941ff9006 0x200c1bf824b1062 0x157422e872285b7 0x355465785930b2e))) (q (q (w 0xa3416d83a293ab 0xcdc18142db9006 0x22244ea87e50dc2 0x35540ff82db109e) (w 0x1f34288881b10e2 0xa3c6d641ff8f32 0x1e6440181ff05b7 0xc0e69a85a683ff)) (q (w 0x2c9c19b838d0741 0x12043dc814b0da2 0x65407c80fb10c6 0x2645c58d8916ba) (w 0x22c3bb88511116 0x21f43f2884f1112 0x7fe401879903fe 0x285c329843d0b15)))))) (q (q (q (q (q (w 0x10fc0d08e2b143e 0xa4444b877708fe 0x2144445828b0526 0x1f946ed81ff1006) (w 0x14464018889109e 0x162e0c980c50aa9 0x213c3f282931bb5 0x162a3e6c8031112)) (q (w 0x3bc3ff458b82aa 0x2e5c4788347044e 0xbc05d8dbd00e6 0x7fc0cd85110076) (w 0x89e0cd8dce805f 0x4d4397802f0171 0xbe0ff819b01c6 0x10439084b5079d))) (q (q (w 0xc9c19c813b1662 0xbc0c4837b0742 0x226c3c5822700da 0x31ac45e853d10c6) (w 0x2e2c07b88511116 0x1f944278b5d0516 0x2640ca81471112 0x11540ff819b1006)) (q (w 0x156c2cb845d08ae 0xbe288887d0b26 0x4fc0c483270261 0x1cc0218b968263) (w 0x2e405d83cf0062 0x2144445803b1bb2 0x18bc221403b8336 0x10401f83cf172e)))) (q (q (q (w 0x1b405b80bb00ca 0x3bc076803b0e5e 0x156c017813101c6 0x222c2cb859308aa) (w 0x1f3444b887d10a2 0x2d741458b8b01ee 0x51c44487e5109e 0x14444018099032a)) (q (w 0x1c2017c1ff0336 0xf3c5cb82690306 0x18c0328041007e 0x1cbc03680b70176) (w 0x3bc07687330076 0x66c428888b01c6 0x332425a87228077 0x3a241bd84571482))) (q (q (w 0x156c2be83a10b2a 0x246409f8131064e 0x66c01784fd0076 0x21f40ff88511116) (w 0x2e2c07b87cd112e 0x213c5ae828f0516 0x6540a388890fca 0xbe28888030132)) (q (w 0x367c01dce9910e1 0xbc3dc814f007f 0xbe4018099032a 0x222442787e50115) (w 0xbe01787771006 0x84c1f9869f1539 0x641af8cee8087 0x4ac186804d05ce))))) (q (q (q (q (w 0x213c3c589d90252 0x66286881b0216 0x33b444b828b19a5 0x65c3bb807d1672) (w 0xbc11e80f71366 0xde41bd83a280cb 0xa2c0198b5500db 0x51c03e82850512)) (q (w 0xbc4288193032e 0x9ec5d040b781ee 0x1f7c4cc89568173 0x15841f780951aaa) (w 0x1f9443889f3137a 0x64c0cb804d1112 0x19439780bd0d7e 0xaa444b40bb81ee))) (q (q (w 0xbc2ca8e0d1362 0x11741ea8aac8253 0x1cf430f89010b62 0x2ca42ae854d0da2) (w 0x1f9443881550abe 0x13435f8889109e 0x2f3c0c981970252 0x3dc01780bb002e)) (q (w 0x19603280b70452 0x33b405dc9b30eed 0xc4440d4129805e 0x75c07b82b10632) (w 0x65c03e828900da 0x8f407b81290516 0x2dc036ce21005e 0x1cf41ea85b0816f)))) (q (q (q (w 0x21436886dd1202 0x2ab43bb84b50102 0x115423f89331762 0x222c444884f0fca) (w 0xaa405d408190a2 0x189c44b80810ca6 0x2d0c01c86210c46 0x1cbc05e80f7005e)) (q (w 0x21c405b822900da 0x1b6032887d0d7e 0x1e6429d819d182d 0xc9c052881b065e) (w 0x206c08987988103 0x39ea042c331067e 0x1e6444b80b7833a 0x206c5cb832f054e))) (q (q (w 0x21444d80a50102 0xe941c983270f72 0xa2414582370746 0x19443e802f179e) (w 0x1b401680270066 0xb65318870804f 0xcc4019ce431035 0x2bec1d0828b064e)) (q (w 0x1964188383005e 0xb84162808f0fcd 0x41c0818d6f0616 0x213c3f28193032a) (w 0x33bc0ac887080db 0xc3c18586bf020e 0xbc427828703ae 0x2eb2040c32706b6))))))) (q (q (q (q (q (q (w 0xd6c4278cef02b2 0x214675830a810b 0x20403e8197020e 0x172413588890fca) (w 0xe3c1458327005e 0xe841d2824f00da 0x206193835b1036 0xe2c0178ddd0509)) (q (w 0x354c41887b9029a 0x20c43dc8ab11062 0x4ae2318a188177 0x4c60b081650e5d) (w 0xc7a0c1c1c91c99 0x41420c41ff8696 0x75c6a642278922 0x1f40268083050e))) (q (q (w 0x9a6017884f032e 0xb1657384631b05 0xe82173c2eb11f1 0x1ad45208aa705ca) (w 0x10661f98cd5068f 0x84442785950b2e 0x1f9444489610f96 0x14462fd8cf88923)) (q (w 0xf4455b83d710c5 0x8e432785e50ba2 0xa1c0eb84fd04ba 0x1a7e017807d050a) (w 0x2bec1c4820d1a8d 0xc041f5874d160a 0x179416e82010ba2 0x1a7c5d08b97194e)))) (q (q (q (w 0x8a40eb85111126 0x213c03e8285050e 0x1afc41886971112 0x165c25e856f17a2) (w 0x21c42488897005e 0x351a34fc5950ac2 0x19e4365820d04a2 0x1acc1c18b0515f6)) (q (w 0x301c1008301068a 0x22245cb82430006 0x1d361148831005e 0x2adc43184dd032d) (w 0x13f40eb85d107a2 0x2bac6b28c008f9b 0xf441eb886309f2 0x2b4449802f09fa))) (q (q (w 0x17943e6828708a2 0x96c329864f0316 0x1d3412e82590472 0x13f41148d63028e) (w 0x2f4435f88310ab6 0xbc2cb8a190f72 0x15844388491112e 0x2b6449869f0b2a)) (q (w 0xe2436586131b2d 0x83435985cf0cf2 0x2c1457d83270086 0x5140eb83010706) (w 0x213c44980ad0502 0x1afc41884fd1112 0x165c25e856f17a2 0x21c42488897005e))))) (q (q (q (q (w 0x36ba021c5950ac2 0x4c410c8ba109aa 0x17ec5ee89ef079e 0x2c040218e7f1792) (w 0x156c27e88511116 0xbc24888970b2e 0x21c450c87b90b6a 0x192021c5950ac2)) (q (w 0x29040be40ad8d7e 0x45c35f8c1a8263 0x33141854259810e 0xcc42ea81dd160a) (w 0x22243f28b230262 0x2b444982591036 0x1e646668cd50e22 0x141428c851510c6))) (q (q (w 0x158443880431136 0x165c0178889109e 0xdc04340438b2a 0x4c627c8b630646) (w 0xa2c2b08afb0075 0x383201dc5950086 0x10e01d802f0552 0x225c23486230ebd)) (q (w 0x163c1f78889109e 0x188436442598076 0x10c35986530cf2 0x13f41d2832708aa) (w 0x1a5c12c803b0b1e 0x218c098881a8087 0x10c44d8505129a 0xe94193802f09fa)))) (q (q (q (w 0x10e57d8831004e 0x20c402189bd1759 0x129c6f6404395f6 0x3dc27c84fb09fa) (w 0x26c04e872f032e 0x8a430e4131805e 0x11244318131050a 0x224c1e8844507ae)) (q (w 0xbc3298621132a 0x383422a80430516 0x1c1c6f741318076 0x2dcc36886df049e) (w 0x6540cb80550042 0x27416e872f017a 0x301c1438453062a 0x75c1028d6f0502))) (q (q (w 0x119409885d10b9a 0x195444985e51c1a 0x1f940bb89950ca6 0x11541358889109e) (w 0xbc021828b0076 0x2c1420986d68263 0x1f9419881071316 0x166a12cc055109e)) (q (w 0x206c043806503ee 0x6540cb8cdd04b2 0x2743978453017a 0x4c444d802f0136) (w 0x143c2c9425980fa 0x11ac0e08ccd0e42 0x2c8c471829508de 0x7d40fb808684b7)))))) (q (q (q (q (q (w 0x41c042806c87df 0x2c141d0830f1062 0xfbc40d833111ae 0xa2c12c828703ae) (w 0x96c3bb8b23005e 0xec02181311136 0x1b63f2884f1112 0x18740ca804f0e05)) (q (w 0x41c08186c5010a 0x81435188d7061e 0x20c412781e70422 0x1f941988b050742) (w 0xbc1358889109e 0x166c03242599646 0x1cbc0438b1d021e 0xfbc6038287013a))) (q (q (w 0x1b422282591036 0x4c444d825b0eee 0x222442787e50c6a 0x10c145803b005e) (w 0x65a01dc03b1c16 0x395c27c404380fa 0x206c48d879880db 0xc9c0178331067e)) (q (w 0x226c2938da68263 0xec43e83270262 0x96e04488ce84b3 0xa2c43182590749) (w 0xe440988ba484b3 0xe944b08623071e 0xa2c2e487e50746 0x4c64318259112e)))) (q (q (q (w 0x1a9c19383350065 0x1e6446f889b0bca 0x13f4294896d0a4e 0x21f409888511116) (w 0xce01788630076 0x9741e88bbd08a1 0x4c42da89310bb6 0x11545f083cb0c8e)) (q (w 0xcc2d0847f0eee 0xec43e888b10a2 0x226c056802c84b3 0x11fc3bb825917ba) (w 0x4c401985a108aa 0x1b02016c03b10fa 0xf3c26384f5004e 0x15dc21b8967146a))) (q (q (w 0x21f4428888b005a 0xb609888630076 0x156c4af8b131afd 0xec43e88511116) (w 0xce016889710c6 0x218c05d8027153d 0x2ea056cc6710e2 0x2582056c0ad0d7e)) (q (w 0x274c73d84551b42 0x168a098c03b10fa 0x345c22a8c63033e 0x218c01d887d0262) (w 0x2b4019802d112e 0x225c6d98d168067 0x218c0198527005a 0x1afc438803b10fa))))) (q (q (q (q (w 0xcc293889b00ca 0xb601d887d10c6 0x32e2019c38319e1 0x330c40d406583ae) (w 0x33dc6858896815b 0xc9c198889b1c62 0x206c0568799160a 0x2b61c1803b10fa)) (q (w 0xbc05681f719b5 0x2b62da802d09ae 0x4c62fd8c4f1329 0x9660c98d290741) (w 0xa060fb8bdf0501 0x42c198812d1299 0x4b6016881b0f16 0xbc098889b0502))) (q (q (w 0xa062da802d09ae 0x7dc4748c7b1c69 0x1e640728d1c866b 0x2e5c101872f065e) (w 0x1ddc11b81d703f2 0x9a414282870c06 0x276403e889b0252 0x2043c5812d0216)) (q (w 0xa0444b83351036 0x1f940568831004e 0xbc01d887d1112 0x47a040c5b5005a) (w 0x9c06b890f033a 0xc742f18b63139e 0xbc01d887d03ee 0xe8c2da802d09ae)))) (q (q (q (w 0x20414583a5064e 0x47e0ce8d7e815b 0x2b440d832f0f32 0xec43e83a3074a) (w 0xe92056c0810516 0xb426b8ba31d26 0x7dc2f180810516 0x291a016c02f0b6a)) (q (w 0x16a42d289830802 0x226c3cc8cf70a76 0xe940968327065e 0xa2c056802d1036) (w 0x21f4428888b0102 0x2cac6bf402d8076 0xec43e88511116 0x20408f85a48103))) (q (q (w 0xe9419787990a76 0x21f44a6889b0746 0x39e443140ad8076 0xcc41968686823f) (w 0x1b3c1d084b50c52 0x2041e78b250d9a 0x1f942d289830ab6 0x21f4428888b1112)) (q (w 0x11d43bb41298076 0x25843e5829d1886 0xec43e88511116 0x158a096c455005a) (w 0x218c56e87990202 0x24cc4c284b50a66 0x13f4454812d112e 0x222c42787e50252)))))))) (q (q (q (q (q (q (w 0x224c01d887d10a2 0x2b2094c455005a 0x222c5e68777053a 0x121401d887d10a2) (w 0x25404240ad912e 0x65c1868831071a 0x2a641978cbd1986 0x6843dc879901fa)) (q (w 0x21601d887d033e 0xfa101cb4f0f31 0x10fc3dc80891542 0x2143bb80ad0406) (w 0x21f4428888b0252 0x14a45fe403f8076 0x42c550886310e2 0x222c4d980890346))) (q (q (w 0x1ddc01d887d10a2 0x6743cc40858f72 0x21f44d9808501fa 0x21601f87770076) (w 0x169c4b3808114f9 0xec43e88510b52 0x1b3c53e8a84815b 0x80e2ad80810253)) (q (w 0xcbc44d853b0f31 0xec43e83a5129a 0x222c50f808484d3 0x21f410180ad10a2) (w 0x47a042c03f0076 0x1e644ce889b0a4e 0x80c2d084fd010a 0x21f401f802d1126)))) (q (q (q (w 0x23543dc40858076 0x1684596855b015b 0xec43e88511116 0x47e0428897007e) (w 0x222c2ad8b2b0159 0x225c01d887d10a2 0xcbc38d4281810a 0x1e6407e8a99032e)) (q (w 0x9a414e87770342 0x47c27e82810b4e 0x21f4444884f0fca 0x21444b803f0076) (w 0x218c00c889a807f 0x1ee4240819f1cf6 0x1e6419783a11316 0x21f4428888b0386))) (q (q (w 0x6601f83010076 0x21f41c980b70f71 0xcbc44d87990076 0xa741d183a5129a) (w 0x183200cc0190eee 0x226c4a6828b16ae 0x24cc51c86050c12 0x21444458019112e)) (q (w 0xb401d887d005e 0xfc1e383c50602 0x266c4ce87988033 0x21f4428888b09fa) (w 0x253c3cc403f8076 0x222c4b7899b1136 0x224c01d887d10a2 0x1e62042c4fd005a))))) (q (q (q (q (w 0xa7419f8777143e 0x222c44d8c531776 0x13f401d887d10a2 0x2a9a05bc02d112e) (w 0xe743a7895f119a 0x47e44487e5068e 0x20c42f280271bd1 0xcec08f8afb0c82)) (q (w 0x6440d8327066e 0x1ee208fc6970c46 0x47c1d2898b1b42 0x225c05b853b0f32) (w 0x31d205bc03b10fa 0x195438580270d5a 0xe941c1828b1062 0x206c428888b0742))) (q (q (w 0x14c401781770032 0x1b3a08fc03b10fa 0xe7432986210532 0x47c29d86350516) (w 0xec43e85a7016e 0x1bc16383a684d3 0x1ee418f800b02c6 0xdec1c980271bfa)) (q (w 0x9a457d83a31062 0x14c429d811f064e 0xbc428888b12de 0x169c05b80191036) (w 0x2c6a08fc03b10fa 0x1ee405d83930d7e 0x1e644b5819d0c42 0xb401f899d078a)))) (q (q (q (w 0x21f42d380b709fa 0x2de08f889b0076 0xe8c01f83c50101 0x2dc4b3828b1136) (w 0x2041d1403f90a2 0x259c145803f0a6e 0xec43e80b710a2 0xf14040895e807f)) (q (w 0x156c01f8897010a 0x4b444b403f816e 0x1c643cc4081807e 0x11cc4c2899b10c6) (w 0xfc2cf88a90102 0x21f4428888b09fa 0xfe01688930076 0x3fc2288a9110c5))) (q (q (w 0x10fc3cc89b30112 0x115401f88511116 0xec43e847f0eee 0x1afc4e782c28103) (w 0x2e1a042ce5b09f2 0xc9c04288630112 0x224c04087b91316 0x6440d803f005a)) (q (w 0x21f423f877708aa 0x1b2040c0270076 0x2e1c228886307a2 0xa546a38229177a) (w 0x2bec5828a7d041a 0x1ddc04088310706 0x21f4444845508fe 0xfc01688930076)))))) (q (q (q (q (q (w 0x10fc60c406d8032 0x222c41880bb160a 0x20601d887d10a2 0x2040138b751471) (w 0x80c1e28b011136 0x21f401f806d0b42 0x156c09440818076 0x21f401f806d0b42)) (q (w 0x181455d40858076 0x10fc3cc8e651136 0x218c04283930f72 0x1b42d082030102) (w 0x21f401f88511116 0x188c4bb406d8076 0xfc1d2832718a6 0x206016806d112e))) (q (q (w 0x262c3dc8da11c21 0x21444458dfd064e 0x1ddc01d887d005e 0x206c0368897053a) (w 0x2b2013c0270032 0x16842d4855b033e 0x9c62187cb08aa 0xec43e802f19da)) (q (w 0x1ddc145802d007e 0x1b444b8081053a 0xb62bd85a4804f 0x233c3dc88711b42) (w 0x8a4142807d1b3e 0x9c4188b051a8e 0x20414582970536 0xec43e802f1112)))) (q (q (q (w 0x640368897007e 0x9e34d83a08033 0x2602017c9b90bc1 0xee6428e430596) (w 0x64a01fcd7b0731 0x19ec350406d9902 0x5ec47489428103 0x17942ed83d1196e)) (q (w 0x19ec21684130d42 0x1afc00c85b50f1a 0x149c3cd84fd0d7a 0x1e5c3108b0c810b) (w 0x1a8455386cb0bca 0x62056c7890f26 0x2b433d80b78d76 0x149c3cd851f09fa))) (q (q (w 0x2b604287850706 0x1dec05dc4810ead 0x1e4c117859d1b1a 0x96c05d411f8f12) (w 0x2143c28a730ef6 0x1e24056878d0826 0x19ec55340858f26 0xb943428e6c815b)) (q (w 0x1f2c35388bf08be 0x1e443c3877d0c46 0x1e244b6842109fa 0x149c3cd85e70f26) (w 0x2ee3cb80850f2a 0x28dc1c184b90d99 0x1a841c48665056e 0x642d7867b0cc6))))) (q (q (q (w 0x1e5421087870efa 0x60c32a41298f36 0xa2c0bd8c7f0c1a 0x1aec3c68afb023e) (w 0x147c49987850252 0x1e244b680850176 0x47e27e85270f26 0x18842d784130c31)) (q (w 0x1afc4b580190f1a 0x21429287950d7a 0x1e2428f80bb1266 0x216293811f0f26) (w 0x19ec05dc6bd0031 0xa443ab411f8f36 0x2b6435e8aca8253 0x1dec595857b0b02))) (q (q (w 0x1b2436686210726 0x2143c487930ab6 0x30420b86d6825b 0x26944d9844f1762) (w 0x1e1c3be81750112 0x11fc3ab8a550346 0x4b42d285a108aa 0x1e5408f835b010a)) (w 0x23f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(12,1982578),(18,14362787926),(19,66528306077756),(20,5030634338325754408089176340095129),(21,515043206896254627164032450700),(22,1013430327178428573),(23,574474001590606476478321647761),(25,1040438178832326715),(28,7248502826),(29,73451135912689120964960431),(30,136904768463029),(31,9187564043223831101620),(33,1171478),(37,279801652919531064367060893713),(40,117570803266390011985125382),(44,584376614251204040031361687691),(45,544759510679549847462585991314),(47,111611974123661),(48,1080966727188471920),(50,91815059849271),(53,61057026490673648194666635),(54,14955579685641437904844307138754002950),(56,72845898136035275971076235),(64,66528171851864),(66,1013429227599626264),(67,1035928528602734689),(69,450396249775161361),(70,14942159963120948363279),(82,102816686727334),(83,85232590958001442349342730),(84,14352026303792392257608),(85,65288783350142316842197135),(86,66528171925564),(88,1237135),(89,9187523502580377649304),(91,1794162),(92,8892375574860365389991),(93,1532018),(95,247614606660330014823837515786),(103,544757697290793403921059741836),(109,69521647356570215791648968),(115,64383048328715367900954771),(120,4949432886693967323635782427803794),(122,63228831555626),(134,118477903405421912725274630),(138,7932973744041330139274),(143,614091105752696099790344355864),(144,117659959230615),(145,1026919683100868776),(146,2292179710487885713486962823102504),(148,684626311486234648),(149,7584096285),(152,9187564043226314358960),(155,2332724718724998253256490438705158),(160,8892172917275381571719),(162,8486322025807343861928),(164,15089733908563463725062),(168,9150666050926625734753),(174,68915745429563624255717533),(179,8043600134497303445530),(182,119857237680263),(183,66497783078335928956305556),(184,819735405792378934),(185,1116994972370288697),(187,1121528812326477993),(189,1425454),(190,8120664119),(191,1089987120515678387),(199,8892371075109162901638),(210,554660008236503444125805297800),(211,118211594076249),(213,8043600134497370824774),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,13282196227155414196269),(224,14905419600110310195234),(225,123708548259985),(226,873793445264703622),(227,873797843311214726),(234,338961451488722772878842636294408990163078),(237,2089335797133173826439968242941962),(239,247607957310063222529385119778),(243,2271877479334687806636249575604240),(244,10847144907794660253702),(245,10847144912192706764806),(248,1121499123834757255),(254,1040455770481967273),(255,1121496924475826326),(256,1035927981128999046),(260,1121523865060548665),(261,14563418204),(263,7248511035),(266,842268247806033966),(267,2312442301262406305528384630046738),(268,132506721951920),(271,9187518998981891260583),(273,9150666051479267647654),(274,133605495619799),(275,50033617747987),(282,10994520702001000833034),(285,277330306866150144393750085666),(287,102266259734699),(288,95669055742090),(289,102266125508746),(290,102266259726474),(298,5838684185),(299,1026919682966642856),(300,32439351566358),(301,6107389969),(304,1121528813870252205),(306,9866182799),(341,8892168412026620747834),(345,2434168957112659673141874459541538),(348,16616688732438838410733783525577801734),(352,11289668611578937106450),(353,73148498570861897797746822),(354,508960090045472782),(361,1089990971020664967),(362,837769598330101906),(363,1089973376620331187),(364,1089971177462849682),(365,3154452505),(371,8523229028602338467990),(385,8892344067806392090784),(394,130304208887976),(397,828762947891413043),(400,75264598469620858474914005),(416,614054529363309102598229131288),(419,15089945614031176138786),(424,75264598474125004972097681),(425,136351858450599),(426,136351858475160),(427,3758481425),(430,265742617873309737),(432,2250768515762013560846),(433,14362820694),(451,6752183927553227538483),(452,7785111597),(463,299615645351229325294250197026),(476,1116994970223255607),(478,14794739153262386675778),(489,7718264919),(494,12027736550504451858438),(496,1040455773166362759),(497,117661167575174),(498,126457260597382),(503,824254950284402785),(506,127558852821063),(507,9187573055923462791344),(508,74961665925842512922214550),(510,2028404386586416956820320298418194),(514,9187573055923462799541),(515,4624936620792319960538468557439124),(516,1819518574713471015),(517,123314123386405015691821122),(519,247615514018863101733507317766),(522,1121520016703504534),(524,18777475341087647869857753289141321762),(526,13691871370),(527,14631395466),(529,6577332301),(532,56631425966121),(534,66528171720760),(536,1026942225639629000),(537,116010826260627),(538,15906611372),(539,132505983885488),(541,1013430876196044941),(543,8892357587951122882713),(568,74961887138098175719964726),(576,8412728725738234290321),(577,116004987035722),(580,6107619413),(587,12470404365078758055954),(588,12470512451469814947858),(589,12470512453668838203410),(596,8120655927),(597,1089990970954121427),(598,981902380739747986),(599,1089988771796639890),(600,1089990970819895442),(601,544998783340478493),(610,1035948325248360595),(617,15053052125886106181698),(620,66528171753532),(621,136904567431383),(624,1116994974383554617),(629,616567590404861637347895599282),(633,972895727079022663),(635,2028471242300489109506482273075206),(643,8855446079355061403737),(644,134704335314994),(648,1121528813869990059),(649,1116978477213294620),(654,2434136767347830231678982132613144),(657,118211795427475),(666,9187573055923462873261),(668,56630755123222),(670,9187505488733100589209),(674,132506654736553),(676,14351864159359312510993),(694,123314123386403915710349341),(696,102814538481688),(697,8043600134498377187370),(698,123313975794438577060413468),(699,72846304054487886520344770),(700,75264524628598618926366880),(702,8412710713539151020189),(706,66526963793980),(707,1117012560395591735),(708,136905573990569),(709,6107512851),(712,66526963793993),(716,463901001343385614),(725,564568668108990981562980106393),(728,194621209362531),(729,981886983817871416),(730,1982691),(748,981868289771388987),(757,968327252373364762),(759,544992186337779753),(761,9187559533578634264657),(762,13282160193960348811304),(763,13282196222757367775272),(764,15053083657681976754216),(769,1121523315976298665),(773,1080992019110232232),(774,9150670554525783654568),(775,9150666051479267508390),(776,14497276099),(792,16108069036),(793,131957033328807),(795,75264524642111064458494120),(797,968376736504135827),(808,1080957378722119729),(815,517964540253012019),(822,616567590404884154246386852026),(823,1121520016703488160),(824,134704335896755),(825,1121514516997619865),(826,9187577558973267247304),(836,13724918087124272185396),(840,136355885498580),(841,134706416484532),(842,136355885252788),(844,9150670554527931400392),(853,66528171884636),(858,15089945614031377539106),(860,9187577554574280925337),(872,14351864145614343323654),(873,247607957051781782249547120655),(874,14499438098204019736582),(875,1825580289944514897476308764278790),(876,14315123789751604543522),(877,131951865233435),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3154403342),(882,75264229273503114548084790),(883,616563661211475943816483635394),(884,3350811),(885,5838921742),(886,8929061902373466005673),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187043),(890,986407080079843475),(891,3186983),(893,6241755206),(895,3186987),(897,163425616307353245215308726278),(898,3350827),(900,2312442300960211771139970346336296),(901,75264524556531677361733805),(902,3186995),(905,3350835),(906,75264044999728158022541457),(907,1035908187906162790),(910,14647165200672710262850),(911,3285353),(912,14942313105852063088706),(913,15052993570294320398402),(914,16175112400),(915,118761685434439),(917,3187027),(921,8892357580805304238225),(922,2028478672963555933725056765018140),(923,1121528812863619241),(924,1080944184179867760),(925,128108541304966),(930,1116972981198831736),(933,131956428611680),(936,1884387),(937,131953543487632),(938,122408203798455938494070850),(942,409875400350056518),(943,2434171435411844410366175868420162),(952,810742502202146832),(959,4462672394016633341968360865579150),(960,1121529912375042229),(975,56630956449872),(976,1121529913314828501),(979,5050921703014625791376205243097282),(981,1080983769819512859),(990,53199119357155448965939336),(991,7932924192900087103622),(993,8855270421928506237040),(995,837749804301860922),(997,7584153680),(999,1080983765054783575),(1000,963869287847886934),(1002,981864992377716826),(1004,1008886590141939808),(1007,6174761042),(1009,1080983763846643793),(1013,7584104539),(1015,7584096347),(1017,517946396431958042),(1018,8855405529915917942896),(1019,517970588104056882),(1020,6510305297),(1021,1035946675981140177),(1022,50033618018359),(1024,1338782651207984607975840436797446),(1026,8929264587446643253417),(1030,62125561430054),(1041,9150593984536695742522),(1050,1085494515534741673),(1058,968382784086392978),(1069,133055538446437),(1102,1094495120471548102),(1103,14026547292),(1104,62128917135430),(1105,990912328236195987),(1106,6980165699),(1107,1085463728873414795),(1109,884803),(1110,74962256289213461228847200),(1111,1085494517279613073),(1112,614090803558139176332473483398),(1113,66497856761726133561598091),(1114,6107389974),(1115,1425559),(1116,7583760401),(1117,1008908577555570715),(1118,8412692696941886718105),(1119,544999334170386520),(1120,100609340956698),(1121,74962256293719262832951494),(1122,7584186385),(1123,463901001410535466),(1124,7583760431),(1125,1080949679992578107),(1127,6107389966),(1128,32438814629902),(1129,544997683829014576),(1130,7584055325),(1131,66524144877606),(1132,9187564043217656315964),(1133,3959881776),(1134,1121523865060343868),(1135,132506722082992),(1136,109962371203209),(1138,136904567079064),(1139,544999333566062641),(1140,1044962122311065775),(1141,1121523864993988761),(1142,1121523865665069209),(1143,963850593868234838),(1145,102264245985338),(1146,707150362641645626),(1147,884771),(1148,1040432131183337622),(1149,9150593984536427307062),(1150,1121530462063755417),(1151,1117015865104793657),(1152,14315123807345938333762),(1153,66196252509633430609363084),(1154,14430003350),(1155,3689646084756601176098),(1156,463924643125338182),(1157,1040432130981970062),(1158,393245),(1160,132506654998729),(1161,15503745190),(1162,544997684231585830),(1163,1008926173768187931),(1166,972895731307700371),(1167,9150670557827942449320),(1168,1035930179346415643),(1169,16711983288),(1170,596756016009297068013580206256),(1171,62128917274684),(1172,123159933321309),(1173,32989308641306),(1174,65289927079803932852248712),(1175,118761685803158),(1176,15906472108),(1177,8892357587952331268290),(1178,684626315781300248),(1179,247607957051772772851671777286),(1180,9187564043226314383574),(1181,32438747447310),(1182,455612715245090992391564951686),(1183,66528171671602),(1184,102266461053066),(1185,136351656902713),(1186,1116994973847191595),(1187,63779392774226),(1188,7584153677),(1189,463924642386993199),(1190,8120623152),(1192,103915594293390),(1193,517946946456313882),(1194,1089990971155439762),(1196,824242854582894678),(1197,7583907882),(1198,131951059410991),(1199,7584055356),(1201,8412728729038447247554),(1202,118211594215559),(1203,1085489020795371696),(1204,544988887400538172),(1207,9187505493132019597506),(1208,74960263838165128617181336),(1209,117270269065076169429549090),(1210,75264561576132710451806408),(1212,136351656902704),(1213,8486326530506415587462),(1214,1121529363693240532),(1215,3691397145),(1216,8892357563211104788655),(1218,72846193360509896198996128),(1219,14564253847),(1220,53332421525578),(1221,458781),(1222,1080987620124303517),(1223,136905439715529),(1224,62128917135374),(1225,7584104522),(1226,1121528813870252208),(1227,50583642390587),(1228,2028466291749516060052333485178886),(1229,8412728726838417309849),(1231,119856431587350),(1232,8486322008206566809616),(1233,517970588104056854),(1234,213009),(1235,3959660566),(1236,53332421459994),(1237,385050),(1238,544997683829080120),(1239,508966138433773641),(1240,7584096348),(1241,180241),(1242,62129655578721),(1243,1085494518957400233),(1245,6510280733),(1246,6510305368),(1247,1000291823649710299248450928710),(1248,596756014607177867081553363110),(1249,127008761258150),(1250,20106885878558996460207921833785753618),(1251,517963990832963606),(1252,1035946675981140168),(1253,136351656902716),(1254,1121528813870080169),(1255,109413756493959),(1256,616567892894588977933727752392),(1257,1121520017039089872),(1259,56630755123282),(1260,5838921754),(1261,130307229155533),(1262,32887555829238513381268620384438596216240074268744),(1263,544999334170427496),(1264,544997684231815238),(1265,9187564043226314096814),(1266,616566985868164852638689968280),(1267,1013430876867133593),(1268,1121523315976364201),(1269,1044962122311319752),(1270,127008761233513),(1271,1121530463808970968),(1272,1425423),(1273,6510305360),(1274,8117409665079062012051),(1275,75264561576132708304060583),(1276,16442425404),(1277,132506990280785),(1278,745501),(1279,1103514964244193426),(1280,73148277209932463661121624),(1281,8892267494516890919078),(1282,101167352037399),(1283,68917073725754515951714461),(1284,891353100192596835057327996998),(1285,1008926172962881616),(1286,1121530461929537689),(1287,47832514355250),(1288,8855094756801476255791),(1289,131956026343536),(1290,50033618018329),(1292,6510215197),(1293,508963389251969098),(1294,1121528814205984976),(1295,8412728728487013326993),(1296,102158511920029105136517204),(1297,954879131560116373),(1299,6107578427),(1300,3959881757),(1301,14160715835),(1302,1035951067315855456),(1303,7785553979),(1304,50033617985565),(1305,1089990971021205705),(1306,8929264583050610270409),(1307,2454431560583041301546289728946210),(1308,132506722107596),(1309,284756435575738605669514952710),(1310,2028456387322249135360833805762570),(1311,15089828501748159987722),(1312,1842027227269890082),(1313,8929061901822569136274),(1314,7969961796231957798986),(1316,7583957039),(1317,9187573055923462873301),(1318,9187573055923462799573),(1319,6107578397),(1320,968374537145409671),(1321,72846082643984215020601369),(1322,56630217678855),(1323,616567288468577162365918314690),(1324,123616539322239865447612450),(1325,247605539200129040543652315146),(1326,2292159900726768337505962799939599),(1327,12507189738243388162054),(1328,1121530462734835865),(1329,6107562001),(1330,14563418203),(1331,6107480078),(1332,1080987070502142048),(1333,96768433111086),(1334,616566985757479887344309108893),(1335,6174760986),(1336,9187564043226448634064),(1338,1515568),(1339,7158178969948368552070),(1340,132506655072457),(1341,136905574121529),(1342,1450044),(1343,132506722107452),(1344,63227757641747),(1345,63228898762839),(1347,8855473083357954695207),(1348,1085468127255666827),(1349,9187564032778806075537),(1350,131951865233456),(1351,66528171745309),(1353,7158129430352400441490),(1354,12027736550504988753992),(1355,66526292623385),(1357,134697892724818),(1360,6107144206),(1361,131956428898385),(1362,1080987619922960528),(1363,7785553980),(1364,11677687867),(1365,127558852821031),(1366,6107562054),(1367,20106926475565551479324354600306679842),(1369,32989308469259),(1370,1121515060645560377),(1371,972895730300936330),(1372,8855274910680699232282),(1373,1121529363693281496),(1374,1121528813870399686),(1375,108807788399861599707005000),(1376,50033282596923),(1377,102158438020457321854566470),(1378,7785554012),(1379,66528171925596),(1380,828762940777127962),(1381,8929206035155875692742),(1382,1085494518957547718),(1383,1085494518957662409),(1384,124806583189619),(1385,132498466873425),(1386,1121523315976626377),(1387,9187505488733838868674),(1388,132506990485703),(1389,972895730301067417),(1391,123615616849935886723506194),(1392,1378133375638200343),(1393,15906463915),(1394,20106926473090276269509791982956380226),(1395,7584096344),(1396,7584153697),(1398,7785513019),(1399,125906296438807),(1400,6577430605),(1401,297137347494716228791800496162),(1402,1040450275608289415),(1403,102264245534735),(1404,72846193360509895997669536),(1405,483376),(1406,1044962122311344342),(1407,75264561580636860640370904),(1408,1121529364297220297),(1409,134706416525492),(1410,483384),(1411,517970588104065111),(1412,118211594469399),(1413,1008926175781945440),(1415,62129387085872),(1416,1117024661197946937),(1417,599232802892935526924194168989),(1418,1013428126947156118),(1419,1450040),(1420,788223397036744726),(1423,15089733922307694616582),(1424,458805),(1425,991285),(1426,753717),(1427,14315123789751940145186),(1428,14942272563556993163270),(1429,8412728729037172129949),(1431,3959857177),(1432,14905419600110645796898),(1433,9150404814659709632569),(1434,819734303528853558),(1435,532372856547274895651708911754),(1436,1085463728873414798),(1437,1085462629361762350),(1438,837765749099577482),(1439,1085463728604979342),(1440,981884779694047246),(1441,6577414186),(1442,9187568546825404866761),(1443,8597218666330316988586),(1444,1040428282355720238),(1445,544755278406032920444406988938),(1446,8265118744350733107257),(1448,9150670557827942441133),(1449,136349106503695),(1450,873796744135131270),(1452,1035946125889290374),(1453,8301872591221211742263),(1454,3689646078708750237710),(1455,7583784977),(1456,1040432130981806140),(1457,1040432681274695830),(1458,7158124910807975280774),(1459,8523413684433464967302),(1460,1040455773166289031),(1461,9187568552323835166893),(1462,3959816221),(1463,15369437304),(1464,517946396499173414),(1465,29922832695026112912244742),(1467,118207567044679),(1468,127008760782983),(1469,66528171851832),(1470,1116992773615460380),(1471,97318390079534),(1472,1121528813870399654),(1473,1121517817747382456),(1474,63779392774194),(1475,56630687957006),(1476,7584153617),(1477,385046),(1478,463901001410535438),(1479,62127104729102),(1480,48384350765111),(1481,1080966175620202523),(1482,3959832618),(1484,837768498281513018),(1485,8412526042313250930856),(1486,56826413423925238221193362),(1487,277330306866150144393750110242),(1488,132506721845420),(1489,1040455773099180166),(1490,19940712116484829814986598075997716514),(1491,127008760971335),(1492,100065222246415),(1493,9150566928848098377817),(1495,72846340947976033335263408),(1496,6107561998),(1497,1094501167717859475),(1498,9187577558973266985127),(1499,6510280721),(1500,96768432914478),(1503,56826413423925238221193367),(1504,1035927977571672118),(1505,842269348727054478),(1506,995390085313699978),(1507,8486313016408595423303),(1508,1040455770549117063),(1509,1044962120163614886),(1510,8412728724089973784721),(1511,96768768532615),(1512,136905372336297),(1513,6789226075725338370219),(1514,102266997956777),(1515,544997684567400496),(1516,9187573055923462529205),(1517,132506655137993),(1518,1121528814205984944),(1519,8929264580849372061862),(1520,72846193360509896266252482),(1521,14026547288),(1522,74961444245104720295116816),(1523,63229502742570),(1524,73148498570862451714842824),(1525,131957033476281),(1526,8043744303020015943879),(1527,63228831383590),(1528,9150422813659485626426),(1529,9150548930945954291766),(1530,9187573047676252905653),(1531,9150670554526656102568),(1532,1117015867252736089),(1533,1121515066753458342),(1535,57181517570086),(1536,69519950035413760782499974),(1537,6752183951195412414550),(1538,1049465171511795922),(1539,96768768655499),(1540,1035947775424593934),(1541,8486475169636828758150),(1542,136904701403248),(1543,74962256293718159898493070),(1544,62129655324743),(1545,1080963972637270070),(1546,68917073721255315042222240),(1549,8929061901823173116039),(1550,1008925627905581208),(1551,596757225045819665082477830289),(1552,63228898762790),(1553,128106460790951),(1554,981870490338205784),(1555,1067455378080784550),(1556,792729752825946256),(1557,66526963794007),(1558,96768767614991),(1559,132502963716201),(1560,16175112368),(1561,614091105974070521880817033383),(1562,119859250954262),(1563,1080966168439021611),(1564,75264635363083714307678358),(1565,1008926173768196184),(1566,544997684231725094),(1567,1121530463808970936),(1568,1121523862846480534),(1570,9187505471138766872729),(1571,1080962878159519856),(1572,1121528813467541680),(1573,1085468127255675049),(1574,132506722107533),(1575,1044962122311319761),(1576,968375087236792473),(1578,8892393620598513311920),(1579,108809485518330779562426408),(1580,9150675030637351862389),(1581,75264192456577260037800087),(1582,8412557571359201657000),(1583,1026919682631073959),(1584,134706416476340),(1586,1090003059340124272),(1588,247606446115881703097323814922),(1589,4462667441652123926058495919726737),(1590,1116992770998689846),(1591,544999334170386488),(1592,123615100178949695544115210),(1593,19940712101622899919530775388484861986),(1595,68915671629080378624761991),(1596,9187559539076192723097),(1598,972895722380910606),(1601,968375087236792467),(1602,1040432681274720431),(1603,69823878640316744065187990),(1604,66195846802871445708161179),(1605,56631426211878),(1606,9187568552323835429075),(1607,1121529363692978356),(1608,517946396499173398),(1609,828762948495548566),(1610,1026919682631098536),(1611,75264561576132708304052391),(1612,119857236893723),(1613,119857236893710),(1614,1035947768780972122),(1615,123159932829771),(1616,117657945169943),(1617,118761685925911),(1618,8264979098123574673466),(1620,66496823744058005491163275),(1621,963872585039691799),(1622,117659959230487),(1623,123314123386405014953541657),(1624,1035926881885814886),(1625,96218407903247),(1626,1094502817254269129),(1627,4966629423),(1628,47832514355238),(1629,136123914136696357036982884273683326713862),(1631,7583793199),(1632,3221610534),(1633,4026982425),(1635,614091407504369007302144311444),(1637,16711983320),(1638,14942313113000029519938),(1639,837766299459616934),(1640,2434178864865948503441732438204450),(1641,7584096304),(1642,15052993577442286829634),(1643,745507),(1644,8120967241),(1646,1237006),(1647,6863017558368784269427),(1648,544997683829014575),(1649,136354072854648),(1650,10847144907794660253719),(1651,981868287690989591),(1652,810742502202146831),(1654,842269899086766219),(1655,282270278373146871828672757766),(1656,1040438178832326716),(1657,12470512453119216607250),(1658,14351864159359312551942),(1659,1121530462734844057),(1661,7584104490),(1662,1085497267669303441),(1663,1117012562409168989),(1664,1013428677374115933),(1665,68917073725751215135105169),(1666,8412728714190879137937),(1667,128104312660038),(1670,270248417060904986),(1671,6510313489),(1672,50031806079026),(1673,91812912316438),(1674,100616656707630),(1676,2028481148842970340620963707944994),(1677,73148535446313658018480273),(1679,14351864157160289263626),(1680,981884784526180375),(1681,6107389994),(1682,1515580),(1683,18777373921608059924081185396179214370),(1685,10884029392041627942946),(1686,66497856833785376934101137),(1687,564568668109027014758045581457),(1688,75264524628598618993475744),(1689,5838921745),(1691,3691102215),(1692,1515579),(1693,7583785007),(1694,108807751488354105707266086),(1695,968375087236817043),(1696,63778184716348),(1697,2028404386283632045547957185093638),(1698,32989308665903),(1700,75264044999732556069077149),(1701,1080987070501748778),(1703,6973711533059362496566),(1704,5369282607),(1705,1450043),(1706,6510305357),(1707,71333523232276441975726225),(1708,14905419604508893634594),(1709,123616834470147793982201890),(1710,123314861323729655803740198),(1711,19940691821695221934719340174572306466),(1712,6107389999),(1713,3959767066),(1715,9150521906047507890285),(1716,1117024657037074524),(1717,14361845782),(1718,96768164479022),(1719,3288653839),(1720,9187523502031762817175),(1721,3691323409),(1722,66497856824778177679360139),(1723,64987511238522682488291475),(1724,222849156487367541195838472207),(1725,1121528813870096557),(1726,53332153016342),(1728,1121530462063730841),(1729,400868200960679950),(1730,12483526717),(1731,1085494517749383337),(1732,5838856217),(1733,68916815309192502525001883),(1735,1116992772810154000),(1736,8855486620552029077654),(1737,66526963793979),(1738,981863890114289680),(1740,1080983767806246939),(1741,53332421566523),(1742,66498484090639526938230929),(1743,3959660558),(1745,8121000024),(1746,824241198402494478),(1747,1121528813870317752),(1748,981902378725490711),(1749,62870636662092568835793031),(1752,614091105974079552172769075408),(1754,247617327739620402908436430882),(1755,297137347494716231541116469282),(1756,981886985562406939),(1757,66498483964537087903039633),(1759,9597173830),(1760,9187564034427402395801),(1761,1121528812796190873),(1762,65288783476248604570755222),(1763,10402054158),(1764,7583957009),(1765,66528037232687),(1766,16949685320931284633034605010952142854),(1768,74961887300283289454911578),(1769,1121529912375025817),(1770,75264192587205291147804856),(1771,16616688715104353277841031299877453839),(1775,594245071879327059109264850984),(1776,1080966171660525626),(1777,1837523630058831938),(1778,66528171802706),(1779,977373488317800582),(1781,517971138664914991),(1784,1116994972639232047),(1785,5050924178590775604089392517693582),(1786,1080966172666880043),(1787,837755302261776400),(1788,981883686357368922),(1789,1080990361923018823),(1791,1117012564557037665),(1792,1040455772025577647),(1793,1747451637175648290),(1794,1117024659184558172),(1795,517963990765748250),(1796,47832715468825),(1799,9150675063618673508408),(1800,75264044999724857205956753),(1801,133600864059416),(1802,119859250954267),(1803,119859250954254),(1804,132503030800430),(1805,69521204589650608743833750),(1806,3221610538),(1807,9150675063626592550962),(1809,1040455771018895529),(1810,1080983763511099452),(1811,131951059927055),(1812,8855274888140710928435),(1814,65893320060420780015976506),(1815,73450656270317760542212290),(1816,9187564043226247004313),(1817,8486484121852985401366),(1818,8597025012095827361942),(1819,508963388580306958),(1820,7158178974346951868550),(1821,74962256293718160435437736),(1822,8486466146491702640742),(1823,93469629595694),(1824,74962256293718160435380270),(1825,1040432681274704047),(1826,1040432681274703918),(1827,123314898239734150616121410),(1828,136905372786883),(1829,55616380669045303061651592),(1831,74962293182680717524852908),(1832,3959832605),(1833,5050914270840438401461761145094198),(1834,7748470262960195641433),(1835,1237009),(1836,100065222516762),(1837,968376736571383955),(1838,14497112150),(1839,75264635367604908268863682),(1840,9187564043226314358984),(1841,837765749099544591),(1843,56825306493165181198278796),(1844,554660008236408864685138469000),(1845,3154460710),(1847,981868287690743863),(1848,1080943082922696718),(1849,8929174493463661822102),(1850,1117024661197520943),(1851,16309264599),(1854,1121528812863561843),(1855,1121528813870227632),(1856,1035930176594927674),(1857,66526963753040),(1858,68917073748282959448973457),(1859,284757342565255735867884191758),(1861,614091105974070521880817033358),(1862,8855473106447900606538),(1863,126454307012669),(1864,1080987068354265135),(1866,9150666051479267565703),(1867,12483526712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16845f0849f0ff5 0xa2c65a8656825b 0x188400c83a3044a 0x36c23c820f09b2) (w 0x1e6c04287930ab6 0x47e08f87850706 0x64243867b128d 0x47c2d0812d0ff6)) (q (w 0x2143c487930f36 0x1534227411f8f2a 0x1e343ef8089134a 0x1fec24e8757090e) (w 0x274c5f0845508fe 0x47c04287890f26 0x36c73b8b008307 0x47c04287930306))) (q (q (w 0x60e44e8224823f 0x131c0c185771595 0x1e6a0c1c5a109e2 0x89400c8aff151e) (w 0x2cac4b1877b0f1a 0x1e4c2d0818307be 0x47e3c48085023e 0x11fc3ab845514c5)) (q (w 0x26cc3ab4183823e 0x127427a80f708fe 0x47c49981830f1a 0x47e3c980850f12) (w 0x2b24240814d0ef5 0x1e4c1d1829d0eae 0x1e0c08f87970f12 0x28a40a6832712a6)))) (q (q (q (w 0x2d7c3ab84810ef6 0x1e5c3c487930706 0x390a0c1c019023e 0x60c3c24203864e) (w 0x9a60fb8c068307 0x156c46e86011c5d 0x96c70942818706 0x1abc3458bcd0eae)) (q (w 0x1e140c187890f26 0x1d5a14cc0850b42 0x19b43228bcd053a 0x168422a82990bca) (w 0x1e143c487930502 0x21408f87970306 0xe0c67889ca8503 0x1e1408f87970f12))) (q (q (w 0x2ad458242818502 0x2f3449a42998706 0x1e243c9832113a6 0x60c3c2811f0f2e) (w 0x1ad472343358502 0xe0c591845f154e 0x179c57d87cb1292 0x1e1c3be83350f36)) (q (w 0x47c3cb87850f22 0x334219ac2810f2a 0x5340bc839f0986 0x361457d8b050d9a) (w 0x8941f3857b0ef6 0xa0419a855b01b6 0x1df43c281830cb2 0x2143c987910f0e))))) (q (q (q (q (w 0x1e5a06dc11f0f2e 0x5e62ad811f12be 0xe4c3bd857b0449 0x16bc3f5418382f2) (w 0x6458987950503 0x1dec2bd878d0306 0x1e243c981790726 0x15c20bcc11f0f2e)) (q (w 0x1d5c240877b13fa 0x36c3c487931b92 0x168422a811f0f2e 0x26ca042c179010a) (w 0x19a206dc08918fa 0x157c480411f818e 0xaec5ca41798aba 0x77e11781de8307))) (q (q (w 0x4063cb81011031 0xcd61d483ab196d 0x2121c6c7411a79 0x19c427a439981fa) (w 0xe9e29389c8873f 0xda2200c3b5077e 0x921c2c385056e 0xe6465044458216)) (q (w 0x149c4e380248733 0x22471b446989fa 0x8cc20b861e88d7 0x11d608b835888e7) (w 0x198a242cbb110e5 0x104c30c87df0d86 0x1c744848aac8923 0x8d4381870107b6)))) (q (q (q (w 0x36c224fc4130c3e 0x12142ad887f08aa 0x14c0278a6f1352 0x123c2468865093e) (w 0x189c3148491092a 0xa0430c88990c42 0x16bc43984130c3e 0x225435e80190d7e)) (q (w 0x12461ad888d10a6 0xe422a84671acd 0x1d12261c873090a 0xe6226ac09d0136) (w 0x146642a888f087e 0x1f7c44a84c1128d 0x642da848d1c02 0x240428c881d0d7a))) (q (q (w 0x8c3dd81590da2 0x114c55089a507a2 0x119422d889910fe 0x26cc2c5846708c2) (w 0x1fa44468853090a 0x1afc03e88730826 0x14665d9801888b7 0x21941ee85c91d0e)) (q (w 0x223442987df09be 0x114c01180f70fd2 0x159448043dd8826 0x1b7c39483dd084e) (w 0xfa401181590da2 0x12140cb8453032a 0x104c3f4888d10a6 0x1de426a80bd10e6)))))) (q (q (q (q (q (w 0xf7603e86bf08b6 0x3a40c28bc513e9 0x116e0e7815f072a 0xe8a09cc139198d) (w 0x1542242c82f1196 0x18da26ac3690cbe 0x33da202c261080a 0x5ea28fc34d0d1e)) (q (w 0x30040bd45258136 0x96e12d87748a63 0x5ea299cb5f1049 0x1404207455f9c02) (w 0x158e2478a4e8a03 0x37922b8c5130f6d 0x18ac3644577891e 0x55411345678ace))) (q (q (w 0x1ae04d806a844f 0x6204dc4a50031 0x1a3400c42cb8596 0x166e33b8018894b) (w 0x1a4a2cec6590d21 0x19642da459f8cb2 0x16d633580188b47 0x12c216cc65905b1)) (q (w 0x196425544b18cb2 0x12be32c84ae8957 0x622e8c6590d81 0x196416b42d185a2) (w 0x1756345801885af 0x2b2a2f0c65912f9 0x293400c46138cb2 0x197e52580188c9f)))) (q (q (q (w 0x263a335c6591469 0x1964519466d8cb2 0x19de3c080188ce3 0x290a342c6591689) (w 0x19644ba46878cb2 0x1a3632c8aba8d17 0x3192348c65913ed 0x196462c46938cb2)) (q (w 0x1ab632c8b028d3f 0x383a35dc659192d 0x196470f46bd8cb2 0x1b0e32c86ec8d83) (w 0xb4a190c3210031 0x196473942d38cb2 0xb0e32c82c28ddb 0x62380c6591009))) (q (q (w 0x19646464225844a 0x1c6e32c8b6a8e33 0x346a38ec65917d1 0x1964630472f8cb2) (w 0x1d365ec80188e8b 0x323a1a8c3510031 0x14d400c47778cb2 0x1e0632c89548a6b)) (q (w 0x623c3c65913fd 0x13ac00c478b97ea 0x1e6632c8a5689d7 0x216a3dcc6591401) (w 0x1e9c00c47cd8cb2 0x1f9632c8c1a8f4f 0x5fa0eac65903a9 0xfdc00c417f8cb2))))) (q (q (q (q (w 0x1e863d0801887ef 0x2c4a3f3c65917bd 0xec00c47ff8cb2 0x4b609680188077) (w 0x6209cc6590271 0x374c00c4405880a 0x19667428a1e8033 0xd94401c2490745)) (q (w 0xca418286d906fe 0x232c4174365865a 0x206e0cd8902900b 0x19cc08b852f073d) (w 0x12c21cfc34b11fa 0x327c7464673954a 0x213e2b48a6e9063 0x1782428cc2f0d45))) (q (q (w 0x19c6ba485b8942 0x1f9e0fb87e690c7 0x186a438c5af0c35 0x188443ec039193a) (w 0x1b2a445c2291113 0x3a045ca83830cba 0x188444586bf0c36 0x1c744e4465d8452)) (q (w 0x15641e584ae9117 0x2c12e84351262 0x2fec71d44af80ce 0x1a1c27683150c92) (w 0x23a47008701050e 0x18c00585a303ee 0x39aa276c25d047e 0x2cdc3f3489383ae)))) (q (q (q (w 0x3a40c647e783ee 0x226e19886a2912f 0x9ec288489d8cf6 0x60c40e48a99702) (w 0x2bb427041839066 0x2e605c85dc919b 0x60c33d88cd0d45 0x13b445480b90bca)) (q (w 0x18842e88631095e 0x19742d18ae30452 0x20920c1c25d047e 0x19242ee44af8072) (w 0x14bc08e44ed984e 0x23760858310919b 0x14a42d048e38576 0x82c45b84f491e3))) (q (q (w 0x3c2105c929193e 0x12c410588f106aa 0x130c3bc40f18b3a 0x327c2d084fd0d4e) (w 0xac04c89431bfe 0x1afc078818d01da 0x192418a817b0c3a 0x17745d185e50bfe)) (q (w 0x18844f1818f16ce 0xc32e85a30452 0x18c02e80670016 0x10d411e837306e2) (w 0x18c449884390796 0x9ca076c25d0306 0xa2c3248bcb03ae 0x8a40d1817b016a))))))) (q (q (q (q (q (q (w 0x2be411e806300ba 0x16846f3800f0b8a 0x3b44db84350872 0xc318865d0b46) (w 0x9740c189310796 0x38c4099813881e3 0x168457c80f10686 0xdcc1b8800f0b8a)) (q (w 0x24c421c83cb086a 0x168c07689b7062a 0x9740c186310cba 0xd0c45b8c8681e3) (w 0x26dc18a823d0b8a 0x18c432e85a301da 0x1ee2099c25d0306 0x2fe432480b5184a))) (q (q (w 0x168c4db804713d6 0x63c45b83f8831f 0x261c620418f8d7e 0x2af4730834503aa) (w 0x63a0eac9b70bf6 0x18c02e80f10266 0x1afc1e584b10872 0x26dc18a81d50016)) (q (w 0x18c449883c501da 0xc0c1823d04ba 0x5ea031c5a30cba 0x63417a831d1126) (w 0x3b44db831500c6 0xdcc11e84350c62 0x19c02e818306e2 0x19742d1825d0452)))) (q (q (q (w 0x68c57c8c9e80bb 0x1a9a031c0b51bfe 0x9f41ee8ba3034e 0xbfc06980cd00c6) (w 0x1afc1aa80471286 0xdc444b8bc906e6 0x1aac671406386ee 0x4e457c40679252)) (q (w 0x18c07280670b42 0x8a431085c50c3a 0x167421c83c50d7e 0xdcc3f388a90796) (w 0x2f240db88970bca 0x17fc18a83c10c92 0x19742d182410172 0x10d449884410c62))) (q (q (w 0x174121837706e2 0xe4439405d84ba 0x1884114803880c7 0xe2c64c836a80cf) (w 0x218c03388250f5a 0x2f5418a82f305ea 0x90c21a823f0452 0x17405d80b704ba)) (q (w 0x18341658bd281db 0x1714544803b062a 0x18c405d823f0486 0xa2c72740f184ba) (w 0xd8a099c82511b6 0x1d5427e80f709f2 0x308c39e86a7061e 0x13b42d885e503ae))))) (q (q (q (q (w 0x16b409985c90172 0x20e4434880f0c36 0x18c411f82290c42 0x2dc12e89310842) (w 0x17407680f10176 0x236c25740b980ce 0x19c198880e81db 0x2dc05c832701e2)) (q (w 0x8a4310806300ba 0x1e2a031c05d016e 0x3b2033c74d0ea2 0x144461f828b064e) (w 0x8fc0bb8315094a 0x18c403189310872 0x17405d80b704ba 0x3b205cc6210452))) (q (q (w 0x309c145864914f6 0x8a431080b90402 0x19c25282430006 0x2ec11f8177062a) (w 0x18c403189310872 0x17602e80b704ba 0x190a031c5e71841 0x1bb427a40b9974a)) (q (w 0x3c62368d2681db 0x4ce4178ae7104d 0x204209ccae71031 0x32420c1c81915ce) (w 0x63e3cb8819065e 0x26ec4a185291021 0x20743d184fd085a 0x1e8c27e89ba834f)))) (q (q (q (w 0x149c105c81103ab 0x32b429c41a7834e 0x14ec656423f902e 0x1afc4d388068483) (w 0x13f44e3880f0f46 0x82a12ec1a7004a 0x69e0d3825d0482 0x18e43108c551031)) (q (w 0xe4c48686cb0516 0x2b440c420b8bca 0x82e105899a8483 0x69c40e89430859) (w 0x754408820b09fa 0x69c40e8c6d0d42 0x13f440588150f46 0x1b4467a8ab2834f))) (q (q (w 0x1b643168abe83ab 0xe0c36581d50e82 0x2afc1c880ac83ab 0xb04387871f0dde) (w 0x24fc33185cb03aa 0x1f0440984df07da 0x19ec35082131012 0x42427e842d0672)) (q (w 0x28bc40341d5820a 0x6ac21f86bf1032 0x82e012880b102a 0x1c8c39a8a4109b1) (w 0x7544e384e30916 0x94210820b07da 0x1f0440985291336 0x5d440588151012)))))) (q (q (q (q (q (w 0x1a84109858d034e 0x250c27e842d0cf6 0x75627e8697085a 0x32b438a89b30ec1) (w 0x207429385370a76 0x69c405881503aa 0x754532881083ab 0x60a105c6bf101e)) (q (w 0x207212ec4fd03aa 0xe9218ac4fd0102 0x1a6c391837f14b2 0x9e33e867f004e) (w 0x20243e088131a31 0x29fa1a1c1d51022 0xcf412e834306fe 0xfc401386a50672))) (q (q (w 0x115421383150bca 0x204c40e85970b26 0x204427e88090f82 0x9e105880703aa) (w 0x60607781811a5d 0x2cac07781351a5d 0x2bc2d541358082 0x2be0208b2b00ea)) (q (w 0x1d44cd81810279 0x6063368a06827b 0x9540ac8943017d 0x204c09380ff0a1a) (w 0x97640e88090f82 0x11c218ac19f1a05 0x16b446143439286 0xe2e55687eb07a2)))) (q (q (q (w 0xd0c1c580b7101d 0x11fc40c81d5102a 0x34145f9845507fe 0xc54240819f1c22) (w 0x1e0a18ac8151016 0x15ec407802504ba 0x120470883150b4e 0x67c40a880b1a0a)) (q (w 0xc56582880684bb 0x114401283d10c25 0x16045d4846b08ce 0x9742d287610af6) (w 0xd0e40b881903aa 0xe445e086230249 0xe9419d83370746 0x1d84045829d16be))) (q (q (w 0xd0c0ce819f0f06 0x206440487c11026 0x168422a80da824b 0x2ea40cb8cad0677) (w 0x18a424f43438ec2 0x12345e084230c32 0x162c2a9854f02b2 0x205c4048813132e)) (q (w 0x204c0458a630826 0x203c3b088090f82 0x6741a1855b0af6 0x153a1a1c25d03aa) (w 0x2c1c084881d0a02 0x9473e8227091e 0xf9c23c880f182a 0x2cac2c1857b032e))))) (q (q (q (q (w 0xd0c2d28ba90ab6 0x204c40b812504ba 0x75440588150f82 0x32b43ff833a824b) (w 0x9743b089b3087e 0x4940ea880b102a 0x119c5d48bb0824b 0x49440c825d0ec2)) (q (w 0x7542d04125901e 0x32b219dc1250af6 0x26cc2d280db033a 0x75412e857b0ec2) (w 0x49619d8455024a 0x2ea219dc57b0449 0x97640388cf04ba 0x9744078125016d))) (q (q (w 0xd0e0ce89e684bb 0x97609280bb04b9 0x222a1c5c8ff0741 0x2b6456643c18ce2) (w 0xffe198830c87f3 0x51221ac28f1abd 0xc2a21cc1c9046e 0x2b92220c30d19ca)) (q (w 0x109c2b586a107e2 0x207463685930b2e 0x202440985c913c6 0x20640ea881109fa) (w 0x13f45f143f18b46 0x92235c1d51022 0x29d2238c4fd047e 0x265461f84798516)))) (q (q (q (w 0x11ac1e784cf08e2 0x202c40a853d15ae 0x13f42cb84631032 0x36d2238c1d51022) (w 0xa2c3f683a305b6 0x1f044098995115e 0x1d84238823f1012 0x118c232845d1032)) (q (w 0x13f42cb859308d6 0x2b5c01281d51022 0x202c40a853d0f06 0x122c2608662847f) (w 0x8fe11f802685b7 0x75440884fd15cd 0x11ac1f88bc088d7 0xfc44ee881688e3))) (q (q (w 0x1d1c23880270d2e 0x11741de872d199a 0x204c2cb89bd08d6 0x204427e85930ad6) (w 0x202411f842103aa 0x1d841548e7e877b 0xfc623184651032 0x11ae0b0816502e1)) (q (w 0xaa40cd8c6b1b56 0x2b9c23288190ec2 0x165c22a85930ab6 0x15041de81a709fa) (w 0x204411f83cb078a 0x144703447183aa 0xfa401181051202 0x271c467855d02b6)))))))) (q (q (q (q (q (q (q (w 0x165c238880f0356 0x204c27e80250b26 0x75440888090f82 0x82c403823f0842) (w 0xa0c47080b480a3 0x2741548a8b0486 0x2b9c3b0881900ea 0xf144058003176e)) (q (w 0x2d62cb84550796 0x5dc15482011405 0xfc405a8b350272 0x144297859708aa) (w 0x75440881a709fa 0x9c10583bd047e 0x14617682d6804f 0x2d61e485c313d5))) (q (q (w 0x2d209cc4c70955 0x39fc1e740b58b82 0x2a8a0d3c53f1c92 0x36920d5c455132a) (w 0xbdc31b41d581ee 0xa9c1518da713de 0x8fe67f887e8417 0x21ca141c3cb0b39)) (q (w 0x24e473e42a78826 0x262c3d942ed9cc2 0x271c43543bd833a 0x195c23f87708793) (w 0x7340e9828b0522 0x221c2e285c303a2 0xf2405d43e98526 0x3fc1d083831056)))) (q (q (q (w 0x1e4c27e83270fa2 0x2984665892309b6 0x74c0e881cd0b8e 0x2ec2d785768793) (w 0x32c41e4888f10d6 0x7340e981d10fa2 0x123c513882a87e3 0x7340e981d10fa2)) (q (w 0x156c0ce816e8843 0x293c2a880dd0f66 0x1e4c24384ad01a6 0x108415882550b36) (w 0x20ac1c1815b06d2 0x171c2e087d107e2 0x7340e8886b079a 0x28ac2cd43f183a6))) (q (q (w 0x171c2e083690562 0x11fc392442182b6 0x74c0e689a50ee2 0x11d4192447183a2) (w 0x221c03181d719be 0x10841b482b108e2 0x7341c18cb1111e 0x20ac0ad81d103a6)) (q (w 0x10861f883c910d6 0x14a4353833f0f25 0x27841e8861309fa 0x223c1e685e70b5e) (w 0x108405d83f10792 0x74c0e681d11962 0x11c61458c30879b 0xcfc3c985290051))))) (q (q (q (q (w 0x221c23883a5064e 0x223c1f88421079a 0x2aac13b40298792 0xfa42e185c10132) (w 0x170401488e902f6 0x340453740298b86 0x2bbc0c881a10a52 0x21ac5568455061e)) (q (w 0x7340e981d119d2 0x2d426d8b33102a 0x75c0e881d3039a 0x17042e180290bba) (w 0x2d62e185c107ea 0xc3c07b8b1515dd 0x74c0e684db1666 0x2cca1e4c81503a2))) (q (q (w 0x7340e983271246 0x14ec66543cd83a2 0x2d453343f191ca 0x253205ac86b1106) (w 0xfc4447881508e2 0x221c48a80b487eb 0x21741e483d107ea 0xfc444783cd1972)) (q (w 0x2f1a05ac029102a 0x123c27383d10bbe 0x7440e685c103a6 0x20aa1e4c1d70b86) (w 0x21ac1e480bb0ffa 0x74c0e887d10216 0x2d40148815039a 0xef411285a48793)))) (q (q (q (w 0xf341e48aef0a52 0x35bc0cc43bd8052 0x2ec415815b11b6 0x2d41e6886b077a) (w 0x177444143bd8052 0x17041de869f18de 0x74c0e683cd0b86 0x223c05a81d703a2)) (q (w 0xa41fa888707e2 0x2d6582882a8053 0x221c1dec47115f5 0x223c4158383015a) (w 0x1afc01480b709b6 0xf3405a43c98052 0x2d601486bf0602 0x2dba1e6c6bf0051))) (q (q (w 0x337c44381d7187a 0xe841d1832708e2 0x170c2e088e91962 0x20ac1c180b5102a) (w 0x74c0e883c90fa2 0xe8a05ac3cd039a 0xe0c05a817b07d2 0xa405b83cd1056)) (q (w 0x2d627e86a08053 0x170c326845513e5 0x21ac01488770b8a 0xef441541cd8d7e) (w 0xc9c66f41cd839a 0xcc428289ac83a3 0xef608d87e483a7 0x23aa078c0f10b29)))))) (q (q (q (q (q (w 0xa6c20c43c98696 0x334c57389b115d2 0x21dc42087db0b6e 0xa60e688870052) (w 0x371a016c19f0059 0x32a20e6c07d01ee 0x36542ca43cd8336 0xa424043e98eda)) (q (w 0x247c317860c87e3 0xf3e01483ce87eb 0x230a20cc0291179 0xa449944218052) (w 0x11d601489d088e3 0x29c2240c02912dd 0xa4008448b8052 0x36014800c8023))) (q (q (w 0x261224fc02915ad 0xa42be44ad8052 0x48e0148122895f 0x2f82261c0291799) (w 0xa421844c78052 0x133e0148bae8863 0x317226dc0291735 0xa461944df8052)) (q (w 0x14060148c7689db 0x352202cc02900b1 0xa468245118052 0x14f60148d8a8a6f) (w 0x307a29fc0291929 0xa44b145418052 0x15760148b2a8aa3 0x1cca2bbc0291889)))) (q (q (q (w 0xa4003457d8052 0x576014815c800f 0x305221fc029087d 0xa412b45838052) (w 0x169e01486e684af 0x317a203c029080d 0xa44e045ab8052 0x17060148dd48b6f)) (q (w 0x26022e1c0291c21 0xa43cc45c58052 0x177e01486368b8f 0x1e9a2ffc0291d15) (w 0xa42bc46318052 0x18de0148d308af3 0x4b2324c0290cb1 0xa4492412d8052))) (q (q (w 0x196601487fe8c9b 0x101201dc0290075 0xa453644058052 0x4d601481348cbb) (w 0x4f2057c029015d 0xa40c0413d8052 0x69e01481a68303 0x126a014c0290415)) (q (w 0x139c25b80c914be 0x13404a83d70a72 0x355a064c1970326 0x23fc507420b8542) (w 0xe8c2608cd08543 0x126e553895f0742 0x73c1a285010149 0x140618383a48983))))) (q (q (q (q (w 0x1a6e1d683af1bc9 0x187c1148dbf0509 0xa161d783ab0752 0x18844a68a1d10a5) (w 0xea422688ab08aa 0xa16142828b0756 0xa1434fc33502f5 0x12bc0b08188850b)) (q (w 0xeb41d58ac08dcf 0x113456986188e2b 0xebc1d583a90b9a 0x264a142c285108e) (w 0xa1442583af0756 0x1c7e2b08584850b 0x4b238ac7151071 0x2dc38a4725844a))) (q (q (w 0x19a238ac0bb103e 0x1cce38a83ad075e 0x29440f4387870e 0xe8c1d2835f064e) (w 0x20242e981d70e66 0x211c1d483af050a 0x9bc14387f08e7b 0x174c0eb873d0516)) (q (w 0xea40cb819300fa 0xe1c07b8847075e 0x20241d783a9108e 0x32cc0cb4387850a) (w 0x2cfc3b2473d874a 0x2284232807d1096 0xeac1d4844d08a6 0xa1440481f7107a)))) (q (q (q (w 0xcd61c383350fe2 0xe1e429869b0e29 0x168c5c089931095 0x7dc38a83af0756) (w 0xe1c14288090d3e 0x3dc2938d6a8757 0x75c2f283250d5e 0xac433c85d3114a)) (q (w 0xeac42387330cc6 0x1c541d683af0752 0xa144048387066a 0x13040f8853e850b) (w 0xcd62748bec83e3 0xe1e04781590329 0xea614280f918e1 0x274a1d5c5a30175))) (q (q (w 0x15f432943ad8986 0x17342798668875f 0x13ce030882e8983 0x1a9c352867f0475) (w 0xa3414786e08ba7 0x1f45b289f08cff 0x39e25080e68d37 0x3c234fc73d02f5)) (q (w 0x12a441740f1850a 0x2d7238ac8191132 0x9dc0d685011026 0x1cce1428b8b0132) (w 0x24436847658526 0x347a048c285012e 0x25e14289ab00a6 0xb84593809104f2))))))) (q (q (q (q (q (q (w 0xc3c185894d0186 0x206454388991622 0x39d43b288850fc2 0x17341f586a08123) (w 0x1bb42ac45ed8bda 0x16ec2dc85cc8ecb 0x1c2e151870a8edb 0x6b40d98c8b0fb9)) (q (w 0xb1616281968f17 0x1e4e1c38d1f02f1 0xa142cb859308ba 0x5e41f58aac8f33) (w 0x28f23d3c2850b1e 0x88409f47b3850a 0x38c294819d125a 0x1ee647c817a8443))) (q (q (w 0x367a3e8c8050741 0xadc124820d1bae 0xda41b587d1090a 0x20bc44287e10326) (w 0x121614288050f6e 0x5a40a380bd016e 0x834384416182c2 0x17d2384c3a30742)) (q (w 0x1d473347d18e92 0x139422485968fb7 0x3fc0cb85070fcb 0x141e43d88610f2e) (w 0x20bc4028b9306d1 0x21ec39781508fcf 0x15ec189834b0f86 0x66c0b7857f080e)))) (q (q (q (w 0x4c5aa80d1016e 0x58416480050016 0x24f40ce8aa28e5f 0x22441d08327170e) (w 0x1fb40fb8b3c8fdb 0x4c5aa80d10392 0x324a3f6c0050016 0x2243f68c470f86)) (q (w 0xe0c397877504ca 0x4c5aa82b10fce 0x218441780050016 0xd2c44c472f8592) (w 0x156c2bf840709b2 0x1edc0cd816f0706 0x5ec04c8e711ca2 0x34415881610e5e))) (q (q (w 0x14005801316aa 0xb2616480b7105e 0x101e40c8d330ee9 0x66c2bfc9a70f6d) (w 0x104373857e8e5f 0x2d54068872f0276 0x42c002800b0026 0x14440c882f080e)) (q (w 0xb2405b82d705d6 0x4040c7405190c2 0x14443080b7105e 0xc4c73184528203) (w 0x189c30a8c390f66 0x136436786811132 0x22143f080bd0d9a 0x14005801316aa))))) (q (q (q (q (w 0x4ee41782330706 0x16842a18d251871 0x307433a86c0831f 0xf2c1f18e01031e) (w 0x156420e842f078a 0x2e541c1813b0ab6 0x2d5415881610b46 0x37c002800b0026)) (q (w 0x14443080b7105e 0x36240bd41018202 0x218402887970202 0x5ec7298e3a8203) (w 0x168c3808b951bea 0xc0426286f50b92 0x2d5441782b1016e 0x4ee002800b0026))) (q (q (w 0x1e5a0c7cb110d79 0xe0c0c7852f1986 0x2dc40c84f509fa 0x4c5aa81010276) (w 0x20bc06f80050016 0x10240f286dc8203 0xa140858a0f0622 0x101e5c984848593)) (q (w 0xa1449d86d304e5 0x40417882d684e7 0x1ab44c642d7816e 0x14428387e70b3e) (w 0x40417882d70276 0x14605b86bf0562 0x1cf2080cb851121 0x4040fb8c85064e)))) (q (q (q (w 0x1e5c07f8b8b02f6 0x1b744df410190c2 0x55c04a86610277 0x65c273850b0a1a) (w 0x22446fd85390326 0xa1407f88850fc2 0x7dc2d18ba285af 0x25432d813a8813)) (q (w 0x404285850d02ae 0x14e40c9819709ce 0x2f44488dfb05ae 0x1afc41788850fc2) (w 0x218407f8051016e 0x5ec20482850f2e 0x143cb80ff1716 0x10ca080c861016e))) (q (q (w 0x3840c4816f05e6 0x101c071819d0af6 0x1afc05b8161017a 0x4f209dc10f00a2) (w 0x4ec08040af815e 0x2bc21d8b4a8203 0x38c0ce857b030e 0x17a09dc00b0026)) (q (w 0x36413185590a6e 0x15ec09d8189030e 0x4c2bf80e3033a 0x17e35f882f02c2) (w 0x1e5c40c82bb12fd 0x2064085805f01b3 0x2dc35f882f0202 0x1bec2ca405f90c2)))))) (q (q (q (q (q (w 0x102c0f4845707ae 0x1f9436e86df0dfa 0x64c0cb8157012a 0xc4410382851716) (w 0x22143f080bd061a 0x20bc15d805f10f6 0x218408580b70d7e 0xa2c3de87c28203)) (q (w 0x2d740cd80411c96 0x5ec05080991ce2 0x22143f0800b000a 0x542020c285021e) (w 0x206a050c8f903fe 0xf3c04c8e7100ea 0x284251817b0082 0x43c20380e301c2))) (q (q (w 0x21ec28381011032 0x2f4009800500be 0x14405b86bf02c2 0x14469c8c828083) (w 0x17e35f882f0082 0x3646bb80e3080d 0x20bc0b080bd00be 0x129c02880b70d7e)) (q (w 0x14a427a40418082 0xfc450a886080a3 0x4c05d882f04b6 0x17e3cb804110de) (w 0x2ec29b825b105d 0x17c020886f0026 0x1043d588c080bf 0x2864178383105e)))) (q (q (q (w 0x14340cf85c31131 0x1f8404589c70eea 0x1e5c142886f110a 0x5ec00980f7021e) (w 0x17c02080a100c2 0x38409c818681b3 0x2a5c3cb80e3015e 0x1dd40cf85c31132)) (q (w 0x135c24780d90116 0x21bc44287e10026 0x57c167806102f6 0xa1402f80410142) (w 0x1f0c1cb8188815f 0x3660af80e3033a 0xd6429381810a21 0x1dd2080c01313ea))) (q (q (w 0x364080819f06ae 0x396c0f98659064e 0x21843fa863b12f6 0xb3c030817b015e) (w 0x2c00980050142 0x4c29b40a180be 0x21842478b90815f 0x10443784fd0a52)) (q (w 0x36602f80a11032 0x17e02f80410f9d 0x1141e284030b05 0x2184088892d0442) (w 0x67405780d900be 0x26ca022c013000a 0x1dd405088190732 0xfc44304045808a))))) (q (q (q (q (w 0x116009804500be 0x11602280411425 0x24da02fc2850f25 0xa143aa40a1850a) (w 0x61428000815f 0x1b7a06cc2850db9 0xa1451f4101850a 0x4e61428720821f)) (q (w 0x1c8a09dc2851201 0xa14378413d850a 0x60614286d082c3 0x2b7a0c4c2850da9) (w 0xa143af41f3850a 0x98e14287348443 0x2c7a16bc2851651 0xa143814357850a))) (q (q (w 0x76e14281da86b3 0x5221e2c285146d 0xa146664149850a 0x10261428cba8807) (w 0x232217c28519a9 0xa1468f408d850a 0x10ee1428cf48867 0x33ba242c2850dad)) (q (w 0xa146bc44a3850a 0x141e1428b5c894f 0xff2286c285195d 0xa1415c43fd850a) (w 0x2fe14280be8573 0x1472288c285120d 0xa14205451d850a 0x134e14284d28817)))) (q (q (q (w 0x15b229bc2851bc5 0xa140454543850a 0xace14282b28117 0x350a2b6c285155d) (w 0xa14400457f850a 0x152614285488b07 0x36d2036c28500d9 0xa140bc459f850a)) (q (w 0x12e142804a82f3 0x3220efc28503bd 0xe441e240c9850a 0x116e005845a850b) (w 0x18da2d3c4010b4d 0x7ec34346158cba 0x1ec43ce808a8c77 0xd841d146598eb2))) (q (q (w 0x31041a28d7086c3 0xdae0a6836a8cb7 0x204232ec1c90401 0x2e82356c7a31432) (w 0xc42367cc071846 0x93c11d46d1857a 0xe841d2845d05d2 0x1b4e74186a50d4e)) (q (w 0xd6236acb7708a1 0x104c5a18619049a 0x1b5e0a389aa849b 0xe8c109837d18e5) (w 0x1d1a109c645074a 0x1f940cb41398272 0xe4419e86d88dbb 0x1b7e59183a3074a))))))))) (q (q (q (q (q (q (q (q (w 0x2cfa373cd890f09 0x3fc3ab409d813a 0x20b465589a28de3 0x2a042534703904a) (w 0x2ae2390c9a307ae 0x10cc36c47239726 0xd9c02983688e5f 0x8cc1ae82b886cf)) (q (w 0x221457d87f3119e 0x60436c42338fc2 0x1cd6311803886bb 0xb542cd8695181a) (w 0x2dc12187d5039e 0xf0c1da81bb0452 0x24141b142d5836e 0xaec18880f70216))) (q (q (w 0xec42f181d70f8e 0x9121e1c1bb036e 0xf0c405859b9c02 0xf0e0db83b10376) (w 0x6ec1e1859b05a9 0x9e216ac1b70762 0x5ec04c891303ae 0x8a40dd83b11c02)) (q (w 0x1afc16a43c3836e 0x241407b83108b37 0x1f7c30f88ef0cc2 0x75c20980bb07a6) (w 0xec40dd82290bc6 0xf0c0b882d5036e 0x166c3ea87d90ac2 0x1844294811c82e3)))) (q (q (q (w 0x1f541e988ef120a 0xb541e180bb0b36 0x1f520b8c171036e 0x8a412286bf01ea) (w 0x91216ac1710e2e 0x103a122c2d50176 0x89c3ae850309fe 0xb561eb8b07091e)) (q (w 0x3d21e1cd230f8d 0x1f540b887170452 0x56c05d88208b37 0x358c3e34695836e) (w 0x1f5411486950176 0x197459e459b8b36 0x1afc2cd465d8486 0x2cf40eb8bee8d2b))) (q (q (w 0x5c438b83d7016e 0x1a542cd807d048a 0x238422a81a48e7b 0x197427e89590b2e) (w 0x24141218941167a 0xec41da83bf09e2 0x1f439e88ef0b1a 0x5c412280890ece)) (q (w 0x21320d2c695036e 0x1744a08be719fa 0x8a40d2883f016e 0x1a5404487670e2e) (w 0x6960db81710b36 0xe9c27e85970fb1 0x11545c388ef1cba 0x2f9c4268653123e))))) (q (q (q (q (w 0x17412189410392 0xed41df8229016e 0x6940b88717036e 0xf5c22941718d7e) (w 0x1f5434a83c2834b 0x20620b8c22902e2 0x4c0b841b79c52 0x36da121cb3714a2)) (q (w 0xe9457382e307e6 0x127c4f742458746 0x1c6c5d043c39cfe 0x127c6d344f18bf6) (w 0xf0a2cdce491cfe 0xbde2cd8e4905ee 0x652173c2e716c5 0x8ec351459b80fa))) (q (q (w 0x113c21285948cbb 0x2542c1442588ae 0x1a561c38197116a 0x28ea156c2ad1b0d) (w 0x91238dc195012a 0x94e322864304a6 0x190e1458b311c89 0xf6e04a83db08a5)) (q (w 0x1cf653387e308a1 0xa2c154873302f5 0x64c02f871a8eab 0xfac0c0817880bf) (w 0x1534226844f003e 0x4321f5c38702aa 0x22d404a810d8312 0x4ea227c387119e)))) (q (q (q (w 0xe1c21987990a1e 0x17e22e805e8ebb 0xdf41bf820503cd 0x1d7e0be894d11ae) (w 0x1e3a0fdc1fb16d1 0x15a42894793810a 0xf3a289c69709b2 0x87412b456987be)) (q (w 0x254a10ec2870512 0x3bc1e642579932 0x9fe13f817a81df 0x36ea143c6e10279) (w 0x148c27a83cf01ba 0x5ea071c11101c6 0x18cc3434111914e 0x45c56d834b0d6e))) (q (q (w 0xf36154817a8513 0xd5a291c2930a0d 0x7c5f74633812a 0x15430f4799803a) (w 0x26ec433405380a6 0xb5c59847bd8f5a 0x41426e81f28f87 0x1376151817a83e7)) (q (w 0x5ea11bc23702f5 0xe0c46041418282 0x1f4c064886c8fb3 0x1f9e1c18cc28fcb) (w 0xe8a05fc04d017d 0x3a540bd47ed86fe 0x1fce1e988728fe3 0x2fa3fec0530329)))))) (q (q (q (q (q (w 0x203c0c981971cde 0x5ea05fc7d310d2 0x1b7443c47ff9422 0x167c66148018a72) (w 0x11541458994900b 0x2b0c395813a9013 0x165c37d856b08ba 0x5dc0bd48158b26)) (q (w 0x65402a81a49037 0x11744eb8137011e 0x164c2cb81090df6 0x1bf240fc3d70a72) (w 0x7a60f4882b81b2 0x371241cc8bb10cd 0x2edc3b0483d869a 0x1c063808e3a9083))) (q (q (w 0x1dca423c0410e71 0x26f2425c8171a66 0x217641288539046 0x207a431c5e51841) (w 0x42c409810b0f82 0xa8e151843890d7 0x200221ccae71121 0x16ec09d480190d6)) (q (w 0x16bc04a85cd0302 0x1bec5408417170e 0x26c41eb8a1b08c6 0x11b42cb486b8f16) (w 0x21bc12d84f290ef 0x13ce299876a84b7 0x141a025c4670095 0x364598453392ba)))) (q (q (q (w 0x221e1e9880e9107 0x1e8a350c5e50d41 0x27640b3488f84ba 0x224e10e8b6282cf) (w 0x21ec450c3830935 0x2102452c7d710ea 0x141436e484191f6 0x210408586eb16a6)) (q (w 0x34ac220484186c6 0x22be0f9840a9157 0x22de13c8c3704ed 0x266245dcda31119) (w 0x13f435348bd82b2 0x7dc17388928d4f 0x1654223855285cf 0x224e1938e968aa7))) (q (q (w 0x65407b807d05cd 0x45c07648c38326 0x15844de8ca509fa 0x7dc0ad883310ba) (w 0x80a076c8c31072 0x209457d8b050516 0x33643ae40ed81da 0x35544148833100e)) (q (w 0x9c51584f48407 0x19761c8865c8ebb 0x19ec59183a519b2 0x1f14270883302fa) (w 0x217641c815b1b72 0x154e0ca85610aa5 0x21fc46dc4a91021 0x21742a9882711c3))))) (q (q (q (q (w 0x217607686350b92 0x1194472c4fd01b5 0x32443af85d31b52 0x336415d817d049e) (w 0x21cc40785110662 0x1f4c4348867104a 0x18d42e480ed10ba 0x143c09e40ed84d6)) (q (w 0x15844de89691482 0x355466c8507051e 0x233c41c88291066 0x5ec04c86e31356) (w 0x226c0f545d381da 0x4f437c85f50cfa 0x8408081890e92 0x19f649d8189851e))) (q (q (w 0x2e2c1b0815702a6 0x21cc66c84251356 0x174c4348867104a 0x3b40bd80990dc6) (w 0x209a076c6350b92 0x27143ef42038406 0x20a44198c2b0b22 0x5546aa8561137a)) (q (w 0x80a2c8c83902b6 0x64c461855311c2 0x80e0768cd70b22 0x80c0bd85911355) (w 0x100c32140ed81da 0x33645918327101e 0xe0c1d0817d0b0a 0x219c412887315f6)))) (q (q (q (w 0x3b607687d310d2 0x1a8c1c8851b0475 0x5cc1d083a5085a 0x20cc33d87c50f0a) (w 0x10fc6c28e2c8407 0x20844198b230406 0x8ee07686350b92 0x207428dc38312a5)) (q (w 0x1be6254825c8ba7 0xafc443833f0219 0x344412b83a10362 0x23c45a86f91b0a) (w 0xb9c2e988cf012a 0x26ac07b807d02f6 0x8ec0ad88b5119e 0x3dc5b0423b81da))) (q (q (w 0x7dc4b8803a84af 0xc3404a84a2857f 0x201c1cc81970326 0x5cc1d2828b057e) (w 0x27f459187a5087e 0xafe4198821070e 0x1d8c21f83f11955 0x2645c5808b1c2e)) (q (w 0x208441482bf02f6 0xafe076823b19ae 0x42c37cc9fd111d 0x12e4000872d0932) (w 0x104c5138a6f0b16 0x1f404a817b05ce 0x22d44678d6101ee 0x335c1c382bf02b6))))))) (q (q (q (q (q (q (w 0x348211dc0ed0476 0xc3415fc5b3087e 0x20ec40782bb0662 0x10fc2ec475f904a) (w 0x209441d88c31c2a 0x11fc0cf83028bb3 0x326c42ec76b0516 0x5ec04c808b0a0e)) (q (w 0x20ec43487d30bb2 0x10fc3c645d9904a 0x17662ec875e9137 0x385a01dcd390075) (w 0x264045850710ba 0x1d7e41d88690fa6 0x203c19882bf04b1 0x17643af817b0076))) (q (q (w 0x8ec41d882510e6 0x994343403b81da 0x8ee3768e5481db 0x95e1c182571169) (w 0xafe41984e10859 0x1fc04182e10945 0xe840cb8193061a 0x176642988268107)) (q (w 0x230a3afcd9b1021 0x33842ca817b07d6 0x209c417846315ce 0x209441487c51066) (w 0x2176461817a90a7 0x7dc11d48e19356 0x2eac0bd8363022e 0x118c5738ce11d06)))) (q (q (q (w 0x8ee439886f10ce 0x23be6b0825702f5 0x8ee01d88530476 0x209c429c7ef105d) (w 0x13c14d872e91e3 0x233c45a837f06fa 0xaec1b4836d0a22 0x22343f4881d1132)) (q (w 0x132c02d436d82b6 0x13d433580e30962 0x56c2a9405b8336 0x12c601d88f101c7) (w 0x2534047829b0571 0x64c1bf8107119e 0x21d443f887b12a6 0x56c25888110fae))) (q (q (w 0x12c611d803b11e2 0x156c07b837b00b5 0xe842d983630ed6 0x165427e8bab061a) (w 0xaec19881d3053a 0x203c4a6846315ce 0x2094439886f10ce 0xec11d84b11076)) (q (w 0x19942d6870080b7 0xc045c5869502f6 0x23e20e9c8e102aa 0x148c0bd870115a2) (w 0x2c8c0e980f70322 0x20cc41788e10cf6 0x23bc01d88290f8a 0x1aac2a6819283a7))))) (q (q (q (q (w 0x18e40578433152a 0x1b6439485f10c7a 0x29042b386a30382 0xe1c15f867b071e) (w 0x25341d082970536 0x20cc40384e1105e 0x206211dc8290f8a 0x8ec0ad84b18a36)) (q (w 0x132e2e4803b03a6 0xe0c4a981250a25 0x8ec0ad836d0996 0x172401d805b03a6) (w 0x74e41d803280b7 0x203a11dc86f104a 0x2094439823b0952 0x1c5202dc03b00b6))) (q (q (w 0xdb601d87ab11c2 0x91623182450c89 0x2092265c8ef1065 0x21cc4078331160a) (w 0x1bcc35a86de8a27 0x264c59185b10e7e 0x335c0ad88290826 0xdb426585c911c2)) (q (w 0xee01d823b00b6 0xc3422081071055 0xa5c14d858b042e 0x25340be8dcb0826) (w 0x20a4419880709c2 0x1faa10bccd7070e 0x162c080873f0b62 0x85c46780950826)))) (q (q (q (w 0x144a10bc38719ae 0xdb401d82170076 0x190201dc05b0b92 0xb9a02dc5bb0b7a) (w 0x1652076c1f701da 0x14da10bc4570ade 0xcdc370823b8a1a 0xcdc6ac42e7842e)) (q (w 0xe0c07d80d9160a 0xadc173834086db 0x1e946c284b28997 0x13f437a88228967) (w 0x153621985488a27 0x21042a9c8e50b2d 0xe3c32e456788ca 0x1f1415f83a10a2a))) (q (q (w 0x16b6419867b09c2 0x15b22d9c46319c1 0xcc434e88130f82 0xdf414d88aa8adb) (w 0x10ec4b945f186fe 0xa3445d86e30da6 0x26ac4688109051e 0x18e628280990dba)) (q (w 0x2541ab82170815 0x18f60cb86dd0326 0x18e62828ae70c71 0xa6c04780950571) (w 0x19762888197052e 0x148a122c7ed0489 0xaf425346958132 0x20cc25988268d3b)))))) (q (q (q (q (q (w 0x5ec26c8df08967 0xe8414583271c86 0x156c369cd850746 0x209c4d8882e8dbf) (w 0x53426c85d28de7 0x3614394c3a116fa 0x1b7e36f855b0966 0x1fb64198c2b104d)) (q (w 0x5ec3f680991275 0x270c1b188e903ae 0x1fb62d18acf0bfa 0x208442a8d93107d) (w 0x22ee41182be9083 0x207443f810b0c79 0x236a472c88d0fd2 0xd8c45d88e51856))) (q (q (w 0x1fb62d18acf0fda 0x3a44702852d15b5 0xf7e1ef8e0102f6 0x21ea296cc2b1ad1) (w 0xd8c296887f158e 0x21fa1efc5a307be 0xf7c38a89b1158e 0x1b7c42084af0fda)) (q (w 0x6221efc55b0076 0x24ec21286e30f62 0x33640a6815702a6 0x1b7e2e488e10132) (w 0x1b7c3d7814d1255 0x390c0bd8df11716 0xe8c1d0828b064e 0x12ce31a84b31b0a)))) (q (q (q (w 0xdec57a88b30f8d 0x136427e85130ec6 0x51c41385931a1e 0x24fa36fc83311c2) (w 0x1f1c2438049014e 0x13f42898e5515ea 0x100c3748747157e 0x172408b86df085e)) (q (w 0x209c41481750a8e 0x29e41988e10cf6 0x29c41186a113d5 0x19ec5918cd90406) (w 0x18d42e48833104e 0x13bc37640a78b46 0x242c0348b3c8407 0x8441581ea80d3))) (q (q (w 0x54c46886e3040a 0x2645c5893b02ae 0x13be18085c911c2 0x15642068dbf00d1) (w 0x7dc0a383d10406 0x13bc0bd88c31c02 0x144e01d83df0b46 0x43c350c40b0a6d)) (q (w 0x18f410b81570322 0x1fa443f88e10dbf 0x273c1f146e9911a 0x2dec0bd83271c02) (w 0x27ac2f286e909de 0x29c2d1851306c6 0x29e01d83df0966 0x2b3c2fe8c4f1221))))) (q (q (q (q (w 0x3942053c5a3014e 0x20cc40e87bb0576 0x79c051856687bf 0x2e541068329045a) (w 0x14441c18b051a8a 0x20cc40e887f0576 0x29c31a888d0fd2 0x201c2d6894c87c7)) (q (w 0x11942a944b3904e 0x1f0419e81e689df 0x2c1459183891026 0x2882254c67b0952) (w 0x1cb42df85b90776 0x55c0a980010312 0x26ac37184250042 0x12a404c8b8b1276))) (q (q (w 0x2bec26b8cd909de 0x17241f184b311b6 0x29c31a803b0a8e 0x3a0c23284a88313) (w 0x22ec46d8afb0c72 0x29c0c4836307c6 0x912053c5c90c6a 0x20cc43f88990526)) (q (w 0x20ba0c4c17b0fd2 0x19f21ddc8270b66 0x55c0a98293110a 0x336446886e3084a) (w 0x172404c88e11716 0x21d434a887a87c7 0x6241dd83e30fae 0x168c2e4870102f6)))) (q (q (q (w 0xee444c4189814e 0xa6c2cf43bb903a 0x1bcc66c894d02fa 0x1f14413882f100e) (w 0x26ac22043e39052 0x81436c86f70876 0x2dc41bf837d020e 0x6dc4a6817d04b2)) (q (w 0x1f8444288191622 0x16ec2de89b4836f 0x12f42b68b048883 0x6dc66c89b115ce) (w 0x17c40be44a98b92 0x372c4a682bb0967 0x1f5c43a881111fe 0xeec1f181b70952))) (q (q (w 0x29e2e480a70312 0xe0c5b080f7134d 0x4f428785368313 0x7aa0dbc21719b2) (w 0x24c04684090dfa 0x9ca1ddc8d10746 0xcf419c83bb1b9a 0x29c05b43bb845e)) (q (w 0x343451440a78076 0x1a521f1c14d0702 0x1f82254c8750fae 0x64a289c1ad101a) (w 0x4022a9c1970c66 0x159e2a981070206 0x5ec06c80fb1715 0xa2c1938e430c86)))))))) (q (q (q (q (q (q (w 0x1e6c5978afb160a 0x55c0a987bb087e 0x215441988e1029a 0x1b4a2b6c88d0fd2) (w 0xec053855b0af6 0x13d424e84708b5b 0x14a408b85a11cba 0x9a40bd45b389ae)) (q (w 0x3dc0cb80990d36 0x1bd4263849d09ea 0x9a427e8a5284d3 0x2c144104269895a) (w 0xcfc1d2828b04d2 0x168c0fd85b3010a 0x2642ff817a83f7 0x360c0cb426980fa))) (q (q (w 0x1154323864b04d2 0x179404084fd0b42 0x16b40fd836313d6 0x29c2d1856d17b6) (w 0x1a5444c40818076 0x20ba0fdc88d0fd2 0x15b641487c50d2a 0x2c141dd80211275)) (q (w 0x1b8c0a98293110a 0x2e2c04c819506c2 0x1c040bd81fb0ada 0x168c18085c90102) (w 0x2082040c03b016e 0x36145ed85510e52 0x29c01d855b0af6 0xf8c5d441fb8102)))) (q (q (q (w 0x250c5be8d9f0c92 0x29c01d83a109c2 0x1a721b0cd850102 0xc340cb81930f8a) (w 0xe641ddc1751922 0xd84092843f1286 0x204053803b0a8e 0x15640a3851a86c3)) (q (w 0xed41d988211016 0x20401d81fb06c2 0x361405683de83f7 0xe641a1836286c3) (w 0xee419883bb0216 0x1c541b0857b024a 0x29c01d854703f6 0xee01d80b70102))) (q (q (w 0x20616f80c307f9 0x39444d388130f82 0x2df4106814d07c6 0x29e6c283a10746) (w 0xdaa092ca6f10cd 0x21a436c41fb8702 0x6521a1c15b0876 0x372c2594361811e)) (q (w 0x205c15d894d0662 0xdae44888810fba 0x6da1dcc43b0db1 0x108c2ca43bb8e26) (w 0xe442cf850f078a 0x5f42f782bf0d46 0xeec16083010662 0x2c8c2f686650196))))) (q (q (q (q (w 0x20b4740867b0cc6 0xafe41487c51066 0x22341c484cb0cc9 0x18a430d43bb8fd2) (w 0x1a0c1a043df845a 0x1fa444683bb05ce 0xadc0ed82728777 0x24ac6a2815702a6)) (q (w 0x1fa4446817b128a 0x83418083ba84e7 0xeee57d83830742 0x55c36c854d03cd) (w 0xeec40e85d30652 0x8341ef827304d6 0x22542d78afb0742 0xe0c31a888d0fd2))) (q (q (w 0x333a1ddc03b057e 0xd72259c3ef16a2 0x35140ab81530362 0x944259817b1256) (w 0xcf436586210b7a 0x2bec1d0828b0672 0x12ce1c18087002e 0x204c3e085ed050d)) (q (w 0xcf41c48bc1102e 0x15bc2b583310672 0x19ec1c185850742 0xafc1dd867b0966) (w 0x26bc21743bb8076 0x22644af83470c46 0x10be44687e9112a 0x22446ef85af0bd9)))) (q (q (q (w 0x15bc2b58251015a 0x19ec59185850d96 0x2bec582820d085e 0xec15f83bb0706) (w 0x2bc425c8286857f 0x2c8c2f68389041a 0x2bec33183a109b2 0x21fc43c867b0706)) (q (w 0x28b441387d710ea 0x186a143c03b057e 0x1e52116c22d04a2 0x65215fc7b5087e) (w 0x3e42bf80d900fe 0x1b640f3854901f6 0x212415f43898382 0x83419b8388857f))) (q (q (w 0x5341c28340866f 0x10fc05387bb0602 0x9cc13583370f36 0x16bc1d0820d045a) (w 0x2254419838315f6 0xec44687e910aa 0x1bba139c635050e 0x361438786cb0c52)) (q (w 0xcc419e843f0582 0x1f14414882102e6 0x189c57886aa8683 0x1a8c1c884b7078a) (w 0x32c1a083a1085a 0x3a043318b230cca 0xd0633d87c5105a 0xd8c2f682db0279)))))) (q (q (q (q (q (w 0x1e5404285af0dc2 0x179405a43858efa 0x43205ac6570b42 0x1d640ab8b8714aa) (w 0x65406082bf0f3a 0x29c13481971b3e 0x43623f84550076 0x2e1c1c4c52906c5)) (q (w 0x97415f85a504d2 0x11540868175033a 0x10ac1288385016a 0x156c36586210b7a) (w 0x8341988339067e 0x2bec1d084d90516 0x9cc1a083830cf6 0x173205ac03b050e))) (q (q (w 0x1a0409e85e91822 0x257c553834715e2 0xe8410686230b5e 0x20cc44c838315f6) (w 0x43644687e9112a 0x245449f81d70635 0x2b6c27a83d1090e 0x7040578363022e)) (q (w 0x5cc19e862b0c5a 0x277c591832709c2 0x22fc2f384fd0d46 0x20a43e2882d105e) (w 0x12e46ef40af8cf6 0x22442d786630bda 0x1b2c21582510c46 0xe8426c820d0672)))) (q (q (q (w 0x2bc1c1867b15f6 0x2be01d80b5021a 0xda406182b707f9 0x42c12c40b58326) (w 0x5ce1f78322821b 0xae208dc11b010d 0x1444047829b052e 0x1264080873084a3)) (q (w 0x9a605780b684b3 0x21c0db80170201 0x5640f284a284e7 0x13844ec8cb9141e) (w 0xec4168825100e 0x294c3c24287815e 0x4b421f84ad09fa 0xa6c52d412d9042))) (q (q (w 0x188c5eb8039052e 0x89409687ab0ada 0x2c8c41688290b22 0x20940ac8e151066) (w 0x15542b28258825b 0x23c2098a6f0b16 0x4b40c981950036 0x2bc01d87c5104a)) (q (w 0x4d4279412d89ae 0x67409f81430f56 0x20ec70a8529087e 0x5c441817a826b) (w 0x4d441c808702e6 0xce419f878d022e 0x21a457d83a1064e 0x55c0a988730fa6))))) (q (q (q (q (w 0xe0c460838302b6 0x20ba09ac03b025a 0x2fc40a1c4d3087e 0x64404a85390202) (w 0x1e7c2098489034a 0x5643e288291042 0x5ce4128e1502aa 0x12243d281010285)) (q (w 0x20843cf884f070e 0x9543c287c51052 0x5cc0c981050212 0xd8c41688250bb2) (w 0x10fc14b87aa820b 0x9cc08488390686 0x385457d820d0192 0x20ec436815302ae))) (q (q (w 0x1e3459188690fa6 0x21cc0ad8b05067e 0x4141c188c102b6 0x2bc01d813506c6) (w 0x4162b085ea815f 0x4d66dc815b0b0d 0x6c4061844f101d 0x4d40c983691a1a)) (q (w 0xe0c5828943024e 0x49e05784d7025a 0x4b64198b23050d 0x2764407825d0ebd) (w 0xd8c09680a7026a 0x29e13480af024e 0x2be2df85bd0d95 0xc340cb80c7094d)))) (w 0xb2c0f68122818f 0x93c31f0646 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,810744151738220686),(6,98967590600843),(8,98967590600851),(10,107212048482320),(12,1121515066619011186),(18,14362787926),(19,119309226369078),(20,9187564043225642967215),(21,515043206896254627164032450700),(22,1013430327178403985),(23,574474001590606476478321647761),(25,1040438178832326715),(28,7248502826),(29,16644890810),(30,136904768463029),(31,9187564043223831101620),(32,131956093378672),(33,1171478),(34,131956496031856),(37,4169369532457470410769),(40,1013428127752462486),(41,6576889867),(44,71333560143779537324466315),(45,7584129072),(46,1941675),(47,284756435760206051355822145562),(48,1080966727188471920),(49,544998784414572582),(50,91815059849271),(51,9187564036076602826866),(52,69822956298608908667502734),(53,61057211016662830317445259),(54,1825632283426939673721098117201926),(56,72845898136035275971076235),(64,2028389531003640285873469749674007),(65,4206118888374182002705),(66,123709487775768),(67,1035928528602734689),(69,54978735783953),(70,1823983689890152463),(72,1117024664419745839),(75,14351814613166945746967),(77,120410953375858),(78,1085463728604979335),(80,30225064163442219831934982),(82,102816686727334),(83,2031802),(84,14352026303792392257608),(85,65288783350142316842197135),(86,66528171925564),(87,827452),(88,1237135),(89,9187523502580377649304),(90,34760306932983746603008026),(91,1794162),(92,2434168959531839468935591106019362),(93,1532018),(95,65893172468436747587624982),(99,222846738562035914533427699734),(100,4206321569051258929174),(103,544757697290793403921059741836),(108,1823976541990764550),(109,118761684860945),(113,6510305339),(115,64987621918987124745617555),(118,69822329095795203936223347),(119,66498779098929819039178891),(120,279804675603069035504919257122),(122,63228831555626),(128,1841990940500246534),(130,118204010291226),(134,47832715690039),(135,1842020078632157194),(136,1085460978416574510),(138,7932973744041330139274),(141,8486470648441726771297),(143,517967838720516115),(144,117659959230615),(145,98968060395688),(146,1008926169741623322),(147,6789226074075735179378),(148,684626311486234648),(149,7584096285),(152,9187564043226314358960),(153,1080987068354199610),(155,2332724718724998253256490438705158),(156,1625854446699905096),(157,1747451636638908488),(158,1837523629186318408),(160,8892172917275247042606),(162,8486322025807343861928),(164,1841990941238583302),(168,9150666050926625734753),(174,6973711529761297465501),(176,1769969634775760968),(179,981884782043127834),(182,119857237680263),(183,66497783078335928956305556),(184,94018043199622),(187,1121528812326477993),(188,14315123814493904920648),(189,1425454),(190,8120664119),(191,950359589014364275),(192,1751918947952836614),(193,1080987068085764150),(196,1040432130981060637),(199,9150666024533783085144),(210,56630687907854),(211,596756922666754781139208569008),(213,9187519003378393940049),(218,873790146729820294),(219,224308493058145),(220,873796743799586950),(221,124804368777350),(222,13282196227155414196269),(224,14905419600110310195234),(225,123708548259985),(226,873793445264703622),(227,873797843311214726),(230,10403111055),(232,6863013053118949515321),(233,8523377647385477595195),(234,824185123242172430),(237,255045873156951779398740230154),(239,3689614557359850774562),(243,2271877479334687806636249575604240),(244,252553672137058329290067755014),(245,10847144912192706764806),(248,9187320822454533054599),(249,15089837520495373991959),(253,3959767069),(254,1040455770481967273),(255,1121496924475826326),(256,1035927981128999046),(257,64987548226604016281632883),(260,1121523865060548665),(261,8707705472140105195665),(263,7248511035),(265,297139765346391497843291848738),(266,842268247806033966),(267,794701),(268,132506721951920),(270,833264898855452814),(271,9187518998981891260583),(272,297140067799297413374777327688),(273,9150666051479267647654),(274,121510666362994),(275,6107619347),(278,53880029585453),(281,4868063064938717061584216675008518),(282,10994520702001000833034),(283,102815948431406),(285,1837523630058733593),(287,1117015867520909405),(288,8855256877040937697334),(289,64986515114354248252702858),(290,36271944012020025865404450),(294,29622040149213898281664518),(296,34155844018670632962220038),(297,297139765346468063435137876002),(298,5838684185),(299,1040432130981322811),(301,8855419040716410716272),(302,123707273224246),(304,1121528813870252205),(305,247617025508246573941046968348),(306,9866182799),(319,792727004046802990),(320,63229502742619),(321,136355885195379),(322,299613227610234533879826776098),(324,5050914267818050115006633964879987),(332,136903693926459),(336,74961665777159945289392178),(337,8892366574258851537069),(339,136354072559691),(341,8892168412026620747834),(342,1085494517749325969),(345,297139765272509936609960263714),(348,2028387053914156230609478617219078),(352,11289668611578937106450),(353,69521278376613707965841523),(354,62128917241870),(356,2373296965571504171608923126775818),(360,102816619585650),(361,981902925864427635),(362,284757342565278253867430330374),(363,1824007879146037254),(364,819754100241612915),(365,517967839459205205),(371,30226724415445399721230361),(374,9187564043226314358899),(379,9187564043225575891120),(385,8892344067806392090784),(394,102266795655222),(400,75264487744117670493724786),(410,8043757813818898055367),(411,2271877481450603152378928646340633),(413,1013431426622922866),(417,539759690702924679678257225734),(424,75264524642085775422398578),(425,136351858450599),(426,136351858475160),(427,1842004685469474822),(428,17531121683048928624328710),(430,247603725516224686323537100806),(432,213003),(433,14362820694),(434,960671695807917995166426939415),(435,32989308665867),(437,72544035498873317229379643),(438,247605841247062449821619208202),(451,745483),(452,1013429225653477462),(453,1117015865104793660),(454,117270232225656509930209318),(460,123705259122711),(463,1121514517198987417),(467,9187514500331140169928),(468,1841990940970115082),(469,1859771),(470,75263934296753965173850257),(471,8892393609601316421777),(476,247605841431574934802063908870),(478,7932937721842857205875),(480,69521278381153046150914163),(481,75264635367613154605940912),(484,1121523864993980569),(486,132503030603822),(487,116561924391106),(489,7718264919),(493,6912819207),(494,1116995523670302840),(495,6577152045),(496,1040455773166362759),(497,3959873565),(498,126457260597382),(500,1008926172962750480),(501,247617327739705983947015208987),(503,824254950284402785),(504,1013428126678753425),(506,9150670554527729844392),(507,9187564043225575850098),(508,1085497268072366281),(511,66524144877590),(512,1121522766153703619),(513,1824012831176761416),(514,75264524642104469267742834),(515,8855274910680901091346),(516,16616587303057544092882480982233595910),(517,15052993577442018517068),(519,247615514018863101733507317766),(522,1121520016703504534),(524,977399330331181209),(526,13691871370),(527,14631395466),(528,9150666051479267770566),(529,6577332301),(530,6510190606),(532,56631425966121),(534,66528171720760),(536,121510599155912),(537,1751930493898776586),(538,163354147403327258089220857231943164805154),(539,132505983885488),(540,1080990361252012120),(541,1751932692922064902),(543,1085491218274820249),(544,7584129121),(546,117659958435863),(557,6899897523071393882256),(564,75263934283225017839476758),(565,8080493645739030790198),(568,1085491219483205826),(569,6577152011),(570,75264635363109005894017224),(572,1515697),(576,1121520016837673154),(577,116004987035722),(578,222846737750257574251306500102),(581,1121528813870358736),(584,1117019163975417902),(587,12470404365078758055954),(589,4427732050176930971682),(591,1121515618656944322),(593,34456525915544701768908806),(594,136905640812658),(596,123152886399023),(597,981902380739747955),(599,995415927595483293),(600,8855256873742201479194),(608,534855082268629758326092873778),(609,1013426478418247825),(610,1035948325248360595),(611,8892344074404938547394),(615,8892375602350840627376),(618,4243165518150721036314),(620,66528171753532),(621,810744701695393960),(622,132503030833198),(623,842273747646120104),(629,616564567832022154393968590962),(630,74962293209700666021634215),(631,14429200401),(632,9187564043223495475315),(633,981886983012753498),(635,2028471242300489109506482273075206),(640,30239791308823),(643,450386354170511374),(644,134704335314994),(646,15052993577442018426905),(648,450392402021449762),(649,131944549793827),(652,1035946121862733938),(654,297135835857889432578000748568),(655,1121520016569049241),(657,508961736628649998),(658,79724190720046),(662,1117024655493529687),(664,69519950035409910881108014),(665,8855085728705661911054),(666,9187564043226246914162),(667,224307083747416),(668,56630755123222),(670,8043591158639566749851),(671,98967590625448),(672,72846340934458086419456145),(673,15052993577441884241949),(674,132506654736553),(681,224854087581718),(686,1013431425616593053),(687,1040455772025577518),(689,63228026216477),(691,1842004686878818314),(692,8523364152535621886146),(694,131953878057007),(696,1117024659453141020),(697,8043600134498377187370),(698,123313975794438577060413468),(699,1121498023584948377),(700,9187564039927309549728),(702,1085484072456175761),(703,247605841136409011925196939270),(705,143617366974359995321851920390),(708,136905573990569),(709,6107512851),(716,463901001343385614),(717,1171482),(718,136355885252723),(719,30226724577590380878692386),(721,1859699),(723,9187514500331140153544),(725,98967590600871),(728,194621209362531),(730,16443531378),(731,72844680538322124993282214),(736,9187523507529656582328),(737,9187491965286881665169),(738,1085466478256726191),(739,75264524642107217510154355),(744,14631256179),(746,136905641074802),(751,9187564043223227007144),(752,1121523865061326963),(758,544999333499256905),(759,544992186337779753),(761,9187559533578634264657),(762,13282160193960348811304),(763,13282196222757367775272),(764,15053083657681976754216),(769,1121523315976298665),(773,1080992019110232232),(774,9150670554525783654568),(775,9150666051479267508390),(776,14497276099),(777,8043753311868605218931),(778,9187564039925631549597),(792,616566985831266860341619343474),(795,9187564039927376658592),(797,69822329095781459772366963),(798,3689785711738480771094),(804,1013430325701976209),(806,72846082657523057020125360),(807,9187564043225643262066),(808,1080957378722119729),(812,85771571027996),(813,9187523502031762809013),(814,4169414553060380000278),(815,9187564043226247241842),(821,8523377665534265466995),(822,136903225057395),(823,1121520016703488160),(824,981902930294153331),(825,72543851193611646823170163),(826,9187577558973267247304),(827,1121515066753458290),(831,15089887040847741313058),(834,9187519000082476769395),(835,6863013045421294633075),(836,13724918087124272185396),(837,75264487744112722489966707),(838,1121523865396904051),(840,75264487744095128156168307),(841,1080930438875078768),(842,62129118240802),(844,9150670554527931400392),(845,873778601320824847),(847,91263223578646),(848,1837523630058823756),(851,119305132638264),(853,66528171884636),(854,1008906382558756918),(858,15089945614031377539106),(860,9187577554574280925337),(861,75264487744095128089059443),(862,9150665987699942031416),(864,9150666050922062151730),(865,6863017558368448749683),(871,72845123255674645127725195),(872,517944196267687955),(874,968356389230084110),(875,1269807),(876,14315123789751604543522),(877,131951865233435),(878,53332220239894),(879,3689785711738480771099),(881,3154403342),(882,75264229273503114548084790),(883,837753099413569583),(885,5838921742),(888,684626314036174864),(891,3186983),(892,123707272683574),(893,6241755206),(895,3186987),(897,569518312424488140392599576634),(898,3350827),(900,34458075478080090248937514),(901,75264524556531677361725613),(902,3186995),(907,1035908187906162790),(908,9187564043225643245683),(909,34760307077116529012391962),(910,69521278381151396816289907),(911,66526963785788),(912,2332732146364311439159080280834063),(913,1080966175620202543),(914,596756620472197870328674271346),(915,118761685434439),(917,3187027),(919,247604632505755320172889169930),(921,12214206511),(922,7584047146),(923,1121528812863619241),(924,1080944184179867760),(925,128108541304966),(926,1080983763846479886),(930,134704335847539),(933,131956428611680),(934,9187564043223428407410),(936,1884387),(937,131953543487632),(938,132503366410385),(942,64986478094732320548806710),(946,4462672391598191393412995985096819),(950,6913040454),(952,810742502202146832),(955,1121523862913581171),(959,4462672394016633341968360865579150),(960,981904029939548275),(963,1103501769634365555),(965,15435751459),(969,118207701319704),(972,63228830932999),(975,56630956449872),(976,1121522765482598514),(979,14315123814493904920665),(981,1080983769819512859),(985,247614305093047990154204168202),(988,1040432131183132718),(990,1008926173768138840),(991,7932924192900087103622),(993,247615512838154373681889107974),(995,837749804301860922),(997,7584153680),(998,119861129666661),(999,1080983765054783575),(1000,15053047625036465766440),(1002,981864992377716826),(1004,12281405466),(1005,61964384938171274156474513),(1007,6174761042),(1009,1080983763846643793),(1010,8486484121303363805206),(1011,3959873561),(1013,7584104539),(1015,7584096347),(1016,9150666051479267237934),(1017,1117012562409316439),(1018,8855405529915917942896),(1019,517970588104056882),(1020,6510305297),(1021,1035946675981140177),(1022,6576783371),(1023,8855220861989358190651),(1024,569520124632306159106164195415),(1025,4026900523),(1026,247617327739620396859713142809),(1028,1121528813869211697),(1030,62125561430054),(1034,34458075644730321173930054),(1037,1121528812326428718),(1039,34760417793613067897724962),(1048,8855473106454812975200),(1050,1085494515534741673),(1052,1008926175781453851),(1054,75263602079690012673384598),(1058,968382784086392978),(1059,1080984316354281584),(1061,1035927979517853783),(1063,6107144218),(1064,8892123371628542197816),(1065,1080966171660607546),(1069,75264192533156598530596979),(1070,127005874307098),(1073,128100822999078),(1077,569487178858016931794500878408),(1080,63229167198250),(1083,62128917250121),(1086,1035947768781045802),(1091,981884782043127862),(1092,1067479570154676266),(1093,69521278381153046150840435),(1095,123707272380444),(1097,12483764380),(1099,66497856869814173953056908),(1101,72846082648505959005765656),(1102,66528171851831),(1103,14026547292),(1104,4427732050176930963490),(1105,990912328236195987),(1106,8855446027675464630331),(1107,1085463728873414795),(1108,9187564043226314039467),(1109,16949685325883951595234815622439567394),(1110,74962256289213461228847200),(1111,247617327592114012010758553623),(1112,614090803558139176332473483398),(1114,6107389974),(1115,1080966168304730126),(1116,7583760401),(1118,2028466291749516060052333485318150),(1120,100609340956698),(1122,7584186385),(1123,463901001410535466),(1124,7583760431),(1125,1080949679992578107),(1126,75263639126312641648279686),(1127,6107389966),(1128,32438814629902),(1129,544997683829014576),(1130,7584055325),(1131,66524144877606),(1132,9187564043217656315964),(1134,47832447205414),(1135,132506722082992),(1136,15503646746),(1137,517961789863288870),(1139,544999333566062641),(1140,1044962122311065775),(1141,1121523864993988761),(1142,1121523865665069209),(1143,127005874675771),(1145,102264245985338),(1146,707150362641645626),(1147,884771),(1150,1121530462063755417),(1151,1117015865104793657),(1154,14430003350),(1157,1040432130981970062),(1158,393245),(1160,132506654998729),(1162,544997684231585830),(1163,1008926173768187931),(1166,972895731307700371),(1168,1035930179346415643),(1171,62128917274684),(1172,123159933321309),(1175,118761685803158),(1181,32438747447310),(1183,66528171671602),(1185,136351656902713),(1189,463924642386993199),(1190,8120623152),(1192,103915594293390),(1193,517946946456313882),(1197,7583907882),(1198,131951059410991),(1199,7584055356),(1202,118211594215559),(1203,1085489020795371696),(1212,136351656902704),(1219,14564253847),(1220,53332421525578),(1221,458781),(1222,1080987620124303517),(1224,62128917135374),(1225,7584104522),(1226,1121528813870252208),(1231,119856431587350),(1232,8486322008206566809616),(1233,517970588104056854),(1234,213009),(1237,385050),(1238,544997683829080120),(1239,508966138433773641),(1240,7584096348),(1241,180241),(1243,1085494518957400233),(1246,6510305368),(1252,1035946675981140168),(1254,1121528813870080169),(1257,1121520017039089872),(1260,5838921754),(1261,130307229155533),(1265,9187564043226314096814),(1266,616566985868164852638689968280),(1268,1121523315976364201),(1269,1044962122311319752),(1270,127008761233513),(1271,1121530463808970968),(1273,6510305360),(1276,16442425404),(1277,132506990280785),(1278,745501),(1281,8892267494516890919078),(1282,101167352037399),(1284,891353100192596835057327996998),(1285,1008926172962881616),(1286,1121530461929537689),(1292,6510215197),(1294,1121528814205984976),(1297,954879131560116373),(1299,6107578427),(1300,3959881757),(1302,1035951067315855456),(1304,50033617985565),(1308,132506722107596),(1312,1842027227269890082),(1314,7969961796231957798986),(1316,7583957039),(1320,968374537145409671),(1325,247605539200129040543652315146),(1326,2292159900726768337505962799939599),(1331,6107480078),(1332,1080987070502142048),(1333,96768433111086),(1335,6174760986),(1338,1515568),(1339,7158178969948368552070),(1340,132506655072457),(1342,1450044),(1344,63227757641747),(1345,63228898762839),(1347,8855473083357954695207),(1348,1085468127255666827),(1349,9187564032778806075537),(1350,131951865233456),(1353,7158129430352400441490),(1357,134697892724818),(1360,6107144206),(1361,131956428898385),(1363,7785553980),(1364,11677687867),(1366,6107562054),(1371,972895730300936330),(1374,1121528813870399686),(1378,7785554012),(1380,828762940777127962),(1383,1085494518957662409),(1386,1121523315976626377),(1392,1378133375638200343),(1395,7584096344),(1396,7584153697),(1400,6577430605),(1401,297137347494716228791800496162),(1403,102264245534735),(1405,483376),(1406,1044962122311344342),(1410,483384),(1412,118211594469399),(1413,1008926175781945440),(1415,62129387085872),(1416,1117024661197946937),(1419,1450040),(1420,788223397036744726),(1424,458805),(1425,991285),(1426,753717),(1427,14315123789751940145186),(1431,3959857177),(1432,14905419600110645796898),(1436,1085463728873414798),(1437,1085462629361762350),(1440,981884779694047246),(1443,8597218666330316988586),(1444,1040428282355720238),(1446,8265118744350733107257),(1449,136349106503695),(1452,1035946125889290374),(1453,8301872591221211742263),(1455,7583784977),(1458,7158124910807975280774),(1462,3959816221),(1464,517946396499173414),(1465,29922832695026112912244742),(1468,127008760782983),(1469,66528171851832),(1470,1116992773615460380),(1471,97318390079534),(1472,1121528813870399654),(1473,1121517817747382456),(1474,63779392774194),(1475,56630687957006),(1476,7584153617),(1477,385046),(1478,463901001410535438),(1479,62127104729102),(1481,1080966175620202523),(1482,3959832618),(1484,837768498281513018),(1486,56826413423925238221193362),(1487,277330306866150144393750110242),(1488,132506721845420),(1489,1040455773099180166),(1491,127008760971335),(1492,100065222246415),(1496,6107561998),(1498,9187577558973266985127),(1500,96768432914478),(1503,56826413423925238221193367),(1504,1035927977571672118),(1505,842269348727054478),(1508,1040455770549117063),(1509,1044962120163614886),(1511,96768768532615),(1512,136905372336297),(1517,132506655137993),(1518,1121528814205984944),(1522,74961444245104720295116816),(1523,63229502742570),(1525,131957033476281),(1527,63228831383590),(1531,9150670554526656102568),(1535,57181517570086),(1537,6752183951195412414550),(1538,1049465171511795922),(1539,96768768655499),(1540,1035947775424593934),(1541,8486475169636828758150),(1542,136904701403248),(1543,74962256293718159898493070),(1545,1080963972637270070),(1550,1008925627905581208),(1552,63228898762790),(1556,792729752825946256),(1558,96768767614991),(1562,119859250954262),(1565,1008926173768196184),(1567,1121530463808970936),(1568,1121523862846480534),(1572,1121528813467541680),(1573,1085468127255675049),(1574,132506722107533),(1575,1044962122311319761),(1576,968375087236792473),(1579,108809485518330779562426408),(1581,75264192456577260037800087),(1588,247606446115881703097323814922),(1590,1116992770998689846),(1596,9187559539076192723097),(1604,66195846802871445708161179),(1608,517946396499173398),(1612,119857236893723),(1613,119857236893710),(1615,123159932829771),(1617,118761685925911),(1621,963872585039691799),(1622,117659959230487),(1624,1035926881885814886),(1627,4966629423),(1628,47832514355238),(1631,7583793199),(1632,3221610534),(1633,4026982425),(1641,7584096304),(1643,745507),(1644,8120967241),(1646,1237006),(1649,136354072854648),(1651,981868287690989591),(1654,842269899086766219),(1656,1040438178832326716),(1657,12470512453119216607250),(1659,1121530462734844057),(1661,7584104490),(1662,1085497267669303441),(1663,1117012562409168989),(1667,128104312660038),(1670,270248417060904986),(1671,6510313489),(1673,91812912316438),(1674,100616656707630),(1680,981884784526180375),(1682,1515580),(1686,66497856833785376934101137),(1689,5838921745),(1691,3691102215),(1692,1515579),(1693,7583785007),(1694,108807751488354105707266086),(1695,968375087236817043),(1696,63778184716348),(1698,32989308665903),(1701,1080987070501748778),(1703,6973711533059362496566),(1704,5369282607),(1705,1450043),(1706,6510305357),(1709,123616834470147793982201890),(1710,123314861323729655803740198),(1711,19940691821695221934719340174572306466),(1718,96768164479022),(1719,3288653839),(1721,3691323409),(1725,1121528813870096557),(1726,53332153016342),(1728,1121530462063730841),(1730,12483526717),(1732,5838856217),(1735,1116992772810154000),(1736,8855486620552029077654),(1740,1080983767806246939),(1741,53332421566523),(1742,66498484090639526938230929),(1743,3959660558),(1747,1121528813870317752),(1748,981902378725490711),(1756,981886985562406939),(1760,9187564034427402395801),(1761,1121528812796190873),(1764,7583957009),(1765,66528037232687),(1768,74961887300283289454911578),(1775,594245071879327059109264850984),(1776,1080966171660525626),(1781,517971138664914991),(1785,5050924178590775604089392517693582),(1787,837755302261776400),(1788,981883686357368922),(1789,1080990361923018823),(1792,1040455772025577647),(1793,1747451637175648290),(1796,47832715468825),(1802,119859250954267),(1803,119859250954254),(1804,132503030800430),(1805,69521204589650608743833750),(1806,3221610538),(1809,1040455771018895529),(1810,1080983763511099452),(1811,131951059927055),(1817,8486484121852985401366),(1818,8597025012095827361942),(1820,7158178974346951868550),(1822,8486466146491702640742),(1823,93469629595694),(1824,74962256293718160435380270),(1826,1040432681274703918),(1828,136905372786883),(1835,1237009),(1836,100065222516762),(1838,14497112150),(1839,75264635367604908268863682),(1840,9187564043226314358984),(1844,554660008236408864685138469000),(1847,981868287690743863),(1848,1080943082922696718),(1854,1121528812863561843),(1855,1121528813870227632),(1856,1035930176594927674),(1857,66526963753040),(1862,8855473106447900606538),(1863,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa096c55b13f1 0x113209ac625084e 0xf5c2aa81a514ba 0x4d609a813c8287) (w 0x2c2a0b9cafb0f09 0x101212cc9290b26 0x29d435842698e6e 0x33c12c4273894a)) (q (w 0x122c0d48273007e 0xf2c4ca828b189a 0x9a427e85fb1472 0x12941a686b0807f) (w 0x30fc2da8e60819f 0x14bc06785df069e 0x9844888269007e 0xfda01fc0a70bf6))) (q (q (w 0x33e6d38327162e 0x27bc06785b5189d 0x29c2e8803f0bf6 0x33c27e8596819f) (w 0x174401f84551416 0xa2c13985de807f 0x17ec1308995055a 0x33e01f80a70ba2)) (q (w 0x24a46c288d91615 0x96436b818c84b3 0x864017826702f6 0x11e41a88bdd1742) (w 0x148426684d10d62 0x15f423e85d50c9e 0x39242e8803f019e 0x141a017c0a70bf6)))) (q (q (q (w 0x221402f403f8dc6 0x118c3f187ab0fc2 0x233c00d8250819f 0x304a10cc8110cba) (w 0x86443d40cf819e 0x209c3eb887510ce 0x118c477882e8433 0xcc43d42598fc6)) (q (w 0x9ce413883f04cf 0x1f2a143c29b0749 0x27cc41242ad8bca 0xb2e477886e857f) (w 0x74c12b8d3b02f5 0x9cc12c82bf0596 0x1eac258882e83a7 0x41c194834284af))) (q (q (w 0x19741d0829b052e 0x1f4c40789530a22 0xafc220838313e6 0x74c10c80cf04ae) (w 0xfcc3e540cf805e 0x378210cc16103a7 0xa1a12bc7e301c6 0x25469b4259865a)) (q (w 0x95e12b89f284e7 0xa1e05386971141 0x209443788690fa6 0x95e01780cf04ae) (w 0x33c12b88a5104d 0xbe0538697005e 0xd8c22384831391 0x13f44f989a3032e))))) (q (q (q (q (w 0x5c20740cf937a 0x291438e83e5096a 0xb5212bc9c909f2 0x3dc12b83630212) (w 0x1c6c73e8155019e 0x27cc4de845d09fa 0x20a43e2882d0ac2 0x95e1a28d3e819f)) (q (w 0x56c1c1856109a9 0x136a165c0a7019e 0x194a16ac1771516 0x1d8c33b86210556) (w 0x115c22e84fd0442 0x27cc4de8d0f08aa 0x88634b88290ac2 0x5dc3b887670e15))) (q (q (w 0x241418c84ea8557 0xb5432a8a031cba 0x19c1b182ab0552 0x15846878aa90557) (w 0xd8c3d08751113e 0xb2c1108d9b0ac2 0x76a110c0a7005e 0xaaa165c15702a6)) (q (w 0xaae41d876b0afa 0x385216ac1190a31 0x3cc0ca814702de 0xaac05180890352) (w 0x135c0538067073e 0x9d4146870880cf 0x19c0bd8099045e 0xc0411287a105aa)))) (q (q (q (w 0x1d44412838310d2 0x884053802f0ba2 0x4f42c781f280cf 0x140c27f82170532) (w 0x1f941eb881509fa 0x21a42e8806706c6 0x884412886d0fa6 0x214a033c0a7005e)) (q (w 0x822071c06701c6 0x1f2c5538b050bca 0x140c43540f38706 0x13f4079416f86c6) (w 0x1f8c43781f38b2e 0x19c05380e3104a 0x38e6cd836280cf 0x19c41c87d9104d))) (q (q (w 0x82602e865280cf 0x412067c0cf1049 0x378415f422182b6 0xb566d487e48557) (w 0xd8a067c0cf014d 0x33c0ad8167020a 0x40c05f878c8637 0x397c24b84fd0a5e)) (q (w 0x121c407883b09ae 0xd8c24982c8817f 0x19e425d8731017e 0x8b45c286690ace) (w 0x144415d85af08e6 0x21b43e98869101e 0x2fe05380cf0636 0xdfc119844104a1)))))) (q (q (q (q (q (w 0x56c3ae8cd712a6 0x233c45a801b01ee 0x6e0ad816706c6 0x42c28e85e90981) (w 0x12f457880f71b52 0x197407e85af09fa 0x21bc2cb85950576 0x1f4c43487e3101e)) (q (w 0x2fc155801b10da 0x19c01780a70d2e 0x26f467989888037 0x102c27240bf89ae) (w 0x2fc1b183d70216 0x9cc00081010e5a 0x104c2c58d55070e 0x20a43e2882d100e))) (q (q (w 0x407182210003 0xd0c1238df88003 0xca429780191b82 0x1e341938d0d065a) (w 0x1f4c1c187e7160a 0xb541b1401984e6 0x4412880f0032 0x411082aa8003)) (q (w 0x6600082ab01c6 0x1f4c43488a110dd 0x6c00082ab0032 0x19c01780a70d2e) (w 0x10cc1b28b048033 0x204445a88cf011e 0x1f5c43a88671072 0x660338019104e)))) (q (q (q (w 0xf0c24f874509e9 0x11546a8401b9cfe 0x2e0432d85ab04c2 0xf44474817b13d2) (w 0xbb42fd85a30bb6 0x2dc017c0a70b46 0x2fe15688e880cf 0x168c05f8a4902f5)) (q (w 0x640338de1105e 0xbb2033c019016e 0xc9c27840bf8b46 0x26c2067cb050516) (w 0xa4c32240e38ab6 0x156403e80688443 0x1edc0b284af032e 0x1ce4343818901ee))) (q (q (w 0x6260fb86010082 0x1dfa116c46308a1 0x8b403e890b00d2 0xf44101818901c6) (w 0x168c0fb83bd1c02 0x1fd431d4069814e 0xdb2020c041108e 0x1e5c0cb80e381f2)) (q (w 0x22140208049073e 0x5ec04c80a70fc2 0x64033802f00d2 0x3e4231822081f3) (w 0x642f2806902f6 0x2e2a034c02f00ce 0x1043cb804901c6 0xfa020c7e1110a))))) (q (q (q (q (w 0x118c14982210b76 0x5ec1e480990082 0x1ffa020c5a311d2 0xec400780131c02) (w 0x168c02080690012 0xbc0338019014e 0x1f8444286de8083 0xce1b188e10066)) (q (w 0x3034700869502f5 0xcc1d887c91086 0x19c05380410b46 0xbe00c80b7005e) (w 0x8e40eb88631741 0xaa43e388a7180e 0xea46ae4033877a 0xe7c343878503ae))) (q (q (w 0x3dc1478e8100a6 0x2644d58b8b0a0e 0x13bc3b1803302f6 0x20a431a8697098a) (w 0x2822019c82d0f8a 0x140c0b087430b5e 0xd8c40f83d709fe 0x1f1441682170066)) (q (w 0x29c31a86971052 0x10649081948067 0x229c154805d075d 0x2722033c7730e2e) (w 0x155c2c984fd1cfa 0x14844e440698ab6 0xbe451140e3893a 0x1bc2ac818b030e)))) (q (q (q (w 0x28c0d4841b02ca 0x1c5c0718067079e 0x3e62958e7c8147 0x28c03380890081) (w 0x3102020c0a701c6 0x1154038800d10c6 0x7b420d84fd0b2e 0x1a1c3df84f903ae)) (q (w 0x19e1de819701ee 0x1c62be82a91cd1 0x2c141ef820d05cd 0x1d6c3ab85af15f6) (w 0x2a2402380710ede 0x13bc033807d0d36 0xe7c03483e50082 0xf3c2628033077a))) (q (q (w 0x6401780f901c6 0x75c49d4041814e 0x2645c580f70d0e 0xcc262804102f6) (w 0xa62020c019005e 0x1a82023c59309fa 0x75c3b240679102 0xf5c0d28bef081a)) (q (w 0xd5c023855b00ce 0x65407b8109028e 0x19e3c58425032e 0xe0c31e81911181) (w 0x207a034c78b1102 0x4043b680718816 0x1a41eb86fb1502 0x19c04a808f008e))))))) (q (q (q (q (q (q (w 0x1041b180478f16 0xbc05380190066 0x13dc08f81008067 0xea40cb8193012a) (w 0x145c7408af10a1a 0xa243e387850092 0x1f1441484c5077a 0x37842cb84fd0b2a)) (q (w 0x165c0bd84bd02de 0x20bc6f0856d0b2a 0x1b0a020c0a7105a 0x2bcc09a40498692) (w 0x1e5459785170d6a 0x12f414d82970512 0x10e412289b109fa 0x1a5c44087dd1122))) (q (q (w 0x1c9c5f74067898a 0x377a051c59309fa 0x198c1ea821105ca 0x2bec582856b07be) (w 0x47e2d78bef1842 0x47c23186d515cd 0x1a1c24381d70146 0x10940cb80f716b2)) (q (w 0x1c1a051c3bd098a 0x2304106829f0876 0xe0c57d8b0507be 0x7ca08fc7e10b5e) (w 0x13bc08f813588c6 0x19c13580a3012a 0x6401780330082 0x3ec2bf4067814e)))) (q (q (q (w 0xa3c14688850f2e 0x2e2c37188d10526 0x5ec63c80991356 0xcc02080a700ce) (w 0xb12033c019005e 0x1c2034c89100d2 0xb140848357110a 0x28e2128197032a)) (q (w 0xe0c10b80af00e1 0x28c04a808f0202 0x1e2c03483d71502 0xcc020806706c6) (w 0xcda019c02f0032 0x2bec58285af07be 0x24ec15b82ca8083 0x1d2462b832280cf))) (q (q (w 0x1a60cb810f01ee 0xac41af8d25063d 0x3dc5ac84870cd2 0x14da038c197032a) (w 0x300c27e80f70aa6 0x3c00480471cba 0x208442187c90026 0xbc05380190066)) (q (w 0x1aba017c019016e 0x33c57d4033980a 0x209c0538267008f 0x1e3a051c02f107e) (w 0x209c1358337073e 0x33e31a88750fae 0x5ec04c80671a89 0x28b405a83df019e))))) (q (q (q (q (w 0xe0c57d8b05041a 0x21e441388750fae 0x8a433c8df280cf 0x2f9c365828b064e) (w 0x1d2c1c18afb160a 0xef4516807100fa 0x19c43d869502f6 0x21e441388750fae)) (q (w 0x19e053802f0146 0x55c5f78d6f00d1 0x1f5c34b88c1145a 0xc9c106863510f2) (w 0x209c1c18afb160a 0x1a643c836307ae 0x104416d85e904c5 0x28b4746895f0b9a))) (q (q (w 0x21ec1c188c1029a 0x19c1b183d700d2 0x642a380a310f2 0xbc43a8827014e) (w 0x64a017c019016e 0x3dc50c8067818e 0xbdc00d8455064e 0x1d54724899509e2)) (q (w 0x201c3e284ef0ec6 0x1a60538547017e 0x28e0138d391b4d 0x1a60348047014d) (w 0x150a05fc9a11275 0x1c84080813708ae 0x140c54084e7011e 0x42c37589d904e6)))) (q (q (q (w 0x20b4403880107ae 0x296a063c8290f8a 0x105c0ee8c691006 0xb7443886191842) (w 0x19545cc86210bca 0xaa40bb83af1516 0x20842be882904d6 0xa3c04b838c819f)) (q (w 0x7842cc87331716 0x3a04067817b0132 0x20b440384ef0ec6 0x38c31a86970f8a) (w 0x1b9416e81e6812f 0x2bec1ef84291516 0xc543b08bc10bc2 0x205c40987c1004e))) (q (q (w 0x79a067c26b0c6a 0xf7c10681618652 0x1d6c57d8b050b5e 0x5820b2c7730ede) (w 0x2e54057820d0492 0x23dc1c18afb160a 0x59415483af0c42 0x9ac31a80cf0576)) (q (w 0x24144668610819f 0xaa0b0c0090026 0x1d4303873b0062 0x9c3d185e109f2) (w 0xaec1178b948057 0x2fc2be802b00eb 0x264145814d01ee 0x5ec39989ab1716)))))) (q (q (q (q (q (w 0xf3c04b84ef019e 0xae07c80e302c2 0x42c1c180af0c79 0xd5c1b08100812f) (w 0x18f42058a810212 0x204c40083d7042e 0x31c3c58097102e 0x1a401580bf86c6)) (q (w 0xae0178019014e 0x912034c2530745 0x91444240c7853a 0xd5c0ca40cf8a22) (w 0x25a0b2c27304a2 0x2a6a04bc8e3035a 0x5be4e48675090e 0x228c08e80ef0839))) (q (q (w 0xf3c24e84f50ab2 0x179457440ef895e 0x11ac07783cb0bc2 0x168c56a83e10d5a) (w 0x31c3b08d3b02f6 0x1f0401388191826 0xac00c8697100e 0x29c01781610b92)) (q (w 0x1f2c1f985f6818f 0x26c42b582190e86 0x20bc6f0821704b2 0x172434b88290266) (w 0x3be06380a70056 0xca4124815306b9 0x2e544a98367065a 0x33c0bbc383160a)))) (q (q (q (w 0xaec13987e1110a 0x6bc0d98cfa819f 0x3bc09a80ce830f 0xac06385c90d2e) (w 0x85c45740c7814e 0x1f040c18c130c7a 0x102a067c813100e 0x85c03480671ab6)) (q (w 0x1f144178de10256 0x1b7404b810b1052 0x31c1b180cf0216 0x151c05386970b92) (w 0x19e015802f0032 0x9c40c8c1301e5 0x201428e4069900e 0x38c3454097897a))) (q (q (w 0x9644d8809707ce 0x4cc417821709fa 0x135c34b88290f8a 0x5dc288409780d2) (w 0xaec13987e1110a 0x1a404b8135018f 0xac03380bf00d3 0x19e0178019014e)) (q (w 0x19c04bc0b70031 0x81c0d681e8817f 0x165c4de87e2819f 0x13e424e856881df) (w 0x4040db40f389ea 0x54c06783108257 0x2832067c2bb1922 0x106407941338baa))))) (q (q (q (q (w 0xefc1d88420826b 0x7c48a4153876e 0x7e08381e5032e 0xc420bbc51510ed) (w 0x128a0c1c197185a 0x24c188830f05be 0x26420c4c04d03c2 0x696047819500aa)) (q (w 0x6260c98189032d 0x77641689a31049 0x7a60c989b31bed 0x7b61cc810b0711) (w 0x20ec3d4857b0ab1 0xed40a3815b029a 0x24bc1b141f38766 0x64c4ec80f703da))) (q (q (w 0x3ba0f6c82103e6 0x3be296823f0a0a 0x203a054c0a90f4d 0x121c4e4420393e6) (w 0x8665c48762840f 0x1fac2e584670899 0x209410c87630826 0x6ec4584219905e)) (q (w 0x7d60fa817a8377 0x5ea0fcc1f902f5 0x7dc0bd4221847a 0x8b613e817a83ef) (w 0x5ea0f7c1ef02f5 0x9ec0bd422f854a 0x8e64a8817a8467 0x5ea11ecb6502f5)))) (q (q (q (w 0x2a4c0bd42459786 0x94e528817a84a3 0x5ea131c4db02f5 0x2ce40bd426789da) (w 0x9f65e7817a84f7 0x5ea144c90b02f5 0x32240bd429f91d2 0xaa6625817a854b)) (q (w 0x5ea155c26b13c5 0x280c0bd42ad9632 0xb162a0817a856f 0x5ea165c60302f5) (w 0x90c0bd42d587c2 0xb6e5a3817a8487 0x5ea003c00702f5 0x1840bd415d82ba))) (q (q (w 0x5160a2817a80c3 0x5ea172c83502f5 0x33b40bd42f98b6e 0xc6e2e2817a862b) (w 0x5ea0fec1fd02f5 0x9ac70d43379792 0x1ae035817a84d7 0x5ea19cc3dd02f5)) (q (w 0x29dc0bd433d87de 0xd0e607817a8683 0x5ea014c02902f5 0x22a40bd42a38546) (w 0x82e105817a868f 0x5ea1a6c6cf02f5 0x96c0bd421d843a 0x27604e817a84b7)))))))) (q (q (q (q (q (q (q (w 0x5ea076c0ed02f5 0x1240bd41838306 0xd3e614817a8093 0x5ea093c12702f5) (w 0x1424602417b877a 0x19921abc6b70d66 0xee21aec5bf0b72 0x238c4ec801d035a)) (q (w 0x149c1ab435f8dd6 0xd86033882686af 0x1d8a1b2c19f0b85 0xe8c3c2829d0342) (w 0xdb65ad8d851986 0xe1619780fd0d3d 0xf3a015c02b104d 0x38e24f8e7d01c6))) (q (q (w 0x115423f80db0ec5 0xe2629380f90b4e 0xe4c3248cc30f09 0x2a044d9806d0ec6) (w 0x20843e2810b04e6 0x6b4455438d8a8e 0x2dc41bf837d040a 0xaec1ae83a1074a)) (q (w 0x13f40148994835b 0x209415f89bd08aa 0xae42d783de840b 0x1bac4ec8157019e) (w 0xae615d835d0216 0x19a420884b90ae9 0x28b4746820f02ca 0xf8c3eb874b10f6)))) (q (q (q (w 0xd742a3830100d2 0x1a61b080a70576 0x42c3eb865d10f5 0x9415d835d00ce) (w 0x64180836100d2 0x1a61b588948033 0x296a0b2c38f18d1 0xe841d18329052e)) (q (w 0x2f9c4c9805702ca 0x20b4740882f04b2 0x16bc44840579052 0x2141af8024841f) (w 0xc043f383df0d06 0xafe15d866506ba 0xc9c32e83570889 0x83c2d781ad00d2))) (q (q (w 0xaec1ae83010366 0x238c00e82b880d3 0x14ec01980250dd6 0xc040c38259057e) (w 0x199433c8669090e 0x29c06382bb00d2 0x22da00cc0570032 0x7844a589930896)) (q (w 0x644168e81105e 0x33a00cc01900ea 0x276400ec157003a 0x94471810b0dd6) (w 0x16046c2895e8067 0x16943b184c30ab6 0x149c1b688c50cde 0x15e05386231042))))) (q (q (q (q (w 0x11241e889ed0f95 0x1a41c68e1480d3 0xdb446287630b86 0x15c01286eb13b2) (w 0x20bc31180a706c2 0x642d183011042 0xa5c1b3872e80d3 0x21ec15983830cba)) (q (w 0xaec1ae80bf0fae 0x6b419683290662 0x31e00c80690b92 0xc440cb801d0325) (w 0x121c20a80f70576 0x21467b86790cce 0x6b419783270576 0x1a401d80c70066))) (q (q (w 0x6600c85c90602 0x77a00ec1af0a25 0x7403482bb06ba 0xe4405c40198032) (w 0x16a201dc6230067 0x12fc34440698a76 0x165a063cac50b26 0x31c2cf846d03a6)) (q (w 0x126c1c78a410e9e 0x1f1441380a70d2e 0x2dc10c40c79052 0x20b400c882107e2) (w 0x187420980c8819f 0x1bac4ec804d14b6 0x20b406780250216 0xc0412c80c70c46)))) (q (q (q (w 0x126c1c88d85071e 0x20a43e280a70d2e 0x592064c019105e 0x264c30d89d900aa) (w 0x172402b85b1004a 0xc0406386230192 0x1a5c24d8a410e7e 0x1f144148019014e)) (q (w 0x102202ac82f04b2 0xca419680930206 0x32fc29181e10312 0x20a43e2882d1192) (w 0xca401940578526 0x372c14988c9197e 0x15431180570b92 0xce41787c50032))) (q (q (w 0xcc00c80bf1149 0xa6202ac0a70d2e 0x6742d280578ab6 0x1e7445040bf8a76) (w 0xf8c05f87b70f62 0x1a5c02a80330032 0x1df44504055814e 0xe0c3f380af0f2e)) (q (w 0xcc053869700aa 0xa3446340198032 0x20241d240338456 0x1fc3fe40558b2e) (w 0x10cc15e830c80ff 0x1d2469e81e501b2 0xe4452081c10db2 0x243205fc3a1071e)))))) (q (q (q (q (q (w 0x1e6403682c9052a 0x1fdc08586eb0926 0x19a433c88fd004a 0x1b603f83010cca) (w 0x194a015c02b0031 0x21c431086c7113e 0xa2c5e881450452 0x512063c3a1074a)) (q (w 0x2e54145822917a2 0xac15d80c995f6 0xae05380190602 0xe841d2838f0869) (w 0x6261968d5e819f 0x78401980cf0652 0x1f144148e81105a 0xac03a80190c6a))) (q (q (w 0x2fa015c0a70d2e 0x67c3b18d7300fe 0x18d41d08d850c2a 0x208441487c50032) (w 0x1b203fc0a70d2e 0x19243b181e9060a 0x10fc3d289fd104a 0x1fc193832f0f0a)) (q (w 0x1f1400c802b014e 0xae4168e811042 0x6418080c9014d 0xaa036c02b0576) (w 0x2015c06d00ea 0x6418080a7016e 0x512000c8270056 0x1d8a036c81b0412)))) (q (q (q (w 0x10fc0cf83990106 0x641d08d850c2a 0x1d605388210056 0x4cc6c2812d098d) (w 0x1e1421f853b19ee 0x29c03a8327065e 0x400c88210056 0x1d601580968003)) (q (w 0x1eb2015c02b016d 0x34340ad802b1136 0xf8c1c187e7160a 0x1d4000801903da) (w 0x11fc1e683028003 0x1d652087d08057 0x265473f80f3189d 0xc3c27e828b01ee))) (q (q (w 0x18d46068055074a 0x168c5c081d70bf6 0x1fe05380010032 0xe8c3b1846f0b3d) (w 0xa2c1e685970b26 0xcb46d384f109fa 0x209c102807f064e 0x29c00c87c51052)) (q (w 0x400c80470002 0x35cc2cf4047814e 0x1d8c31086c90a06 0xd445ee8679004a) (w 0x13f414589ef07ee 0xc0402a83a1074a 0x1f1405380010032 0x38645cc40559052))))) (q (q (q (q (w 0x129447581a709ba 0x30fc3c28a790baa 0x154193832f1b4e 0x405385fb104e) (w 0x9203fc0470032 0xe9414583f7021a 0x29c00080190602 0x39fa041c07f008e)) (q (w 0x29e42ea83cf1aa6 0x2fe1938da7187e 0x29c606807f0106 0x11c00080190c6a) (w 0xc9c2da8c3e808f 0xaac2d1882700aa 0xc040008019008e 0x2fc5824055814e))) (q (q (w 0x168c31a8c0d00aa 0x400c80470556 0x6a023c0a70602 0x149c17b89e5025e) (w 0x303409884f1099e 0x5ca02ac5fb0c6a 0x1fe1d2853b065e 0x18dc02a828b0052)) (q (w 0xc042d185c70556 0x2f6c31a80a7181a 0x20e00c8001008e 0x11c4145807f04d1) (w 0x20c29a865f1742 0x29c2fd8635181a 0x602380190002 0x18dc293802900a9)))) (q (q (q (w 0x30342d185c705da 0x2d200ccbdb0c6a 0x233c67340478852 0x24741e74055832e) (w 0x65a03fc0f9093e 0x367c3bd40839956 0xee171803a816b 0xbc00080671021)) (q (w 0x16bc023402f812e 0x1e8c0a68a290702 0x1f04409825d102e 0x1782023c001100e) (w 0x149c20a8d91093a 0x274c2ad88d480cf 0xfc40b787a508f6 0x10044d987631d02))) (q (q (w 0x12403380f70a4e 0x25e01780a7008e 0x5bc23d805713a5 0x168202bc5270b5e) (w 0x2fe293816f0cda 0x16bc05f857b03d1 0x19c07b809700ae 0x29c01780470092)) (q (w 0x24841f8877280af 0xbc20081931366 0x12403380f700ae 0x15e01780a7008e) (w 0x10546c8885b0585 0x11c0bd85270092 0x19e02b802f014e 0x26343398c050bc1))))))) (q (q (q (q (q (q (w 0x10042938c3507e2 0x19c07b8119005e 0x15c01780a7008e 0x1bec6c28e0280af) (w 0x142c09b81750302 0x139c390804d012a 0x1e140c981970a72 0x1d8c54086491956)) (q (w 0x20a4410804b07ae 0x12e2a383630f8a 0x14ec0f982550f11 0xb60cf802d0b86) (w 0x1ada033c8930645 0x3dc29c84fd1a72 0x17340eb85e500ce 0xb42d783d717de))) (q (q (w 0x34e41914097808e 0x2fe1eb8bef03ae 0x14e427e898d0bc1 0x179401780bf01ee) (w 0x2fe1eb85af0b9a 0x2fc03380f703d1 0x25c1eb8bef03ae 0x11c02b83630096)) (q (w 0x38f2025c02f014e 0x21241b1802d0c92 0xfb41094067905a 0x2242338b89171e) (w 0x1f740338773053a 0x1a5c017804b105a 0xc8a025c0a700ae 0x32ac1a581ff0d76)))) (q (q (q (w 0x25e1b181dd01ee 0x182c12a88ed0f11 0x230205fc3bf03e6 0xd94064cc991b0a) (w 0x12405fc02f017e 0x15c1b1802f008e 0x1f62024c04b014e 0x25c02484f302b6)) (q (w 0x29c02b802f008e 0x22408f40478096 0x20bc0bd8071012a 0x440c820f1122) (w 0x395c3ba4049808e 0x101c0eb802d0d0e 0xd8c6fd8a8117de 0xbc022882f0092))) (q (q (w 0x11c00088191122 0xd94465402d814e 0xb43d5825b1182 0x11c40c884d105e) (w 0xb6053802f0002 0x8941d64047816e 0x213c3d140498642 0x412e880f1b72)) (q (w 0x1d8a025c047005e 0x289c3b540579b92 0x1fec243805716be 0x100402489d30be6) (w 0xb40178527044a 0x11640a14057808e 0xd94209879f1c2a 0x1f144148821104a))))) (q (q (q (q (w 0xd2407b812680e3 0xb405f8c350392 0x228204bc04b008e 0x1e2c04b83651086) (w 0x15c1b1869700e2 0xbc0168047014e 0x2d7c3b788a080af 0x11c02b8219030e)) (q (w 0x15e01680a70d2e 0x21340248e270329 0x96c1b280968093 0x20bc3d5804906c6) (w 0xbc0538057109a 0x11e0258047005a 0x20b43ee8881050d 0xb601680471122))) (q (q (w 0x257404c88d10ad9 0x29c016802f06ca 0xa4c02d8694808f 0x11c3918049803a) (w 0x1a544264047805a 0xb402387c91086 0x11e19f8796805b 0xda41d0829b0101)) (q (w 0x5341c08b6d0326 0x204c40c825d0f46 0xbc00088070f82 0xbc1b28d848097) (w 0x1d4c0e883a480af 0x7dc076834f0516 0x23ca038c02d0096 0x12c67880570706)))) (q (q (q (w 0x1c202bc02d014e 0x1eac5c980b706ca 0x12c017802d10ba 0x39c2025c057014e) (w 0x15c04c872306ca 0x12e017804b014e 0x15e6c480990169 0xedc1d88d3b0abd)) (q (w 0x12c4058821109a 0xc8a016c001005a 0x272025c11303ea 0x100c5984071867a) (w 0x1c603880868103 0x83416f89a503cd 0xe841d183690492 0x1e8c0a6838103f6))) (q (q (w 0x440387c11026 0xc8a04bc02d0c6a 0x2760eb8d6f19ba 0x248205acbff1059) (w 0x27405a8ac917fe 0x17946c283630746 0x25c1a588ed073e 0x29c017802d087e)) (q (w 0x37041358322813b 0x385a05ac34b0a5e 0x10fc04c87630c92 0x192432c40bf805a) (w 0x2fc04c8d9f1936 0x10fc6c283a30522 0x276016809d005e 0xbc000825d012d)))))) (q (q (q (q (q (w 0x2fe302868c812f 0xb44e985a70676 0x3dc16140ed8a4e 0x24740bd8763133e) (w 0x18c43fd80db093a 0xd94076845508e2 0xb206dc527005a 0x3ce01780a70712)) (q (w 0x38c1e689db19f9 0x149c01685790346 0x36c07980c9014e 0x29c0178097013a) (w 0x25c05b8724812f 0xbc0538527005a 0x1e8c7048782812f 0x326000880704ba))) (q (q (w 0x102041caf70105 0x1063ab87730ede 0x1d242d784611411 0x43c3c88b8707ae) (w 0x26cc0ab80ff0f2a 0x20c0208089134a 0xd8c3c5802d0c6a 0xf5c68382b68083)) (q (w 0xf34033847f0caa 0x1a5c01683630082 0x19e38183628083 0x33f206dc6f1133d) (w 0x36c13d83cd00ba 0x19c02a807d0112 0x10601683630082 0x32ac04183651869)))) (q (q (q (w 0x3852033c09d014e 0x22446080db06ca 0x2dc03380550706 0x27405380c90082) (w 0x10604b8363005e 0x11c426380bf0b4d 0x156293802d093a 0x354470b845501d9)) (q (w 0x3dc27c83d10132 0xbc29380411716 0x15404d4067814e 0x2e2c07b841500ce) (w 0x1560178041014e 0x362446883650251 0x29c373809900ae 0xbc020809d00af))) (q (q (w 0x1702020c05506c6 0x168c14f405591be 0x4051880680cf 0xb42fd8067005a) (w 0x2646cf87a280cf 0x19c000880704ba 0x26466e84148107 0xbc03385270e32)) (q (w 0x25e01680a70082 0x23b404b805706c5 0x29c2fd80670106 0x19e017802d0082) (w 0x68c2ef874d04b9 0x17ec00082c51036 0x10f431b853b0a6a 0x11c41348481143a))))) (q (q (q (q (w 0x15c053802d0cbe 0x9a4293853b06c6 0xbc033865f08e2 0x60168041014e) (w 0x1e52020c4651d05 0x1a202bc78d1346 0x1d9c3c4847f0342 0xe9c1b189a504aa)) (q (w 0xed41df80a703e6 0x4017802d1042 0xbc72480a6805f 0xd6c000c001005a) (w 0x22645f38894805b 0x21e43a58870805f 0x1a635f800080cf 0x2041c2c70001))) (q (q (w 0xe540004097859a 0x2761ba80008137 0x2051c16b0001 0x58c00040a782d2) (w 0x2fe1bb8000816f 0x2064c15f0001 0xb416040db86f2 0x3b6016823481c7)) (q (w 0x205dc0bb0001 0xb4400040f386e2 0x43611b800081ff 0x2087c2210001) (w 0xb3c000411386e6 0x47e1b780008233 0x23d2093c3970001 0xb41ac4129805a)))) (q (q (q (w 0x4be1228000825b 0x2098c8450001 0x2e740004133977e 0x50e0168ae0826f) (w 0x20a2cbcb0001 0xb452d414d89be 0x56e0168c6882af 0x20afc3ab0001)) (q (w 0xb42424163854a 0x5ae10a800082d3 0x20b7c9cd0001 0x353c000415d82ba) (w 0x186030800082e7 0x2052c0a50001 0xc54000417585f2 0x61e71a800082f7))) (q (q (w 0x20cfc02d0b05 0x116c00041418282 0x69e24880008347 0x20d6c3390001) (w 0xa8c00041b38682 0x74610580008393 0x20e9ce390001 0xb4126400183e2)) (q (w 0x77e016872083bb 0xe8a016c02d02c9 0x19a20b2c2490496 0x40c06180c51782) (w 0x3160b2812c8187 0x5962cd8b1704fd 0x7961a48d150149 0x198a0f3c6bb0149))))))))) (q (q (q (q (q (q (q (q (w 0x22520f4cbc118da 0x1e044b241ed8b5e 0xb4c6b68037156e 0x5f440c4037800a) (w 0x235c40b40ad815a 0x108c142406380c6 0x27cc15a86a30a1e 0x2c44360818f041e)) (q (w 0x224443788190d26 0x21f20f8c0ad0fc2 0x188c0f841f38c46 0x19c017c87d005e) (w 0x29aa033c0690452 0x75c46981fb8516 0x36c158806308c6 0x69c05681f106f6))) (q (q (w 0x19e03480671062 0x162c12c82e916e5 0x20441c5801f070e 0x80a0f8c87910fe) (w 0xa9c4ad42039826 0x8261148d4a840b 0x205a033c0670175 0x3d4437420b8ae6)) (q (w 0x30c062420d9122 0x64c0ca8107009e 0x51c0348203005e 0x21ba017c0bb00ce) (w 0x7c40ee404f9ba2 0xe941c388ad052e 0x327c00f88ff0b16 0x21e443f887b1022)))) (q (q (q (w 0x7e034802f10ce 0x2b9c4d88cd707d5 0x19e220802f88c6 0x3b20f8c58b03b9) (w 0x26bc124813b0dfe 0x2f9c3118cd30ad6 0x21b410b89b1034a 0x77209dc86910de)) (q (w 0x564033820f04e6 0x153a033c10502aa 0x9424786eb088e 0x4ec4f9856100ce) (w 0x19e03480bb0406 0x28b46a5802d0935 0xe1c139858b03ba 0x7c34b8259193e))) (q (q (w 0x1f5c43a887b1022 0x7e034806710ce 0xb65d085e516f5 0x2e82033c62902ad) (w 0x1b220abc1c905b6 0x2902109c5bf0b7a 0x5f42d781b70bde 0x21cc3e9886910da)) (q (w 0xa2c0164215901e 0xb60e48331129a 0x9cc1c3849503b9 0xb467f81ed0fbe) (w 0x1c14076402d842a 0xe1c0db8d410496 0x204c40e8c6d0416 0x1a400f8215005a))))) (q (q (q (q (w 0x3d405d402d8176 0x9cc1c3824f025a 0xe2c64f858b129a 0x204443c886710fe) (w 0x1d22016c069005a 0x35f40ef8a090292 0x1bac13983d70b5e 0x203c3e9886d1b52)) (q (w 0x3b601281670f9a 0x23f4445868f1bf1 0x39bc07c852f1b82 0x21b407680c7064e) (w 0x2ec34b8635101e 0x12343ef40ed8392 0x554080813d025b 0x27cc109845d00be))) (q (q (w 0xe1c6aa82730ac2 0x52607680bb19ae 0x10a430c8b2500cd 0x31c20983870ac2) (w 0x204c40b8bc10416 0x19e05d80ed0292 0xe1c1398c9f03e1 0x19c4088867145a)) (q (w 0x7c034802d0176 0x13f415884c0803f 0x16bc2f3811b04a6 0x21cc4368dd115ce) (w 0x312016c15100c2 0x104c07a81a50b16 0x19e0a8801700c2 0x26c423185050151)))) (q (q (q (w 0x5dc03384390826 0x7c2033c0610882 0x19c0f68413034a 0xb40a8801700c2) (w 0x1dac0208856805b 0x4f40bc812c8083 0x33642c581010302 0x104c66b8d55070e)) (q (w 0x532020c7cd0082 0xc12980371c32 0x5c02080038282 0x71a00bc08700e2) (w 0x69a020c0b70192 0x7c034802d002e 0xb61ed81dc802f 0x28b464f858b070e))) (q (q (w 0x5c033c87910ce 0x29200bc0bb00d2 0x434116853f068a 0x40d9407183ca) (w 0x1fbc09d4001821a 0x21e00f806900c2 0x18bc03b84370885 0x95c03f801108ee)) (q (w 0xf340bd841f0faa 0xc0f284ef0ed6 0x104c2d7802c80ef 0x262427e8206805b) (w 0x3e403b8413137a 0x140c09c8a0880ef 0x85c1eb881f09fe 0x1f4c43688570b5e)))))) (q (q (q (q (q (w 0xf4c42f407f8f9a 0xe1c209858b005a 0x18d434b807700fe 0x7c00b8069010e) (w 0x7e1c3802c802f 0x2ec034801700cd 0xb65f3886c802f 0x112033c07d1541)) (q (w 0x1a400b822903e6 0x86c6b640778366 0x167203fcba10c1a 0xdec04b82ff01ce) (w 0x14fc08a80e5064e 0x38644bc83a50746 0x21e087810d0516 0x1a644a186a713b5))) (q (q (w 0x11fc67e802b0342 0x179430481ad04ca 0x5c5d0860d00fe 0x363c699820a8057) (w 0xf3404383a5004a 0x6cc03b802b0516 0xae034810d0452 0xda016c02d10dd)) (q (w 0x188c1064037821e 0x2df203bc22910fa 0x25e41d2843f121a 0x36a422a8bb08153) (w 0x65c02e81310ca6 0x1fc13e807d0062 0x1403b80a90516 0x5c034810d0056)))) (q (q (q (w 0x205c140880e8057 0x75c535828b129a 0x36c15886c100c6 0x69c03480ad06f6) (w 0x2ea455040318056 0x2534407825d0f46 0xc40ab828b079a 0x1a400b802b034e)) (q (w 0x97448687a28057 0x250c1cc830c8063 0x36a40a7888e80c7 0x940cb81950dd6) (w 0x2a64fe87a280ef 0x2ea056c6f9101d 0x3743c3402b8056 0x70c0b68c0a818b))) (q (q (w 0xaa063c52907e2 0x90440e40e7817e 0x2d4c328894c81db 0x3dc1cc807d018e) (w 0x2b40c98195004a 0xac0a3801702ce 0x5b2063c06901ce 0x38641cc8201087e)) (q (w 0x9ec71f8bb91752 0x5c0c9819500fa 0x39c03480c7028e 0x2b2015c0bb0056) (w 0x9fa063c02513b2 0x65c03e8ba91a26 0x3d6056839901cf 0x1fec1e084c908e9))))) (q (q (q (q (w 0x184a08dc5270ce2 0x274c1e3868d07f6 0x46e293811b0b4e 0xe8a096c3d30059) (w 0xa2c194832d02b6 0x4b41148bb9055a 0x1dc085804d00fa 0x1f3401280ad018e)) (q (w 0x1a400b802b0236 0xb6c01b85308237 0x132435785890c96 0x169c1d3888b08fe) (w 0x15a01bc5271cfa 0x1c1c2868f0d72 0x1e70c864b0466 0x192c2d5851f0165))) (q (q (w 0x7240ab8e3f1c32 0x15c1978cb88167 0x98c6b6851f03ae 0x11c4059800717a2) (w 0x38cc27e81c9002e 0x1794541884a800f 0x1684036868d079a 0x13f403e80ad000e)) (q (w 0x1dc06381911c66 0x1a408d8037004a 0x1e05d80170056 0xae3d68e6f1315) (w 0xc9c19f8c510f25 0xde06d837b0742 0x302202bcbe50ed1 0x2ea036c08908ce)))) (q (q (q (w 0x3dc34f40b383e6 0x31e18e8325064e 0x18403482290165 0x45c16140b3800e) (w 0xc9c19f87930096 0x7d418c82c28097 0x12c1d2828b14d6 0x2ec0d380370232)) (q (w 0x2ee40338570806f 0xe8c68a828b02ba 0x2ec06d837b018e 0x8bc5bf814c8097) (w 0x29ac0fa81d280cf 0x1b402b806702f6 0xdc027804b0562 0x163403480b30176))) (q (q (w 0xde0038061002e 0x4b4016801f10bd 0x2f405d825700d2 0x8a408680010a7e) (w 0x1a4200fc00703ca 0x31c1938bb505f6 0x2ec06d837b0742 0xc4c0fd83a4805b)) (q (w 0x2ec01681e7064e 0x7e0038037003e 0x43468a82330c19 0x11544448652805b) (w 0x1fc001807d1812 0x31c041831b03a6 0x4340878069005a 0x1c00f80bb0452))))))) (q (q (q (q (q (q (w 0xe8c1458bf68007 0x156c355402d86f6 0x115434c83c70c9a 0xb0c310807d1812) (w 0xc6413383f51772 0x4640ba831b03ea 0x1a401680db0106 0x2ec00181a70552)) (q (w 0xe0038017003e 0x194c17f868f08e1 0x29418f8233019a 0x17408980f3068a) (w 0x5c08680010a7e 0xc7a000c00703ca 0xa2c1938bb90162 0x36c1bd83a30742))) (q (q (w 0x7c0018001000e 0xf3c5c185a0805b 0x16431786470902 0x31245dc8055038a) (w 0x53408f81f50626 0x20c08c81750636 0xc0f28001005a 0xe0038017003e)) (q (w 0x7340974017817e 0x11e45dc401f864a 0x65407b807d063e 0x5c00181470326) (w 0x28140c9402d800e 0x7d401bc165064e 0xb0c427804e8097 0x74c05180b70ae2)))) (q (q (q (w 0x51c0c980f70096 0xb40018119002e 0x942025c0bb000e 0xb404181190636) (w 0xc00380170096 0x79c1898036802f 0x51c059802d01fe 0xb600380170006)) (q (w 0xc7c59d83450b55 0x64c0ca80f700fa 0x2740f28147003e 0xc00b802d0002) (w 0x5f44394001800e 0x15c41c980ed1462 0x43f881b28007 0x249c43940078b46))) (q (q (w 0x80c1d0817d1622 0xd0c03e873c802f 0x3c200fc0690002 0x235c16e81b10b3e) (w 0x7c0eb81ef0b56 0x143c335842107a2 0x9640bb89ad09fa 0x1a42d180010882)) (q (w 0x4aa00fc94d0662 0x2214437838704e6 0xb6034801f0fc2 0xb444c87ef10e5) (w 0x3bc1018025002e 0x2f408680690412 0x1cd43b54017800e 0xfc44c58570805b))))) (q (q (q (q (w 0xb619888b9005a 0xb401280651745 0x1a405682050662 0x8a40008017008a) (w 0x2ec00380050b46 0xa2c0d68bb8800b 0x1e1d083a30662 0x5e093809b0b55)) (q (w 0x2ec1bd800701d9 0x2042003c00501b6 0x8bc132402d8542 0x165400f823e806f) (w 0x23fc58884630406 0x2d0200fc3a3074a 0x1f40d68aa311ae 0x7c1458bb902f6))) (q (q (w 0x168c000860f03ae 0x684294813e803f 0xc2c188894301ee 0xc60bd828b0062) (w 0x19cc07a80f700a1 0x7c018875301ce 0x6ec16c81cf05de 0xd4c0eb87f10562)) (q (w 0x7e2d180010c1e 0x250c2948ae711fd 0x13f4013818f0616 0x7c06f80d709ea) (w 0x430781d70562 0x3bc016401f8b46 0xb446e825c805b 0x75c00f80250006)))) (q (q (q (w 0x1c15880010c1e 0xe00280690b46 0x2d2416c80371c7d 0x400181cb03de) (w 0xe05d8005000e 0x1ea002ce190a89 0xd5444b82ff0506 0x3a41f8843f0aba)) (q (w 0x203c38f8810800f 0x21c428401f82fa 0x416a81b3021a 0xc198867b0b46) (w 0x21c4fd89f2805b 0x6cc40788110063 0xde2d1800105aa 0xb443f803110e5))) (q (q (w 0x14fc0878007006e 0x3cc034810d000a 0x6cc001805d07f2 0x162d1800105aa) (w 0x338a003c0a9101d 0x1a40028007005a 0x9444e8886800b 0x944f585e50fe6)) (q (w 0x1a402e83f9000a 0x44c2d180030002 0x3404f8e3e800b 0x49c00b809b07e2) (w 0x340be8006801b 0x416a837b003e 0x29f45dc400d8b46 0xb941bd800d035a)))))) (q (q (q (q (q (w 0x10c71f400d8002 0x5e0b980170216 0x5f440785630f45 0x9400b87f300d2) (w 0x36c034837b001a 0x14000800305ca 0x27c4b38d2c801b 0x2c0688b3b09ea)) (q (w 0x5fc091831b0266 0x5e00082e505b2 0xd3409880f70619 0x1d8200fc331162e) (w 0x7c40788110ff2 0x18c12e401f8222 0x1fe443f402d887e 0xb400f88730ef2))) (q (q (w 0x73c04b81c70222 0xb5408f82b1002e 0x34000800500d2 0x29aa001c0030b46) (w 0x2534145830b03ae 0xc0038ce30662 0x1400680690562 0x221c08583fe8007)) (q (w 0x1a400180250fe6 0xe05d800d0562 0xe140034005817e 0x32405b81ba801b) (w 0x24342b840178002 0xb545dc828b002e 0x59c0ca802500fa 0x1400181470002)))) (q (q (q (w 0x8f200bc0690b46 0x3964012401f813e 0x58c1e6801f05aa 0xc0a380a70146) (w 0x168c0008005002e 0x13f4198842c805b 0x94406e80d509ea 0xc40b380248063)) (q (w 0x9440d680c9000e 0x1400181471772 0x213c3dd4031805a 0xde003894d10e6) (w 0x7c0fc859b1c7d 0xf3401b80c9016e 0x5c01680310516 0x1400181470002))) (q (q (w 0x388c72240038176 0x57c0fb8e410446 0x2e8a002c0010006 0x5340c380350486) (w 0x168c4db85dd0abe 0x140fb810d021e 0x1ee200bc0010006 0xa240ba807d19ba)) (q (w 0xc00281f7002e 0x12aa001c0bb0002 0x25c17f80e10d1e 0x1aa406982fe800b) (w 0x5e04b84f909f6 0x1acc60e84690055 0xbf41e78007195a 0x1407580e901ca))))) (q (q (q (q (w 0x14fc2ed8601002e 0x1a408685a30596 0x16000800301e6 0xbf457e84e901c1) (w 0x142eb86b10d6e 0x168c165853f012e 0x1608680010006 0x6740d5808907d1)) (q (w 0xe8a00bc7db0346 0x1d240e081bd052e 0x366404a810101b2 0xc3c3e6832d002e) (w 0x64c0cb81b1009a 0x9409088870306 0x180435483cf0c26 0xb7434b85c90bb6))) (q (q (w 0x3dc0798069017a 0xb2c29f868f019a 0xc08680010b46 0x175c4c386b6802f) (w 0x1406682ff002e 0xb2c29f80f3012e 0xc08680010b46 0x32e4443400583ae)) (q (w 0x176c5f584f8802f 0x175c19a85e0803f 0x1a1407084a1003e 0x176c5f58ab6803f) (w 0xac2eb8c5a8057 0xbd400b8025003e 0x75c00283270aee 0x14fc0348097021e)))) (q (q (q (w 0x43400085a30596 0x299c69040058006 0xbf40558017832e 0x168c165853f0d66) (w 0x40018069021a 0x14bc00b401f80fa 0x7c08a80168057 0x7e03e8069021e)) (q (w 0xac00f8577002d 0x2e8c1e8807d013e 0x1a400285e31ada 0xc2d181b3021e) (w 0xc32002c10d0002 0x19840e08191065a 0x17c2b082d70fbe 0x2ab431482730e7a))) (q (q (w 0x21bc209861f0072 0x80c58787e1110a 0x5e14582290412 0x1e4a00fc3f1055d) (w 0x19bc3a9800d0342 0x1634145864508aa 0x1a400b8045003e 0x178c2f283d11746)) (q (w 0x6cc00282330bba 0x168c165853f05ba 0x1608680010006 0x123c43786230c81) (w 0xf44443810b09ce 0x1a4012828b0bca 0xb5419b85dd0bc6 0x142d1800103f2)))))))) (q (q (q (q (q (w 0x1f403b4005817e 0x29f40ae400d9772 0x6a200bc13706f6 0x6140c6843d03a2) (w 0x14bc24f852700f2 0x7e093800309ea 0x75c015c8dd110d 0x7c016c0251746)) (q (w 0x4cc158817f01a2 0x5c008812701b6 0x1400085a303fa 0x1654534401780d2) (w 0x97c11c85250356 0xc494839b038a 0xbc6cc401f8002 0x65471280af122e))) (q (q (w 0x7c008823900fa 0x49200fc92906f6 0x13f4017c593122e 0x36c099817f09ea) (w 0x7f400b8929003e 0x1a400280010b46 0x19cc65181968063 0x71411c852500fa)) (q (w 0xd600185270736 0xe8455b8327043d 0x2c008825f14d6 0x168c0fe837b006a) (w 0x2e00185270002 0x36c099817f0829 0x1400180310016 0x32005c01700d2)))) (q (q (q (w 0x16ac06d801f04be 0x1a400b800b1746 0x1400085a303fa 0x34158802a801b) (w 0x2c0128ba303ae 0x2e03480010b46 0x10c4535806b055d 0x1bc098818d0bae)) (q (w 0x6e447e849f023a 0x1acc358860101b6 0xbac01680010006 0xac404b82ef05e2) (w 0x1a4000809b01b6 0x2c0af81cf0396 0x30ec5a6400d800a 0x92008c4fd0a4e))) (q (q (w 0x2ee403e80110dd6 0x1acc1d183a10516 0x1c1bd82f305f6 0x5e494802e8023) (w 0x33dc5d18cad1a25 0x1acc27e80170a4e 0x36c15882f105d6 0x340af80070022)) (q (w 0x400180690016 0x2e9c229400b800a 0x4a40da869b0826 0x3600080c9016e) (w 0x2694311875b0171 0xa2c54683a50652 0x65403e8bb902d6 0x3429e8007048e))))) (q (q (q (q (w 0x1a5c2e485a303fa 0x2c03481470002 0x1f8a006c003000a 0x24a40928595020a) (w 0x2140628d808023 0x3dc07e8011082a 0x276401281470326 0x340208147000e)) (q (w 0x1e001800b00d2 0x7e471f815f16f1 0x2ec0008005000e 0x4cc06a8250800b) (w 0x13743368e610036 0x5bc2ef82611af6 0x405d85a3068e 0xbc41758c3e800f))) (q (q (w 0x1ef44948a6e8017 0x36c0a380410032 0x2e8401484fd0016 0x7e400381cf007a) (w 0x168c0348145068e 0xc00280bb0bf6 0x11e453540058002 0x2941a2821d00e2)) (q (w 0x1400081f70006 0xe1498e1c8003 0x1022002c0910001 0x8a41388137017a) (w 0xca429180930006 0x7412c805b06f6 0xe1498cbf1192 0xc3e088130d29)))) (q (q (q (w 0xad4194830a8007 0xcc0c480ce800f 0x2a1c003800b841e 0x1f8444288191122) (w 0x1434b80010006 0x1e546e180248007 0x1a941f98074800b 0x1e198817d0d46)) (q (w 0x3615a832b0615 0x3642f785bb0381 0x8c411585af1bd6 0x1b8c2cc80c3020e) (w 0x2640f0800d032e 0x4046ae40118002 0x30c08382110462 0x173c0cb8b8d0b32))) (q (q (w 0x7b404c801783c2 0x431a80110fd2 0x1cac16b84968023 0xfcc2fa87410e8e) (w 0x10b43518667096e 0x19ec0ec83070612 0x8443514019820e 0x9dc13c80a10666)) (w 0x30c0838019001a 0x1f740cb86eb032a 0x225404c867b1102 0x3631a80010022)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,72544035552950052224974963),(2,616566985831073180261693440024),(3,299616552488360945423858597922),(5,2676402503541994731578532862389300036100210722),(6,74962293182685115973525559),(10,107212048482320),(11,313090019938341405723372708656549351145486),(13,5050916748231600545349192463335539),(14,16106512419),(18,14362787926),(19,119309226369078),(29,36271944012000234521886754),(31,54978802999310),(35,1080947481573720121),(36,16107053103),(41,6576889867),(52,219),(64,247617327739620395211049787426),(65,12282405043),(69,54978735783953),(70,1823983689890152463),(72,1117024664419745839),(80,30225064163442219831934982),(82,12349530278),(86,123709689348150),(87,827452),(90,616566985831221806749401137199),(93,114),(97,1035927977571049491),(103,19940691821695221934737356222617665570),(108,1823976541990764550),(113,1378131176279400466),(124,1121528812796452979),(128,1841990940500246534),(154,69823546725035202713952406),(161,168229104672791),(169,136355549864131),(175,227),(176,136903627661494),(180,27202085446041802861789190),(184,94018043199622),(207,16322417255883433553510406),(219,224308493058145),(234,824185123242172430),(237,255045873156951779398740230154),(238,3615971691303138312198),(244,9150620988537509134390),(245,10847144912192706764806),(246,1117019159479083107),(255,1121496924475826326),(263,1080990362124550243),(267,794701),(275,6107619347),(285,1837523630058733593),(287,1117015867520909405),(302,123707273224246),(317,1085460978416599086),(320,63229502742619),(341,9187564043226314096687),(363,1824007879146037254),(371,30226724415445399721230361),(374,9187564043226314358899),(430,7718346802),(434,1121520015293784209),(468,1841990940970115082),(484,1121523864993980569),(489,7718264919),(504,1013428126678753425),(530,6510190606),(537,1751930493898776586),(544,7584129121),(596,123152886399023),(599,995415927595483293),(620,66528171753532),(635,2028471242300489109506482273075206),(640,30239791308823),(643,450386354170511374),(646,15052993577442018426905),(657,508961736628649998),(665,8855085728705661911054),(667,224307083747416),(687,1040455772025577518),(721,1859699),(728,194621209362531),(758,544999333499256905),(764,15053083657681976754216),(813,9187523502031762809013),(831,15089887040847741313058),(841,1080930438875078768),(842,62129118240802),(862,9150665987699942031416),(872,517944196267687955),(875,1269807),(877,131951865233435),(881,3154403342),(882,75264229273503114548084790),(885,5838921742),(891,3186983),(902,3186995),(919,247604632505755320172889169930),(921,12214206511),(924,1080944184179867760),(930,134704335847539),(955,1121523862913581171),(985,247614305093047990154204168202),(993,247615512838154373681889107974),(999,1080983765054783575),(1007,6174761042),(1015,7584096347),(1017,1117012562409316439),(1030,62125561430054),(1054,75263602079690012673384598),(1073,128100822999078),(1080,63229167198250),(1118,2028466291749516060052333485318150),(1124,7583760431),(1136,15503646746),(1139,544999333566062641),(1183,66528171671602),(1221,458781),(1237,385050),(1278,745501),(1312,1842027227269890082),(1314,7969961796231957798986),(1360,6107144206),(1374,1121528813870399686),(1383,1085494518957662409),(1412,118211594469399),(1424,458805),(1425,991285),(1427,14315123789751940145186),(1432,14905419600110645796898),(1472,1121528813870399654),(1477,385046),(1487,277330306866150144393750110242),(1496,6107561998),(1504,1035927977571672118),(1527,63228831383590),(1552,63228898762790),(1590,1116992770998689846),(1596,9187559539076192723097),(1624,1035926881885814886),(1627,4966629423),(1631,7583793199),(1632,3221610534),(1644,8120967241),(1742,66498484090639526938230929),(1781,517971138664914991),(1863,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x13da008c5bb0d45 0xb8426c86cb0856 0x2fba00cc0cb033e 0x14c00c81e30046) (w 0x17b43328197032a 0x207463680990033 0x204c40b81e91782 0xc000800d0f82)) (q (w 0x1bac07e8004803f 0x16bc00b4005832e 0x1a5c31a80990dc6 0x21b2014c001002f) (w 0x1cc16b818b095e 0xe3c7478b310336 0xe841d2877306f6 0x1d1435983270116))) (q (q (w 0x1e5407c852f09ea 0x3dc08380fd004a 0x65c37581951962 0x22043ee8001000a) (w 0x7c00080990052 0x1a440740058006 0x198c17086cd0a96 0x91c0ed86830cca)) (q (w 0x4042fc40299026 0x9dc01183ed0422 0x2cc2015cbef1842 0x1adc193803f1642) (w 0x78c01480d90dca 0x65406180530056 0x1f0434b8635032e 0x2f0440b80271026)))) (q (q (q (w 0x400f80050132 0x6bc34a40038006 0x7844068deb0b76 0x1f84442800a800b) (w 0x7840488697000a 0xcc401d400585ba 0x22441498cbf1192 0x2062002c0050fba)) (q (w 0x143e088130d2a 0x1b42002c0030002 0x764397400b8206 0x9dc0cb822b0462) (w 0xb74000809904ea 0x20f200fc8810fba 0x52c29787b50336 0x3f421980250f2a))) (q (q (w 0x65c375819501ee 0x2c04640278fba 0x2c9c3b9802704de 0x3400f808b1662) (w 0x4002800305ba 0x32005c8810fba 0x40058005002e 0x8ac06181da8017)) (q (w 0x9d413b81970462 0xac14681da801b 0x1f0431a82dd0d2e 0x31b400c40179026) (w 0x14c00b881d03d2 0x65c0ca800d0186 0x204c3e082dd0132 0x140058bc1102e))))) (q (q (q (q (w 0x436b80030002 0x1633d80068007 0x2262003c50104ed 0xa3c00e8885000a) (w 0x12005c7330526 0x16198867b0022 0x5a459383291315 0x32dc20b84130866)) (q (w 0x1e5c29784f907a2 0x1b8c0038293110a 0x41c07e810301ee 0x65c3758025032a) (w 0x3600080990002 0x3400085c90015 0x12bc6ce400b8006 0x262c1bd87bb0336))) (q (q (w 0x28413c400d8742 0x5e19483070023 0xb5c439800d0269 0x5c1d0838f1662) (w 0x1b8c446879b0ef2 0x41c07e810301ee 0xa3c1488195028e 0x140008197000e)) (q (w 0x65c2e48007051e 0x2912002c0010dc6 0x21fc209859309fa 0x12003c873047e) (w 0x2b3c00082ab0c6a 0x2642d186eb004a 0x1600080030016 0x1e8c12e87ef1021)))) (q (q (q (w 0x2064034880f13fa 0x1ccc591867e8017 0x207440987c1036e 0x2b2006c5a30556) (w 0x2c006881100d2 0xe00280030002 0x1604c81d51715 0x22644378b230f85)) (q (w 0x2e2c47086950212 0x8ea005c01d000a 0x19fc0db400d9482 0x7434a40179646) (w 0x7600084a90882 0xd2c1e485d70149 0x143427e879709f2 0x7e43d88850a6e))) (q (q (w 0x143400f81170f2d 0x21ec10b88850a6e 0x1f8444283a11482 0x13e200fc001051e) (w 0x14bc1e481170bae 0x941738796804b 0xa3c00f8327014a 0x1f844428001051a)) (q (w 0x2214000803f10f6 0x218403487ce803f 0x14c1d4823a804b 0x10940cb89ab0f2e) (w 0x400f820f18f2 0x7e43d87e1110a 0x7c44c80170a0d 0x1f8404c887b004a)))))) (q (q (q (q (q (w 0x4001801d110a 0x760248000802f 0x26ac00fc3650db5 0x1f8444280010a66) (w 0x14a402386bc804b 0x9e44c84f509fa 0x9c43080690015 0x1c34071893f090e)) (q (w 0x3dc0608b23164e 0x226428381971356 0x22140008301004a 0x64331400b8fc2) (w 0x7c44c86930033 0x83c44885331356 0x22143f080990016 0xc1808017003a))) (q (q (w 0xa2c660400b8002 0x196c3bb83170036 0x2e0455e82ed03ae 0x2c00185a30bf6) (w 0x341d040178002 0x21b2006c21705ce 0x217c1e9801b80d2 0x21e40068795016a)) (q (w 0xa345c580f71102 0x2643718005051e 0x33c02981da801b 0xa3406085af071e) (w 0x67a00ec3a10dc6 0xd743c8805301f6 0x7e06085b9037e 0x14c05281d70055)))) (q (q (q (w 0x7c00e85af064e 0x2e2c06086970602 0x26437180051356 0x75c4318776803b) (w 0xd2c0ff80a50106 0x2e2c07b800d003a 0x7ac008400d8c6a 0x461478b270dee)) (q (w 0xd943da89fd0035 0x1b14438401b8ee6 0xac4332826d0742 0x75c0528325064e) (w 0x6c2d780530056 0x3dc06082910dc6 0x1a5c5c589ab000a 0x3400086350132))) (q (q (w 0x2c0018001002e 0x1e0348006801b 0xe7426c80af0101 0x2c8c66c8b9f0d46) (w 0x185c33240178cf6 0x840718cb704f2 0x2c9c008870d0046 0x19ec00b88750037)) (q (w 0x18d418080071646 0x26ac06080f70b92 0x1404c86e31716 0x1a43f940078002) (w 0x424008401d90ca 0x2c8c00b887510b2 0x1b8c0028007003a 0xc045c589ab0182))))) (q (q (q (q (w 0x2c2e4800d0c6a 0x1e00080990006 0x219455083f10f75 0x343f988730ef2) (w 0x264371801a8023 0x16ec47380ae802f 0x44591867b002e 0x26ac00280c10522)) (q (w 0x2642e483011716 0xc00380690002 0x19940a183a0800b 0x364341838f0e22) (w 0xa3401581e303b6 0x22540f6850700a6 0x30404c86e3111a 0x141a003cb8b1356))) (q (q (w 0x2643718881002e 0x465c589ab0182 0x19ec37185af0031 0x14c0f1819e802f) (w 0x16ec2dc835d1842 0x19ec5918011002e 0x26ac37180c1000e 0x3400280991716)) (q (w 0x18d400183010002 0x24000c0bb0016 0x161da80008007 0x2003c3b10001) (w 0x4c0004009801e 0x363e480008017 0x5c2007c8430001 0x4600480030016)))) (q (q (q (w 0x42af816102a5 0x148a009c00702be 0x1ce404c800d001e 0x5e004800b0006) (w 0x22f43ef84bd09c5 0x117c22c83d90f66 0x6645d8845302b2 0x34113810b0826)) (q (w 0xf4c2d8400f801e 0x2540ee81010e7e 0x20dc113800f011e 0x5c2af80131016) (w 0x172439c80691076 0x1c001800d0002 0x36005800902be 0x1a441d82810175))) (q (q (w 0x400688490e72 0x2600180090016 0x65a005c27b0029 0x1c00288371612) (w 0x22400540058002 0xc000800900fa 0x26400240038022 0x20ec1e980ba800f)) (q (w 0x4003800980d2 0x1c0018004800f 0x10012 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h32 h39 h53 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u98 Z1837 98),Z2681⟩,⟨⟨(R u39 Z304 39),Z4141,(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R Z1177 u95 95) u119 119),(R Z2058 u103 103),(R u62 Z2971 62)⟩,⟨Z522,Z1341,Z2226,Z3521⟩,⟨Z715,(R u32 Z1503 32),Z2368,Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z1905,Z2753⟩,⟨(R (R Z352 u79 79) u103 103),Z1211,Z2094,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z561 u79 79),(R Z1391 u123 123),Z2252,Z3639⟩,⟨Z821,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2482 u111 111) u128 128),Z3943⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,(R Z1072 u117 117),(R u98 Z1950 98),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z417 1),Z1256,(R u34 Z2134 34),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z615,Z1418,Z2271,Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),(R u98 (R u82 Z2577 82) 98),Z3983⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),(R u39 Z2018 39),Z2932⟩,⟨Z455,(R u18 Z1293 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3328⟩,⟨Z651,Z1455,(R u62 Z2332 62),Z3901⟩,⟨Z935,Z1792,(R (R Z2645 u119 119) u123 123),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z973 18),(R u98 Z1841 98),Z2692⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4147,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z2989⟩,⟨(R u15 Z530 15),Z1355,Z2231,Z3546⟩,⟨Z720,(R u62 Z1509 62),(R Z2379 u126 126),Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u34 Z1917 34),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z383,Z1218,Z2106,Z3111⟩,⟨(R (R Z588 u16 16) u140 140),(R u32 Z1395 32),Z2256,Z3651⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3948⟩⟩,⟨⟨⟨Z194,Z4092,Z194,Z194⟩,(R u18 Z1077 18),(R u39 Z1965 39),Z2898⟩,⟨(R u1 Z424 1),Z1264,(R u98 Z2151 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨(R u15 Z619 15),Z1429,Z2281,Z3800⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2594,Z3990⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4125,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z2025,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z491,(R u18 Z1306 18),Z2198,Z3449⟩,⟨Z663,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u62 Z2339 62),Z3907⟩,⟨Z940,(R u34 Z1800 34),Z2653,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),(R u53 (R u39 Z1855 39) 53),(R u53 Z2706 53)⟩,⟨⟨(R u39 Z316 39),Z4154,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1190 32),Z2077,(R Z3012 u126 126)⟩,⟨Z542,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2236,Z3560⟩,⟨(R u15 Z735 15),(R u62 (R u32 Z1515 32) 62),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u53 Z1039 53),(R u98 Z1936 98),(R (R Z2801 u117 117) u126 126)⟩,⟨Z400,Z1235,Z2115,(R (R Z3119 u123 123) u128 128)⟩,⟨Z599,(R u32 Z1401 32),Z2261,Z3706⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),Z2512,Z3953⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4098,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R Z2908 u119 119)⟩,⟨(R u65 Z440 65),Z1274,(R u98 Z2158 98),Z3317⟩,⟨Z628,(R Z1441 u96 96),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3854⟩,⟨(R u82 Z912 82),Z1746,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3996⟩⟩,⟨⟨⟨Z283,Z4130,Z283,Z283⟩,Z1141,Z2031,Z2948⟩,⟨(R Z507 u66 66),(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R Z668 u79 79),(R u125 Z1482 125),Z2344,Z3911⟩,⟨Z951,(R u34 Z1811 34),Z2664,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z999 82),(R u53 Z1872 53),(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4163,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u32 Z1199 32),Z2088,Z3085⟩,⟨Z554,Z1381,Z2242,Z3632⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1548 u96 96) u126 126),Z2472,Z3937⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1052,(R u98 Z1943 98),Z2872⟩,⟨Z404,Z1247,(R u34 Z2122 34),(R Z3123 u128 128)⟩,⟨Z610,(R u32 Z1407 32),Z2267,Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R u39 Z2014 39),Z2912⟩,⟨(R u65 Z447 65),Z1285,Z2172,Z3323⟩,⟨(R u15 Z633 15),(R Z1446 u96 96),(R Z2324 u111 111),Z3896⟩,⟨Z922,(R u39 Z1764 39),Z2636,Z4000⟩⟩,⟨⟨⟨Z293,Z4135,Z293,Z293⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2054,Z2965⟩,⟨(R u15 Z513 15),(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1494 u95 95),Z2357,Z3916⟩,⟨Z962,(R u98 Z1827 98),Z2673,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u98 Z1838 98),Z2682⟩,⟨⟨(R u15 Z305 15),Z4142,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1178 u119 119),(R Z2059 u103 103),(R u62 Z2972 62)⟩,⟨(R u15 Z524 15),Z1343,Z2228,Z3524⟩,⟨Z716,(R u62 (R u32 Z1504 32) 62),Z2370,Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z353,Z1212,Z2097,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z563 u79 79),(R (R Z1392 u95 95) u123 123),Z2253,Z3641⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R Z2483 u111 111),Z3944⟩⟩,⟨⟨⟨Z186,Z4089,Z186,Z186⟩,(R Z1074 u117 117),Z1955,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1259,(R u34 Z2137 34),(R u62 Z3194 62)⟩,⟨Z616,Z1423,Z2273,Z3794⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R u98 (R u82 Z2583 82) 98),Z3984⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),(R u39 Z2019 39),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z486,(R u18 Z1299 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3424⟩,⟨Z652,Z1464,Z2333,Z3902⟩,⟨Z936,(R Z1794 u103 103),(R (R Z2646 u119 119) u123 123),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4037,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1850,Z2696⟩,⟨⟨(R u39 Z310 39),Z4148,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1182,Z2067,Z2994⟩,⟨(R u15 Z531 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2232,Z3547⟩,⟨Z721,(R u62 Z1510 62),(R Z2380 u126 126),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u53 Z1027 53),(R u34 Z1922 34),(R u62 Z2767 62)⟩,⟨Z384,Z1224,Z2111,Z3113⟩,⟨(R (R Z590 u16 16) u140 140),Z1398,Z2257,Z3697⟩,⟨Z830,(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3950⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4095,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1081 18),(R u39 Z1971 39),Z2904⟩,⟨(R u1 Z426 1),Z1265,(R u98 Z2152 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R u15 Z620 15),Z1430,Z2283,Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2597,Z3991⟩⟩,⟨⟨⟨Z244,Z4126,Z244,Z244⟩,Z1129,Z2026,(R u125 Z2943 125)⟩,⟨Z495,(R u82 Z1316 82),Z2200,Z3488⟩,⟨Z664,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u62 Z2341 62),Z3908⟩,⟨Z941,(R u34 Z1801 34),Z2654,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z985 18),(R u53 (R u39 Z1866 39) 53),(R u53 Z2707 53)⟩,⟨⟨(R u15 Z317 15),Z4155,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1191 32),Z2080,(R Z3016 u126 126)⟩,⟨Z546,Z1369,Z2239,Z3561⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u62 (R u32 Z1516 32) 62),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u53 Z1043 53),(R u98 Z1937 98),(R (R Z2804 u117 117) u126 126)⟩,⟨Z401,Z1236,Z2116,(R (R Z3120 u123 123) u128 128)⟩,⟨Z604,Z1403,Z2262,Z3726⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),(R Z2537 u117 117),Z3954⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z2909 u119 119) u128 128)⟩,⟨(R u65 Z441 65),Z1277,(R u98 Z2160 98),Z3318⟩,⟨(R u15 Z630 15),(R Z1442 u96 96),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3866⟩,⟨(R u82 Z914 82),(R u39 Z1751 39),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3997⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2051,(R u125 Z2955 125)⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),(R Z2218 u111 111),Z3495⟩,⟨(R Z670 u79 79),(R u125 Z1491 125),(R u62 Z2345 62),Z3912⟩,⟨Z952,(R u34 Z1813 34),Z2665,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1887,(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181)⟩,⟨⟨Z329,Z4165,Z329,Z329⟩,(R u32 Z1200 32),Z2089,Z3086⟩,⟨Z558,(R Z1388 u95 95),Z2243,Z3633⟩,⟨Z814,(R (R Z1552 u96 96) u126 126),Z2474,Z3938⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,Z1057,(R u98 Z1944 98),Z2875⟩,⟨Z405,Z1248,(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z612,(R u32 Z1411 32),Z2268,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1726 34),(R u34 (R u18 Z2557 18) 34),Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),(R u39 Z2015 39),Z2920⟩,⟨(R u65 Z449 65),Z1286,Z2174,Z3324⟩,⟨(R u15 Z634 15),Z1447,Z2329,Z3898⟩,⟨Z924,(R u39 Z1765 39),(R (R Z2641 u119 119) u123 123),Z4002⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4137,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2055,(R u62 Z2966 62)⟩,⟨(R u15 Z517 15),(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3503⟩,⟨(R (R Z695 u16 16) u142 142),Z1500,Z2359,Z3918⟩,⟨Z963,(R u98 Z1828 98),Z2678,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u98 Z1839 98),Z2690⟩,⟨⟨(R u39 Z307 39),Z4145,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1179 u95 95) u119 119),(R Z2060 u103 103),(R u62 Z2977 62)⟩,⟨(R u15 Z525 15),Z1344,Z2229,Z3525⟩,⟨Z718,Z1506,(R Z2376 u126 126),Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R u53 Z2756 53)⟩,⟨(R (R Z377 u16 16) u136 136),Z1214,Z2102,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z564 u79 79),(R (R Z1393 u95 95) u123 123),Z2254,Z3642⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2484 u111 111) u128 128),Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4090,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1075 u117 117),(R u39 Z1959 39),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z421 1),Z1260,(R u98 Z2145 98),(R u62 Z3195 62)⟩,⟨Z617,Z1424,Z2275,Z3797⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3985⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),(R u39 Z2020 39),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z488,(R u18 Z1303 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3445⟩,⟨Z653,(R (R Z1468 u31 31) u157 157),(R u62 Z2335 62),Z3904⟩,⟨Z937,(R Z1795 u103 103),Z2647,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4039,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1852,Z2697⟩,⟨⟨(R u15 Z314 15),Z4149,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1184 32),Z2070,Z2995⟩,⟨Z536,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2233,Z3553⟩,⟨Z722,(R u32 Z1512 32),Z2435,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u53 Z1032 53),(R u34 Z1924 34),(R u62 Z2768 62)⟩,⟨Z388,Z1227,Z2112,Z3117⟩,⟨Z594,(R u32 Z1399 32),Z2258,Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2488,Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4096,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u65 Z434 65),Z1267,(R u98 Z2154 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R u15 Z621 15),Z1436,Z2285,Z3848⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨Z275,Z4127,Z275,Z275⟩,Z1130,Z2028,(R u125 Z2944 125)⟩,⟨Z497,(R u82 Z1319 82),Z2205,Z3489⟩,⟨(R Z666 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2342,Z3909⟩,⟨Z948,(R u34 Z1802 34),Z2655,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4043,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),(R u39 Z1867 39),(R u53 Z2710 53)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4156,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u32 Z1196 32),Z2083,(R Z3017 u126 126)⟩,⟨Z547,Z1370,Z2240,Z3582⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1532,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,(R u98 Z1938 98),Z2859⟩,⟨Z402,Z1239,Z2117,(R Z3121 u123 123)⟩,⟨Z606,Z1404,Z2265,Z3745⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),(R Z2539 u117 117),Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4100,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),Z2011,(R (R Z2910 u119 119) u128 128)⟩,⟨(R u65 Z443 65),Z1282,(R u98 Z2163 98),Z3319⟩,⟨(R u15 Z631 15),(R Z1443 u96 96),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3868⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1752 39),Z2623,Z3998⟩⟩,⟨⟨⟨Z288,Z4133,Z288,Z288⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2052,(R u125 Z2957 125)⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨Z671,(R u125 Z1492 125),Z2351,Z3914⟩,⟨Z960,(R Z1824 u164 164),Z2670,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R (R Z1901 u103 103) u117 117),(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181)⟩,⟨Z332,(R u32 Z1202 32),Z2091,Z3087⟩,⟨(R Z559 u79 79),(R (R Z1389 u95 95) u123 123),Z2247,Z3635⟩,⟨Z816,(R u32 Z1617 32),Z2476,Z3941⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,Z1063,(R u98 Z1948 98),Z2878⟩,⟨Z406,Z1251,(R u34 Z2128 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z613,(R u32 Z1412 32),Z2269,Z3773⟩,⟨(R u18 Z890 18),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R u39 Z2016 39),Z2921⟩,⟨(R u65 Z450 65),Z1288,Z2179,Z3325⟩,⟨Z643,Z1452,Z2330,Z3899⟩,⟨Z926,Z1770,(R (R Z2642 u119 119) u123 123),Z4005⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1167,Z2056,Z2968⟩,⟨(R u15 Z518 15),(R u82 Z1334 82),Z2223,Z3505⟩,⟨Z702,(R u32 Z1501 32),Z2362,Z3920⟩,⟨Z964,(R u98 Z1829 98),Z2679,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u98 Z1840 98),Z2691⟩,⟨⟨(R u15 Z308 15),Z4146,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R u62 Z2978 62)⟩,⟨(R u15 Z529 15),Z1349,Z2230,Z3545⟩,⟨Z719,(R u62 Z1507 62),(R Z2378 u126 126),Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u34 Z1916 34),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z380,Z1215,Z2103,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z565,Z1394,Z2255,Z3644⟩,⟨(R (R Z827 u79 79) u96 96),Z1659,(R (R Z2485 u111 111) u128 128),Z3947⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4091,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u39 Z1962 39),Z2897⟩,⟨(R u1 Z423 1),Z1262,(R u98 Z2148 98),(R u62 Z3197 62)⟩,⟨Z618,Z1428,Z2276,Z3799⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3986⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R u39 Z2021 39),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z489,(R u18 Z1305 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3447⟩,⟨Z654,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u62 Z2337 62),Z3905⟩,⟨Z938,Z1799,Z2652,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z982 18),(R u39 Z1854 39),Z2699⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4150,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u32 Z1187 32),Z2076,Z3007⟩,⟨Z541,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2235,Z3559⟩,⟨Z723,(R u62 (R u32 Z1513 32) 62),Z2446,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u53 Z1038 53),(R u98 Z1932 98),Z2795⟩,⟨Z392,(R Z1234 u96 96),Z2114,(R (R Z3118 u123 123) u128 128)⟩,⟨Z597,(R u32 Z1400 32),Z2259,Z3704⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R u53 Z2499 53),Z3952⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z437 65),Z1273,(R u98 Z2157 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R u15 Z622 15),Z1440,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3849⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3995⟩⟩,⟨⟨⟨Z282,Z4129,Z282,Z282⟩,Z1135,Z2029,Z2946⟩,⟨Z498,(R u82 Z1322 82),Z2211,Z3491⟩,⟨(R Z667 u79 79),(R u125 Z1480 125),(R u62 Z2343 62),Z3910⟩,⟨Z950,(R u34 Z1810 34),Z2656,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u82 Z998 82),(R u53 (R u39 Z1868 39) 53),(R u53 Z2719 53)⟩,⟨⟨(R u39 Z319 39),Z4162,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u32 Z1197 32),Z2086,Z3071⟩,⟨Z548,Z1375,Z2241,Z3613⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1534,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1942 98),Z2871⟩,⟨Z403,Z1242,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z607,(R u32 Z1406 32),Z2266,Z3749⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),Z2541,Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),(R u39 Z2013 39),(R Z2911 u128 128)⟩,⟨(R u65 Z446 65),Z1283,Z2170,Z3321⟩,⟨(R u15 Z632 15),(R Z1445 u96 96),(R u125 Z2308 125),Z3895⟩,⟨Z917,(R u39 Z1763 39),Z2630,Z3999⟩⟩,⟨⟨⟨Z289,Z4134,Z289,Z289⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2053,(R Z2962 u123 123)⟩,⟨Z512,(R u82 Z1329 82),(R Z2220 u123 123),Z3498⟩,⟨Z679,(R u125 Z1493 125),Z2356,Z3915⟩,⟨Z961,(R u98 Z1826 98),Z2671,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R (R Z1904 u103 103) u117 117),(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181)⟩,⟨(R (R Z348 u79 79) u103 103),Z1205,Z2093,Z3091⟩,⟨(R Z560 u79 79),(R (R Z1390 u95 95) u123 123),Z2250,Z3637⟩,⟨Z818,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2479,Z3942⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R Z1071 u117 117),(R u98 Z1949 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z411 1),Z1254,(R u34 Z2131 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z614,(R u32 Z1413 32),Z2270,Z3774⟩,⟨(R u18 Z898 18),(R u98 Z1730 98),(R u34 (R u18 Z2561 18) 34),Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u39 Z2017 39),Z2922⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2185,Z3327⟩,⟨Z650,Z1453,Z2331,Z3900⟩,⟨Z934,Z1780,(R Z2644 u123 123),Z4006⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4139,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1176 u95 95),Z2057,Z2969⟩,⟨(R u15 Z519 15),Z1337,Z2224,Z3517⟩,⟨Z703,(R u32 Z1502 32),Z2364,Z3921⟩,⟨Z966,(R u98 Z1836 98),Z2680,Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
